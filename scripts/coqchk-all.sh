#!/usr/bin/env bash
# Second vérificateur (rocqchk) sur les .vo déjà compilés, bibliothèque par bibliothèque.
#
# Usage : scripts/coqchk-all.sh BED SORTIE NOM=DOSSIER[:PREFIXE] ...
#   BED     : racine de bedrock2 construit (deps/coqutil, riscv-coq, kami, processor, bedrock2, compiler, LiveVerif)
#   SORTIE  : dossier des journaux (un NOM.log, NOM.axiomes, NOM.rc par bibliothèque, puis resume.txt)
#   NOM=DOSSIER[:PREFIXE] : une bibliothèque = tous les *.vo de DOSSIER (récursif), dont le chemin logique est PREFIXE
#                           (vide par défaut : noyau compilé à plat). Les bibliothèques sont chargées les unes pour les autres
#                           (toutes les liaisons -Q sont données à chaque appel) ; sail : prefixe Aizelin.Sail avec -R (voir SAILR).
# Variables : CCDIR (CompCert construit, pour compcert-bridge ; défaut ~/compcert-dump), EXTRA (options -Q/-R supplémentaires),
#             MEMKB (plafond de la garde, défaut 12000000), GARDE_DELAI (défaut 14400 s), RCHK (défaut rocqchk).
#             COQCHK_PAR (défaut 1 : bibliothèques en série ; N > 1 : au plus N rocqchk en parallèle, chacun avec son propre plafond MEMKB),
#             COQCHK_MEMRES (Ko de MemAvailable requis pour lancer le suivant, défaut MEMKB), COQCHK_ESPACE (s entre deux lancements, défaut 60).
#             En parallèle, GARDE_BILAN=1 : le pic résident de chaque bibliothèque est ajouté à sa ligne du résumé.
# Pas de ulimit -v : scripts/rocq-guard.py (SIGKILL au-delà du plafond).
# Les axiomes sont ceux de TOUT le contexte chargé (cf. docs/reduire-la-confiance.md, « Lecture de rocqchk »), pas ceux d'un théorème.
set -u
ulimit -c 0
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
B="${1:?bedrock2}"; OUT="${2:?sortie}"; shift 2
mkdir -p "$OUT"; OUT="$(cd "$OUT" && pwd)"
CC="${CCDIR:-$HOME/compcert-dump}"
flags=(-Q "$B/deps/coqutil/src/coqutil" coqutil -Q "$B/deps/riscv-coq/src/riscv" riscv -Q "$B/deps/kami/Kami" Kami
       -Q "$B/processor/src/processor" processor -Q "$B/bedrock2/src/bedrock2" bedrock2
       -Q "$B/bedrock2/src/bedrock2Examples" bedrock2Examples -Q "$B/compiler/src/compiler" compiler
       -Q "$B/LiveVerif/src/LiveVerif" LiveVerif)
[ -d "$CC/lib" ] && flags+=(-Q "$CC/lib" compcert.lib -Q "$CC/common" compcert.common -Q "$CC/riscV" compcert.riscV
       -Q "$CC/backend" compcert.backend -Q "$CC/flocq" Flocq)
# shellcheck disable=SC2206
flags+=(${EXTRA:-})
for s in "$@"; do          # liaisons des bibliothèques à vérifier
  n=${s%%=*}; r=${s#*=}; d=${r%%:*}; p=""; [[ "$r" == *:* ]] && p=${r#*:}
  flags+=(-R "$d" "$p")
done
# Une bibliothèque : vérifie, écrit NOM.log / NOM.rc / NOM.axiomes ; les lignes de résumé vont sur la sortie standard ;
# code de retour non nul si échec (ou aucun .vo).
verifier_une() {
  local s="$1" n r d p f rel m rc t0 pic extra
  n=${s%%=*}; r=${s#*=}; d=${r%%:*}; p=""; [[ "$r" == *:* ]] && p=${r#*:}
  local mods=()
  while IFS= read -r f; do
    rel=${f#"$d"/}; rel=${rel%.vo}; m=${rel//\//.}
    [ -n "$p" ] && m="$p.$m"
    mods+=("$m")
  done < <(find "$d" -name '*.vo' | sort)
  if [ ${#mods[@]} -eq 0 ]; then echo "$n : AUCUN .vo dans $d"; return 1; fi
  t0=$(date +%s)
  GARDE_DELAI="${GARDE_DELAI:-14400}" python3 "$root/scripts/rocq-guard.py" "${MEMKB:-12000000}" \
    "${RCHK:-rocqchk}" -o -silent "${flags[@]}" "${mods[@]}" > "$OUT/$n.log" 2>&1
  rc=$?; echo "$rc" > "$OUT/$n.rc"
  # axiomes du contexte chargé : lignes indentées entre « Axioms: » et la ligne vide suivante
  awk '/^\* Axioms:/{a=1;next} a&&(/^$/||/^GARDE :/){a=0} a{gsub(/^ +/,"");print}' "$OUT/$n.log" | sort -u > "$OUT/$n.axiomes"
  extra=""
  pic=$(grep -m1 -o 'pic résident observé [0-9]* Ko' "$OUT/$n.log" | grep -o '[0-9]*')
  [ -n "$pic" ] && [ "${PAR:-1}" -gt 1 ] && extra=", pic $((pic / 1024)) Mo"
  echo "$n : $([ $rc -eq 0 ] && echo OK || echo "ÉCHEC rc=$rc") — ${#mods[@]} modules, $(( $(date +%s) - t0 )) s, $(wc -l < "$OUT/$n.axiomes") axiomes$extra"
  [ $rc -eq 0 ] || { echo "  première erreur : $(grep -v 'pic résident observé' "$OUT/$n.log" | grep -m1 -i -E 'error|anomaly|GARDE|not found|Cannot')"; return 1; }
}
PAR="${COQCHK_PAR:-1}"
case "$PAR" in ''|*[!0-9]*|0) echo "ERREUR : COQCHK_PAR doit être un entier >= 1 (reçu « $PAR »)" >&2; exit 2;; esac
: > "$OUT/resume.txt"
bad=0   # nombre de bibliothèques en échec : le code de sortie en dépend
if [ "$PAR" -eq 1 ]; then
  for s in "$@"; do
    verifier_une "$s" | tee -a "$OUT/resume.txt"
    [ "${PIPESTATUS[0]}" -eq 0 ] || bad=$((bad + 1))
  done
else
  # Parallèle : au plus PAR bibliothèques à la fois ; admission si la mémoire disponible le permet (COQCHK_MEMRES Ko, défaut MEMKB)
  # et COQCHK_ESPACE s après le lancement précédent (laisse monter la mémoire) ; toujours admis si rien ne tourne.
  export GARDE_BILAN="${GARDE_BILAN:-1}"
  memres="${COQCHK_MEMRES:-${MEMKB:-12000000}}"; espace="${COQCHK_ESPACE:-60}"; dernier=0
  for s in "$@"; do
    n=${s%%=*}
    rm -f "$OUT/$n.status" "$OUT/$n.resume"
    while :; do
      run=$(jobs -rp | wc -l)
      [ "$run" -eq 0 ] && break
      if [ "$run" -lt "$PAR" ] && [ $(( $(date +%s) - dernier )) -ge "$espace" ] \
         && [ "$(awk '/^MemAvailable:/{print $2}' /proc/meminfo)" -ge "$memres" ]; then break; fi
      sleep 5
    done
    ( verifier_une "$s" > "$OUT/$n.resume"; echo $? > "$OUT/$n.status" ) &
    dernier=$(date +%s)
  done
  wait
  for s in "$@"; do
    n=${s%%=*}
    cat "$OUT/$n.resume" | tee -a "$OUT/resume.txt"
    [ "$(cat "$OUT/$n.status" 2>/dev/null || echo 1)" = 0 ] || bad=$((bad + 1))
  done
fi
[ "$bad" -eq 0 ]
