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
: > "$OUT/resume.txt"
bad=0   # nombre de bibliothèques en échec : le code de sortie en dépend
for s in "$@"; do
  n=${s%%=*}; r=${s#*=}; d=${r%%:*}; p=""; [[ "$r" == *:* ]] && p=${r#*:}
  mods=()
  while IFS= read -r f; do
    rel=${f#"$d"/}; rel=${rel%.vo}; m=${rel//\//.}
    [ -n "$p" ] && m="$p.$m"
    mods+=("$m")
  done < <(find "$d" -name '*.vo' | sort)
  if [ ${#mods[@]} -eq 0 ]; then echo "$n : AUCUN .vo dans $d" | tee -a "$OUT/resume.txt"; bad=$((bad + 1)); continue; fi
  t0=$(date +%s)
  GARDE_DELAI="${GARDE_DELAI:-14400}" python3 "$root/scripts/rocq-guard.py" "${MEMKB:-12000000}" \
    "${RCHK:-rocqchk}" -o -silent "${flags[@]}" "${mods[@]}" > "$OUT/$n.log" 2>&1
  rc=$?; echo "$rc" > "$OUT/$n.rc"
  # axiomes du contexte chargé : lignes indentées entre « Axioms: » et la ligne vide suivante
  awk '/^\* Axioms:/{a=1;next} a&&/^$/{a=0} a{gsub(/^ +/,"");print}' "$OUT/$n.log" | sort -u > "$OUT/$n.axiomes"
  echo "$n : $([ $rc -eq 0 ] && echo OK || echo "ÉCHEC rc=$rc") — ${#mods[@]} modules, $(( $(date +%s) - t0 )) s, $(wc -l < "$OUT/$n.axiomes") axiomes" | tee -a "$OUT/resume.txt"
  [ $rc -eq 0 ] || { bad=$((bad + 1)); echo "  première erreur : $(grep -m1 -i -E 'error|anomaly|GARDE|not found|Cannot' "$OUT/$n.log")" | tee -a "$OUT/resume.txt"; }
done
[ "$bad" -eq 0 ]
