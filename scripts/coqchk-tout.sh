#!/usr/bin/env bash
# Second vérificateur (rocqchk) sur TOUTES les bibliothèques du dépôt, en une commande (enchaîne scripts/coqchk-all.sh).
#
# Usage : scripts/coqchk-tout.sh RACINE SORTIES JOURNAL
#   RACINE  : clone compilé du dépôt (deps/bedrock2 construit, processor compris : scripts/mk-priv-bridge.sh fait)
#   SORTIES : dossier des sorties compilées (disposition ci-dessous ; chaque emplacement se remplace par la variable entre crochets)
#   JOURNAL : dossier des journaux : un sous-dossier par groupe (noyau/, fid/, sail/ : NOM.log, NOM.axiomes, NOM.rc, resume.txt)
#             et resume.txt global (une ligne par bibliothèque : OK ou ÉCHEC, modules, secondes, axiomes)
#
# Disposition de SORTIES :
#   kb/               noyau (scripts/kernel-build.sh), noms à plat                         [KB]       bibliothèque « kernel »
#   drv/rocq/         pont CompCert/T8 (scripts/t8-validate.sh, préfixe logique t8)         [PONT]     « bridge » (proofs/compcert-bridge)
#   fid-work/         proofs/fid compilé (scripts/fid-gen.sh --retraits, préfixe fid)       [FID]      « fid »
#   sail/work/        travail d'un rejeu Sail (scripts/sail-replay-neuf.sh) : lib/stdpp, lib/SailStdpp, model [SAILW]  « stdpp », « sailstdpp », « model »
#   sail/clone/proofs/sail  preuves Sail (préfixe Aizelin.Sail)                            [SAILP]    « sail »
# La bibliothèque « priv » (modules proofs/priv insérés dans bedrock2) est le dossier processor de BED [PRIV].
# Les emplacements absents ou sans .vo sont signalés « ABSENT » (non vérifiés) sans arrêter les autres.
#
# Variables : BED (défaut RACINE/deps/bedrock2), GROUPES (défaut « noyau fid sail » ; « noyau » = kernel, priv, bridge),
#             COMMIT (étiquette du commit vérifié ; défaut : tête de RACINE), CCDIR (CompCert construit, voir coqchk-all.sh),
#             MEMKB, GARDE_DELAI, RCHK, COQCHK_PAR, COQCHK_MEMRES, COQCHK_ESPACE (voir coqchk-all.sh). Aucun chemin propre à une machine : tout vient des arguments et de l'environnement.
# Environnement Rocq : si rocqchk n'est pas dans le PATH, le switch opam de RACINE/env/versions.env (OPAM_SWITCH) est chargé.
# Groupes en série ; au sein d'un groupe, bibliothèques en série par défaut, COQCHK_PAR=N (défaut 1) en lance au plus N en parallèle
# (groupe noyau : kernel, priv, bridge, dans cet ordre ; chaque rocqchk garde son plafond MEMKB, prévoir N × pic de RAM).
# Code de sortie : 0 si aucun ÉCHEC et aucun ABSENT, 1 sinon.
#
# Mode texte : scripts/coqchk-tout.sh --txt COMMIT JOURNAL... écrit sur la sortie standard le texte de docs/trust-reduce/rocqchk-tout.txt
#   (une ligne par bibliothèque, triée) à partir des resume.txt des dossiers JOURNAL donnés (un journal par exécution, par exemple
#   JOURNAL/noyau, JOURNAL/fid, JOURNAL/sail d'une exécution complète, ou les dossiers de plusieurs exécutions partielles).
set -u
ulimit -c 0
here="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
if [ "${1:-}" = "--txt" ]; then
  shift; c="${1:?commit}"; shift
  echo "rocqchk sur main $c ($(hostname), $(date +%F)), script scripts/coqchk-tout.sh"
  for j in "$@"; do cat "$j/resume.txt" 2>/dev/null || cat "$j/noyau/resume.txt" "$j/fid/resume.txt" "$j/sail/resume.txt" 2>/dev/null; done |
    awk '/^[A-Za-z0-9_-]+ : /{ if (r != "") print r; r=$0; next } /^  première erreur/{ r=r "\001" substr($0,3) } END{ if (r != "") print r }' |
    LC_ALL=C sort -u | tr '\001' '\n' | sed 's/^première erreur/  première erreur/'
  echo "Les axiomes listés sont ceux de l'environnement chargé (dont Kami.Lib.CommonTactics.cheat, hérité de bedrock2), pas ceux utilisés par le théorème final (voir docs/axioms)."
  exit 0
fi
R="${1:?racine du clone}"; S="${2:?dossier des sorties compilées}"; J="${3:?dossier du journal}"
R="$(cd "$R" && pwd)"; S="$(cd "$S" && pwd)"; mkdir -p "$J"; J="$(cd "$J" && pwd)"
BED="${BED:-$R/deps/bedrock2}"
KB="${KB:-$S/kb}"; PONT="${PONT:-$S/drv/rocq}"; FID="${FID:-$S/fid-work}"
SAILW="${SAILW:-$S/sail/work}"; SAILP="${SAILP:-$S/sail/clone/proofs/sail}"
PRIV="${PRIV:-$BED/processor/src/processor}"
GROUPES="${GROUPES:-noyau fid sail}"
COMMIT="${COMMIT:-$(git -C "$R" log --oneline -1 2>/dev/null | cut -d' ' -f1)}"

if ! command -v "${RCHK:-rocqchk}" >/dev/null 2>&1; then
  if [ -f "$R/env/versions.env" ]; then
    # shellcheck disable=SC1091
    . "$R/env/versions.env"; eval "$(opam env --switch="${OPAM_SWITCH:?}")"
  fi
fi
command -v "${RCHK:-rocqchk}" >/dev/null 2>&1 || { echo "ERREUR : rocqchk introuvable (PATH, ou switch opam de $R/env/versions.env)" >&2; exit 2; }

resume="$J/resume.txt"
{ echo "rocqchk sur ${COMMIT:-?} ($(hostname), $(date +%F)), $("${RCHK:-rocqchk}" --version 2>&1 | head -1), scripts/coqchk-tout.sh";
  echo "racine $R ; sorties $S ; journal $J"; } > "$resume"
bad=0

# nbvo DOSSIER : nombre de .vo
nbvo() { [ -d "$1" ] && find "$1" -name '*.vo' 2>/dev/null | wc -l || echo 0; }

# groupe NOM SORTIE-DU-GROUPE SPEC... : lance coqchk-all.sh sur les bibliothèques présentes, note les absentes
groupe() {
  local g="$1"; shift; local specs=() s d
  for s in "$@"; do
    d=${s#*=}; d=${d%%:*}
    if [ "$(nbvo "$d")" -gt 0 ]; then specs+=("$s")
    else echo "${s%%=*} : ABSENT — aucun .vo dans $d (non vérifié)" | tee -a "$resume"; bad=1; fi
  done
  [ ${#specs[@]} -gt 0 ] || return 0
  bash "$here/coqchk-all.sh" "$BED" "$J/$g" "${specs[@]}" > "$J/$g.out" 2>&1
  cat "$J/$g/resume.txt" >> "$resume"
  grep -q "ÉCHEC" "$J/$g/resume.txt" && bad=1
  return 0
}

for g in $GROUPES; do
  case "$g" in
    noyau) groupe noyau "kernel=$KB" "priv=$PRIV:processor" "bridge=$PONT:t8" ;;
    fid)   groupe fid "fid=$FID:fid" ;;
    sail)  groupe sail "stdpp=$SAILW/lib/stdpp:stdpp" "sailstdpp=$SAILW/lib/SailStdpp:SailStdpp" "model=$SAILW/model:Riscv" "sail=$SAILP:Aizelin.Sail" ;;
    *) echo "groupe inconnu : $g (noyau, fid, sail)" | tee -a "$resume"; bad=1 ;;
  esac
done
echo "Les axiomes listés sont ceux de l'environnement chargé (dont Kami.Lib.CommonTactics.cheat, hérité de bedrock2), pas ceux utilisés par le théorème final (voir docs/axioms)." >> "$resume"
cat "$resume"
exit $bad
