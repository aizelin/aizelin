#!/bin/bash
# T6 : la forme « décalage » du modèle (scripts/t6-bsv-glue.py --shift) égale la forme d'origine (accès au vecteur par
# update/indice) pour tout état et toute entrée, à une taille où les deux se compilent : miter combinatoire de toutes les
# sorties (état suivant, gardes, valeurs) prouvé par ABC (iprove, quelques dizaines de secondes à 256 octets ; yices n'y
# conclut pas en une heure). Une copie mutée de la forme décalage doit être déclarée non équivalente.
# Usage : scripts/t6-equiv.sh <mkG_ns.v d'origine> <mkG_ns.v décalage> [<mkG_ns.v décalage muté>] [dossier de travail]
set -e
export PATH="${FORMAL_TOOLS:-$HOME/formal-tools/inst}/bin:$PATH"
a=$(readlink -f "$1"); b=$(readlink -f "$2")
if [ -n "${3-}" ] && [ -f "${3}" ]; then m=$(readlink -f "$3"); w=${4:-$(mktemp -d)}; else m=; w=${3:-$(mktemp -d)}; fi
mkdir -p "$w"; cd "$w"
cp "$a" a.v
verdict() { # $1 fichier b  $2 attendu (UNSAT|SAT)
  sed 's/^module mkG_ns(/module mkG_ns_b(/' "$1" > b.v
  # pas de `abc -fast` (Yosys 0.70 le refuse) ; l'échec de Yosys ou l'absence de m.blif arrête le script avec le message
  rm -f m.blif
  yosys -p "read_verilog -sv -DBSV_NO_INITIAL_BLOCKS a.v b.v; proc; opt_clean; miter -equiv -flatten mkG_ns mkG_ns_b m; hierarchy -top m; flatten; opt -fast; techmap; opt -fast; abc; write_blif m.blif" > yosys.log 2>&1     || { echo "ERREUR : Yosys a échoué ($(yosys -V)) :" >&2; grep -i -B2 error yosys.log | tail -8 >&2; return 1; }
  test -s m.blif || { echo "ERREUR : m.blif non produit ($(yosys -V)) :" >&2; tail -8 yosys.log >&2; return 1; }
  r=$(yosys-abc -c "read_blif m.blif; strash; iprove" 2>&1 | grep -E "UNSATISFIABLE|SATISFIABLE|NOT" | head -1)
  echo "   $r"
  case "$r" in *UNSATISFIABLE*) got=UNSAT ;; *SATISFIABLE*|*NOT*) got=SAT ;; *) got=? ;; esac
  [ "$got" = "$2" ] || { echo "ERREUR : attendu $2, obtenu $got" >&2; return 1; }
}
echo "== forme d'origine = forme décalage (attendu : équivalentes)"; verdict "$b" UNSAT
if [ -n "$m" ]; then echo "== forme d'origine <> forme décalage du modèle muté (attendu : non équivalentes)"; verdict "$m" SAT; fi
