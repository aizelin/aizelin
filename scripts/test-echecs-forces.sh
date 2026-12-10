#!/usr/bin/env bash
# Échecs forcés : prouve qu'un échec de l'outil appelé remonte dans le code de sortie des scripts de vérification.
# Aucun outil réel n'est lancé : sby/yosys/yices sont des bouchons qui échouent, les miters et rocqchk aussi.
# Usage : scripts/test-echecs-forces.sh [RACINE]   (RACINE = arbre de scripts à éprouver ; défaut : ce dépôt)
#   Pour l'état d'avant : git archive main scripts verif env | tar -x -C DOSSIER ; scripts/test-echecs-forces.sh DOSSIER
# Sortie : une ligne « cas : code » ; le code attendu est non nul (échec remonté). Code de sortie 0 si tous les cas remontent.
set -u
root="$(cd "${1:-$(dirname "${BASH_SOURCE[0]}")/..}" && pwd)"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
mkdir -p "$T/fk"
printf '#!/bin/bash\necho "bouchon $0 : échec forcé" >&2\nexit 3\n' > "$T/fk/sby"
printf '#!/bin/bash\nexit 0\n' > "$T/fk/yosys"; cp "$T/fk/yosys" "$T/fk/yices-smt2"; chmod +x "$T"/fk/*
ko=0
cas() { local nom="$1"; shift; local rc; ( "$@" ) > "$T/out.log" 2>&1; rc=$?
  printf '%-34s code %d\n' "$nom" "$rc"; [ "$rc" -ne 0 ] || ko=$((ko + 1)); }
sby_fake() { local s="$1"; shift; ( cd "$root" && PATH="$T/fk:$PATH" FORMAL_TOOLS="$T/fk" OUT="$T/o_$s" bash "scripts/$s.sh" "$@" ); }
# formal-sched/-m/-system/-tc-sys exigent un Verilog engendré ou bedrock2 construit avant d'atteindre sby : non éprouvés ici
for s in formal-ni formal-tc; do cas "$s (sby en échec)" sby_fake "$s"; done
# fid-all : le miter de chaque règle conclut par une erreur
cp -r "$root/scripts" "$T/sc"; mkdir -p "$T/scr"; mv "$T/sc" "$T/scr/scripts"
printf '#!/bin/bash\necho "ERROR forcé"; exit 1\n' > "$T/scr/scripts/fid-miter.sh"
cas "fid-all (miter en échec)" env RULES="modifyPc wbNm" bash "$T/scr/scripts/fid-all.sh"
# fid-mut : un mutant qui n'est jamais réfuté (le miter n'imprime aucun verdict)
printf '#!/bin/bash\nexit 0\n' > "$T/scr/scripts/fid-miter.sh"
mkdir -p "$T/fid/ref"; for r in wrongEpoch irqSample instFetchRs instFetchRq pgmInitRs pgmInitRsEnd pgmInitRq pgmInitRqEnd; do echo "wire t31 = 1'b0; assign wv_mtip = nd0; assign we_readVal_pgm = 1'b1;" > "$T/fid/ref/fid_$r.v"; done
cas "fid-mut (mutants non réfutés)" env FID="$T/fid" bash "$T/scr/scripts/fid-mut.sh"
# gardes awk : le fichier désassemblé manque, la garde ne doit pas rendre « rien trouvé »
cas "garde awk (fichier absent)" bash -c 'set -e; set -o pipefail; g1=$(awk -f "$0/scripts/guard-fp-mn.awk" absent.dis); [ -z "$g1" ]' "$root"
# coqchk-all : rocqchk rend un code non nul sur la seule bibliothèque
mkdir -p "$T/lib" "$T/bed"; : > "$T/lib/X.vo"
cas "coqchk-all (rocqchk en échec)" env RCHK=false CCDIR="$T/none" bash "$root/scripts/coqchk-all.sh" "$T/bed" "$T/coqchk" "x=$T/lib"
# verifier-tout : un critère échoue ; le tableau et le code de sortie le disent
cp -r "$root/scripts" "$T/vt_s"; mkdir -p "$T/vt"; mv "$T/vt_s" "$T/vt/scripts"; mkdir -p "$T/vt/docs"; cp -r "$root/docs/." "$T/vt/docs/" 2>/dev/null
printf 'import sys\nsys.exit(1)\n' > "$T/vt/scripts/check-docs.py"
cas "verifier-tout (check-docs en échec)" bash -c 'cd "$1" && git init -q . 2>/dev/null; bash scripts/verifier-tout.sh --rapide --sortie "$1/out"' x "$T/vt"
echo "$ko cas où l'échec ne remonte pas"; [ "$ko" -eq 0 ]
