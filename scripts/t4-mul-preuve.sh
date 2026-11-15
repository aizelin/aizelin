#!/bin/bash
# T4 : preuve, pour toutes les entrées, que le modèle de MULT18X18D (eqy/mult18x18d-model.v) égale la référence écrite
# ici (verif/t4/ref_blocs.v, MULT18X18D_REF), signés ou non : verif/t4/MulModel.v (Rocq, entiers : distributivité et
# 2^18 · 2^18 = 2^36). Le contrôle doit se terminer par « Closed under the global context » (aucun axiome).
# Pourquoi pas un solveur : z3 sur les 36 bits conclut « unsat » en 0,07 s pour deux opérandes non signés, mais ne
# conclut pas en 15 minutes dans les trois cas où un opérande est signé (les deux multiplieurs ont des structures
# différentes).
# Usage : scripts/t4-mul-preuve.sh      Variable : ROCQ (défaut : rocq du switch opam riscv-verified)
set -uo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ROCQ=${ROCQ:-$HOME/.opam/riscv-verified/bin/rocq}
W=$(mktemp -d); cp "$root/verif/t4/MulModel.v" "$W/"
cd "$W" && out=$("$ROCQ" compile MulModel.v 2>&1); rc=$?
echo "$out" | grep -v "^Warning\|deprecated\|^Use \"From\|^for compat\|^File \""
rm -rf "$W"
[ $rc -eq 0 ] && echo "$out" | grep -q "Closed under the global context" && echo "PASS" || { echo "FAIL"; exit 1; }
