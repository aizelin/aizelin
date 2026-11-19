#!/bin/bash
# Construit CompCert (révision épinglée de env/versions.env) pour la cible rv32-linux dans $CCDIR
# (défaut ~/compcert). Usage : scripts/setup-compcert.sh   (sous WSL, switch opam du projet actif)
# Pièges : (1) `menhir` doit être installé (opam install menhir) ; (2) il n'y a pas de cross-compilateur
# « rv32 » : on utilise riscv64-unknown-elf-gcc, qui exige -march=rv32... avec -mabi=ilp32d, d'où le
# `sed` sur `configure` ; (3) `ccomp --version` annonce 3.17 alors que le tag épinglé s'appelle v3.18
# (le fichier VERSION du dépôt n'a pas été relevé).
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$root/env/versions.env"; eval "$(opam env --switch="${OPAM_SWITCH}")"
CCDIR=${CCDIR:-$HOME/compcert}
if [ ! -d "$CCDIR" ]; then git clone -q https://github.com/AbsInt/CompCert.git "$CCDIR"; fi
cd "$CCDIR"; git checkout -q "$COMPCERT_REV"
command -v menhir >/dev/null || opam install -y menhir
# Patch Aizelin : riscV/AsmToJSON.ml (vide dans CompCert) écrit l'AST de l'Asm pour `ccomp -sdump` (lot T8-L4).
git checkout -q -- riscV/AsmToJSON.ml
git apply "$root/patches/compcert/0001-riscv-asmtojson.patch"
sed -i 's/model_options="-mabi=ilp32d"/model_options="-march=rv32imafd -mabi=ilp32d"/' configure
./configure rv32-linux -toolprefix riscv64-unknown-elf- -ignore-coq-version -clightgen
make -j"${JOBS:-4}"
./ccomp --version
