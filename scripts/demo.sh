#!/bin/bash
# Démo J6 : image système (noyau compilé extrait de Coq + stubs prouvés + init + deux processus CompCert)
# exécutée sur le RTL régénéré (Verilator).  Le processus consommateur écrit les caractères reçus du
# producteur sur le port de sortie (registre LED), que le banc affiche.
# Prérequis : scripts/build-user.sh, scripts/kernel-build.sh (KCompile.vo) faits ; Verilog régénéré :
#   GEN_OUT=hw/rtl/generated-iaddr12 IADDR=12 scripts/regen-verilog.sh
# Variables : CLONE (arbre bedrock2 construit, défaut ~/risc-v), GEN (Verilog), CYCLES, OUT.
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CLONE=${CLONE:-$HOME/risc-v}; B=$CLONE/deps/bedrock2
GEN=${GEN:-$CLONE/hw/rtl/generated-iaddr12}
KB=${KB:-$HOME/kernel-build}; UB=${UB:-$HOME/user-build}
OUT=${OUT:-$HOME/demo-build}; CYCLES=${CYCLES:-3000000}
source "$CLONE/env/versions.env"; eval "$(opam env --switch="${OPAM_SWITCH}")"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
mkdir -p "$OUT"; cd "$OUT"; rm -f program*.hex
P=riscv64-unknown-elf

echo "==> initialisation"
$P-as -march=rv32im_zicsr -mabi=ilp32 -o boot.o "$root/sw/boot/boot.s"
$P-ld -m elf32lriscv -T "$root/sw/boot/boot.ld" -o boot.elf boot.o
$P-objcopy -O binary -j .text boot.elf boot.bin
$P-objcopy -O binary -j .text2 boot.elf boot2.bin

echo "==> mots machine des morceaux venus de Coq (KImage.v)"
cp "$root"/proofs/kernel/KImage.v "$KB"/
( cd "$KB" && flags="-Q $B/deps/coqutil/src/coqutil coqutil -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/bedrock2/src/bedrock2Examples bedrock2Examples -Q $B/compiler/src/compiler compiler -Q $B/LiveVerif/src/LiveVerif LiveVerif -Q $B/processor/src/processor processor -Q $B/deps/kami/Kami Kami -Q . '' -output-directory $KB" \
  && eval rocq c $flags KImage.v 2>&1 | grep -v -e '^Warning' -e deprecated -e '^\[' -e Abbrev || true )
for f in entry exit tramp kernel snip consts ctxs args tabs cur; do cp "$KB/$f.txt.out" "$OUT/$f.txt"; done
python3 "$root/scripts/mk-image.py" "$OUT" boot.bin "$UB/producer.bin" "$UB/consumer.bin" "$OUT"
BOOT=boot.bin BOOT2=boot2.bin PROD="$UB/producer.bin" CONS="$UB/consumer.bin" python3 "$root/scripts/check-image.py" "$OUT"
# l'image est aussi l'objet formel de proofs/kernel/KImageHex.v : elle doit coïncider avec sa transcription Coq
python3 "$root/scripts/hex-to-coq.py" "$OUT" --check "$root/proofs/kernel/KImageWords.v"

echo "==> simulation (Verilator, $CYCLES cycles)"
cp "$root/verif/demo/tb.v" tb.v
python3 "$root/scripts/fix-system-ram.py" "$B/processor/integration/system.v" system.v > /dev/null
verilator --binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT \
    -Wno-MULTIDRIVEN -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -DSYNTHESIS -j "${JOBS:-6}" \
    --top-module tb -Mdir obj -o sim tb.v system.v "$GEN/mkTop.v" "$GEN/mkBramInst.v" \
    "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > build.log 2>&1 || { tail -20 build.log; exit 1; }
./obj/sim +cycles=$CYCLES | tee demo.out
