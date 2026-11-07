#!/usr/bin/env bash
# Simulation de la netlist PLACÉE-ROUTÉE du sommet de la carte ECP5 (module `top` de hw/rtl/ecp5_top.v : horloge de 12 MHz divisée par 8,
# système bedrock2, processeur Kami), comparée au RTL du même sommet : mêmes transitions des broches pendant les 300 000 premiers cycles,
# puis même sortie complète sur N cycles (« Hello from CompCert » en boucle sur le port série).
# Remplace, faute de carte, une partie de l'essai matériel (pas le brochage, l'horloge réelle, l'UART physique ni la programmation).
#
# Étapes : synthèse Yosys (synth_ecp5), placement-routage nextpnr-ecp5 (--write routed.json), conversion en Verilog (write_verilog),
# correction du modèle de cellules de Yosys 0.33 pour le format de nextpnr (scripts/fpga-postpnr/, voir docs/fpga-postpnr-sim.md),
# simulation Verilator du RTL puis de la netlist routée.
#
# Variables : CLONE (clone construit de bedrock2 et du Verilog engendré, défaut ~/risc-v-fresh17), HEXDIR (dossier de program?.hex de l'image
#   vérifiée, obligatoire), OUT (défaut ~/fpga-postpnr), UART_PIN (défaut C6), CYCLES (cycles de l'horloge 12 MHz de la comparaison
#   complète, défaut 12000000), JOBS (défaut 3), BSC_HOME.
# Mémoire : Verilator monte à ~3,6 Go ; ne pas le lancer en même temps qu'un calcul de plus de 8 Go.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
tools="$root/scripts/fpga-postpnr"
CLONE=${CLONE:-$HOME/risc-v-fresh17}; OUT=${OUT:-$HOME/fpga-postpnr}; UART_PIN=${UART_PIN:-C6}
CYCLES=${CYCLES:-12000000}; JOBS=${JOBS:-3}
: "${HEXDIR:?HEXDIR : dossier contenant program0.hex .. program3.hex de l image vérifiée}"
GEN="$CLONE/hw/rtl/generated-iaddr12"; B="$CLONE/deps/bedrock2"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
ysh="$(dirname "$(command -v yosys)")/../share/yosys"; [ -d "$ysh/ecp5" ] || ysh=/usr/share/yosys
mkdir -p "$OUT"; cd "$OUT"; rm -rf rtl obj routed*.v *.log
cp "$HEXDIR"/program?.hex .
UART=1 UART_DIV=13 python3 "$root/scripts/fix-system-ram.py" "$B/processor/integration/system.v" system.v > /dev/null

echo "==> synthèse et placement-routage (UART_PIN=$UART_PIN)"
yosys -q -l synth.log -p "read_verilog -sv system.v $root/hw/rtl/ecp5_top.v $GEN/mkTop.v $GEN/mkBramInst.v $lib/FIFO2.v $lib/SizedFIFO.v $lib/RegFile.v; synth_ecp5 -top top -json system.json" > /dev/null 2>&1
cp "$B/processor/integration/ecp5evn.lpf" .
printf 'LOCATE COMP "uart_tx" SITE "%s";\nIOBUF PORT "uart_tx" IO_TYPE=LVCMOS33;\n' "$UART_PIN" >> ecp5evn.lpf
nextpnr-ecp5 --json system.json --textcfg system.config --um5g-85k --package CABGA381 --lpf ecp5evn.lpf --freq 3 --seed 1 \
  --write routed.json > pnr.log 2>&1 || true
grep -E "Max frequency for clock +'.glbnet" pnr.log | tail -1 || true
[ -f routed.json ] || { echo "nextpnr n'a pas écrit routed.json" >&2; exit 1; }
yosys -q -p "read_json routed.json; write_verilog -noattr routed.v" > /dev/null 2>&1

echo "==> modèle de cellules corrigé et netlist préparée"
python3 "$root/scripts/mk-dp16kd-sim.py" "$ysh/ecp5/cells_sim.v" cells_beh.v > /dev/null
python3 "$tools/patch_cells.py" cells_beh.v
python3 "$tools/strip_params.py" routed.v routed_clean.v cells_beh.v "$root/eqy/mult18x18d-model.v" > stripped.txt
python3 "$tools/fix_dp16kd.py" routed_clean.v routed_fix.v | tee fixdp.txt; mv routed_fix.v routed_clean.v
python3 "$tools/fix_z1.py" routed_clean.v routed_z1.v | tee fixz1.txt; mv routed_z1.v routed_clean.v
grep -o 'DIR("[A-Z]*")' routed_clean.v | sort | uniq -c
perl -0pi -e 's/TRELLIS_IO #\(\n(\s*)\.DIR\("INPUT"\)/TRELLIS_IO_IN #(\n$1.DIR("INPUT")/g; s/TRELLIS_IO #\(\n(\s*)\.DIR\("OUTPUT"\)/TRELLIS_IO_OUT #(\n$1.DIR("OUTPUT")/g' routed_clean.v
[ "$(grep -c 'TRELLIS_IO #' routed_clean.v)" = 0 ] || { echo "plot bidirectionnel : modèle absent" >&2; exit 1; }
cp "$tools/io_model.v" "$tools/tb_dbg.v" .

vflags="--binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -j $JOBS"
echo "==> RTL du sommet"
mkdir -p rtl && cp *.hex rtl/ && cp system.v "$tools/tb_dbg.v" rtl/
( cd rtl && verilator $vflags -DSYNTHESIS --top-module tb -Mdir obj -o sim tb_dbg.v system.v "$root/hw/rtl/ecp5_top.v" "$GEN/mkTop.v" \
    "$GEN/mkBramInst.v" "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > build.log 2>&1 )
echo "==> netlist placée-routée (compilation ~6 min, ~3,6 Go)"
verilator $vflags --converge-limit 1000000 --error-limit 200 --top-module tb -I"$ysh/ecp5" -Mdir obj -o sim tb_dbg.v routed_clean.v \
  cells_beh.v io_model.v "$root/eqy/mult18x18d-model.v" > build.log 2>&1

echo "==> comparaison sur $CYCLES cycles de l'horloge 12 MHz"
rtl/obj/sim +cycles="$CYCLES" > full_rtl.out
./obj/sim +cycles="$CYCLES" > full_pp.out
grep "^T " full_rtl.out | cut -d' ' -f2- > trace_rtl.txt; grep "^T " full_pp.out | cut -d' ' -f2- > trace_pp.txt
wc -l trace_rtl.txt trace_pp.txt | head -2
if cmp full_rtl.out full_pp.out; then
  echo "SORTIES IDENTIQUES octet pour octet (RTL = netlist placée-routée) : $(grep -o 'Hello from CompCert' full_pp.out | wc -l) messages"
else
  echo "SORTIES DIFFÉRENTES" >&2; exit 1
fi
