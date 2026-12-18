#!/usr/bin/env bash
# Écart T4 (RTL → portes) : les programmes nus d'Aizelin Lab (verif/lab/prog) exécutés par le PROCESSEUR AUX PORTES
# (synthèse Yosys du seul mkTop, comme scripts/gate-sim.sh ; mémoire programme et multiplieurs MULT18X18D compris)
# entouré de system.v en RTL (RAM, port de sortie, émetteur série de scripts/add-uart.py), et par le RTL du même
# système, avec le même banc.  Le processeur seul, parce que la RAM de system.v lit alors l'image au démarrage de la
# simulation : une synthèse et une compilation servent à tous les programmes (dans la netlist du système complet,
# scripts/system-gate-sim.sh, l'image est figée dans les blocs RAM).  On compare toutes les transitions des sorties
# externes (LED, ampoule, SPI, broche série), instants compris, et les octets décodés sur la broche série, qui
# doivent être la sortie attendue du programme (« #@ attendu »).  Ces programmes sollicitent ce que l'image du
# système n'exerce pas : mul, divu, remu, traps du mode M, lecture de misa, lw mal aligné.
# Prérequis : les images des programmes (scripts/lab-prog.sh, dossiers PROGOUT/<nom>/program0..3.hex) et le Verilog
# régénéré.  Variables : CLONE (system.v, défaut ~/risc-v), GEN (défaut $CLONE/hw/rtl/generated, mémoire programme
# de 2^10 mots, assez pour ces programmes : avec generated-iaddr12, la netlist fait 141 Mo et g++ ne l'avait pas
# compilée en 45 min), PROGOUT (défaut ~/lab-build-prog), PROGS (défaut : tous), OUT (défaut ~/prog-gate-sim),
# JOBS (compilation, défaut 1 : la netlist fait ~95 Mo de Verilog ; même avec -j 1, la compilation monte à ~9 Go,
# cc1plus 6,1 Go et verilator_bin 3,1 Go, mesuré le 2026-10-30 : WSL libre seulement, à annoncer aux autres sessions), BSC_HOME,
# STAMP=1 : écrit dans la trace de chaque programme identique (TRACEDIR/prog-<nom>.trace, défaut lab/traces) une
# ligne d'en-tête « # portes … », affichée par Aizelin Lab, juste après la ligne « # spec » s'il y en a une.
# Ligne « #@ banc +mtimecmp=<hex> » d'un programme : passée aux deux simulateurs, dont le banc règle le comparateur du
# CLINT juste après le reset, comme verif/lab/tb_lab.v (programme minuteur).
# Mesure du 2026-11-03 (Verilog final d'isa-conf2, f8d6237) : les huit programmes IDENTIQUES au RTL, sortie attendue comprise,
# 29 à 237 s de simulation de la netlist par programme (docs/j2-synthese-ecp5.md §3 quinquies).
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CLONE=${CLONE:-$HOME/risc-v}; GEN=${GEN:-$CLONE/hw/rtl/generated}
PROGOUT=${PROGOUT:-$HOME/lab-build-prog}; OUT=${OUT:-$HOME/prog-gate-sim}
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
ysh="$(dirname "$(command -v yosys)")/../share/yosys"
P=$root/verif/lab/prog
names=${PROGS:-$(cd "$P" && ls *.s | grep -v '^lib\.s$' | sed 's/\.s$//')}
mkdir -p "$OUT"; cd "$OUT"
UART=1 UART_DIV=27 python3 "$root/scripts/fix-system-ram.py" "$CLONE/deps/bedrock2/processor/integration/system.v" system.v > /dev/null

# banc : sorties externes à chaque transition, et octets décodés sur la broche série (8N1, 27 cycles par bit) ; écrit
# à côté puis comparé à celui des simulateurs déjà construits, reconstruits s'il a changé
cat > tb.v.new <<'V'
module tb;
  parameter integer DIV = 27;
  reg clk = 0;
  always #1 clk = !clk;
  wire spi_mosi, spi_clk, spi_csn, lightbulb, uart_tx;
  wire [7:0] led;
  system dut(.clk(clk), .spi_miso(spi_mosi), .led(led), .spi_clk(spi_clk),
             .spi_mosi(spi_mosi), .spi_csn(spi_csn), .lightbulb(lightbulb), .uart_tx(uart_tx));
  integer cycles, c = 0;
  always @(posedge clk) c <= c + 1;
  initial begin
    if (!$value$plusargs("cycles=%d", cycles)) cycles = 20000;
    repeat (cycles) @(posedge clk);
    $finish;
  end
  // +mtimecmp=<hex> : comparateur du CLINT réglé juste après le reset, comme verif/lab/tb_lab.v (« #@ banc »)
  reg [63:0] mtimecmp0;
  initial if ($value$plusargs("mtimecmp=%h", mtimecmp0)) begin
    @(posedge clk); @(negedge clk);
    dut.clint.mtimecmp = mtimecmp0;
  end
  always @(led or spi_clk or spi_mosi or spi_csn or lightbulb or uart_tx)
    $display("OUT t=%0t led=%h clk=%b mosi=%b csn=%b lb=%b tx=%b", $time, led, spi_clk, spi_mosi, spi_csn, lightbulb, uart_tx);
  reg [7:0] b;
  integer i;
  initial begin
    forever begin
      @(negedge uart_tx);
      repeat (DIV + DIV / 2) @(posedge clk);
      for (i = 0; i < 8; i = i + 1) begin
        b[i] = uart_tx;
        repeat (DIV) @(posedge clk);
      end
      $display("UART %0d %0d", c, b);
    end
  end
endmodule
V
if cmp -s tb.v.new tb.v; then rm tb.v.new; else mv tb.v.new tb.v; rm -rf rtl gate; fi

vflags="--binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -j ${JOBS:-1}"
if [ ! -x rtl/sim ]; then
  echo "==> RTL (Verilator)"
  verilator $vflags -DSYNTHESIS --top-module tb -Mdir rtl -o sim tb.v system.v "$GEN/mkTop.v" "$GEN/mkBramInst.v" \
    "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > rtl.build.log 2>&1 || { tail -20 rtl.build.log; exit 1; }
fi
if [ ! -x gate/sim ]; then
  echo "==> synthèse du processeur (Yosys, synth_ecp5 -top mkTop, comme scripts/synth-ecp5.sh)"
  yosys -q -l synth.log -p "read_verilog -sv $GEN/mkTop.v $GEN/mkBramInst.v $lib/FIFO2.v $lib/SizedFIFO.v $lib/RegFile.v; hierarchy -check -top mkTop; synth_ecp5 -top mkTop -noflatten; tee -o stat.txt stat; write_verilog -noattr gate.v" > /dev/null 2>&1 \
    || { tail -5 synth.log; exit 1; }
  # synthèse hiérarchique (-noflatten) : le dernier bloc de stat est le total de mkTop
  awk '/design hierarchy/ { d = 1 } d' stat.txt | grep -E "LUT4|TRELLIS_FF|TRELLIS_DPR16X4|DP16KD|MULT18X18D" | sed 's/^ */  /'
  # modèles de simulation absents de Yosys 0.33 : DP16KD (scripts/mk-dp16kd-sim.py), MULT18X18D (eqy/), voir
  # scripts/system-gate-sim.sh et docs/j2-synthese-ecp5.md §3 bis
  python3 "$root/scripts/mk-dp16kd-sim.py" "$ysh/ecp5/cells_sim.v" cells_beh.v > /dev/null
  echo "==> processeur aux portes et system.v en RTL (Verilator)"
  verilator $vflags --converge-limit 1000000 -DSYNTHESIS --top-module tb -I"$ysh/ecp5" -Mdir gate -o sim tb.v system.v gate.v \
    cells_beh.v "$root/eqy/mult18x18d-model.v" > gate.build.log 2>&1 || { tail -20 gate.build.log; exit 1; }
fi

luts=$(awk '/design hierarchy/ { d = 1 } d' stat.txt 2>/dev/null | awk '$1 == "LUT4" { n = $2 } END { print n }' || true)
export STAMP=${STAMP:-0} TRACEDIR=${TRACEDIR:-$root/lab/traces} LUTS=${luts:-?}
status=0
# taille de la mémoire programme de GEN (borne haute du RegFile de mkBramInst.v) et celle des traces du Lab
words=$(( $(sed -n "s/.*\.hi([0-9]*'d\([0-9]*\)).*/\1/p" "$GEN/mkBramInst.v" | head -1) + 1 ))
REFWORDS=${REFWORDS:-4096}
for n in $names; do
  d=run-$n; rm -rf "$d"; mkdir -p "$d"; cp "$PROGOUT/$n"/program[0-3].hex "$d/"
  cycles=$(( $(sed -n 's/^#@ cycles //p' "$P/$n.s") + 600 ))
  banc=$(sed -n 's/^#@ banc //p' "$P/$n.s")
  [ -z "$banc" ] || [[ "$banc" =~ ^\+mtimecmp=[0-9a-fA-F]{1,16}$ ]] || { echo "$n.s : « #@ banc $banc » refusé"; exit 1; }
  # Le comparateur d'un programme est calé sur les traces du Lab (mémoire programme de REFWORDS mots, recopiée depuis la
  # RAM au démarrage, un mot par cycle) ; ici la mémoire n'a que $words mots : le programme démarre REFWORDS − words
  # cycles plus tôt, d'où le même décalage du comparateur pour que l'interruption tombe sur la même instruction.
  if [ -n "$banc" ] && [ "$((16#${banc#+mtimecmp=}))" -gt 0 ]; then
    v=$(( 16#${banc#+mtimecmp=} - (REFWORDS - words) )); [ "$v" -gt 0 ] || v=0
    banc=$(printf '+mtimecmp=%x' "$v"); echo "$n : comparateur décalé de $((REFWORDS - words)) cycles ($banc)"
  fi
  ( cd "$d" && ../rtl/sim +cycles=$cycles $banc 2>&1 | grep -E '^(OUT|UART)' > rtl.log
    start=$(date +%s); ../gate/sim +cycles=$cycles $banc 2>&1 | grep -E '^(OUT|UART)' > gate.log
    echo $(( $(date +%s) - start )) > gate.secs )
  python3 - "$P/$n.s" "$d" "$n" <<'PY' || status=1
import importlib.util
import os
import sys
src, d, n = sys.argv[1:4]
# lecture de la sortie attendue comme scripts/lab-trace.py (échappements \n, \xNN, UTF-8)
spec = importlib.util.spec_from_file_location("lt", os.path.join(os.path.dirname(os.path.abspath(src)), "../../../scripts/lab-trace.py"))
lt = importlib.util.module_from_spec(spec); spec.loader.exec_module(lt)
want = lt.unescape(next(l[len("#@ attendu "):].rstrip("\n") for l in open(src, encoding="utf-8") if l.startswith("#@ attendu ")))
rtl, gate = open(d + "/rtl.log").read().splitlines(), open(d + "/gate.log").read().splitlines()
got = lambda L: bytes(int(l.split()[2]) for l in L if l.startswith("UART "))
outs = sum(l.startswith("OUT ") for l in rtl)
same = rtl == gate
ok = same and got(rtl) == want
print("%-8s %s : %d transitions de sortie, %d octets série%s ; netlist %s s" % (n, "IDENTIQUES" if same else "DIFFÉRENTES",
      outs, len(got(rtl)), " = sortie attendue" if got(rtl) == want else " ≠ sortie attendue %r / %r" % (got(rtl), want),
      open(d + "/gate.secs").read().strip()))
if not same:
    for i, (a, b) in enumerate(zip(rtl, gate)):
        if a != b:
            print("  première différence, ligne %d :\n    RTL   %s\n    porte %s" % (i, a, b)); break
    else:
        print("  longueurs : RTL %d, netlist %d" % (len(rtl), len(gate)))
if ok and os.environ.get("STAMP") == "1":
    # ligne « # portes » : après la ligne « # spec » (que scripts/spec-check.sh met en deuxième ligne), sinon après la
    # première ; l'ordre ne dépend donc pas de l'ordre des deux tampons
    sp = lambda k: format(int(k), ",").replace(",", " ") if str(k).isdigit() else str(k)
    stamp = ("# portes Exécuté aussi par le processeur aux portes (synthèse Yosys pour l'ECP5, mémoire programme de "
             "1 024 mots, %s LUT4, scripts/prog-gate-sim.sh) : %s transitions de sortie et %s octets série identiques "
             "au RTL, instants compris, aucun écart." % (sp(os.environ["LUTS"]), sp(outs), sp(len(got(rtl)))))
    t = os.path.join(os.environ["TRACEDIR"], "prog-%s.trace" % n)
    L = [l for l in open(t, encoding="utf-8").read().split("\n") if not l.startswith("# portes ")]
    at = 2 if len(L) > 1 and L[1].startswith("# spec ") else 1
    open(t, "w", encoding="utf-8", newline="\n").write("\n".join(L[:at] + [stamp] + L[at:]))
    print("  ligne « # portes » écrite dans " + t)
sys.exit(0 if ok else 1)
PY
done
exit $status
