#!/usr/bin/env python3
"""J9 : écrit l'enveloppe mkBramInst en macros SRAM sky130 pour une mémoire d'instructions de 2^AW mots.

Usage : asic-bram.py AW > mkBramInst_sky130.v

Remplace le mkBramInst engendré par bsc (RegFile de 2^AW × 32 lu de façon combinatoire, puis registre
bram_data) par 2^(AW-9) macros OpenRAM sky130_sram_2kbyte_1rw1r_32x512_8 (512 × 32 chacune), nommées
ram0, ram1, … (noms repris dans hw/asic/core<AW>/config.json). Port 0 (lecture-écriture) : écriture
seule ; port 1 (lecture) : lecture. Une macro mémorise l'adresse au front montant et présente la donnée
pendant le cycle suivant seulement (le modèle OpenRAM la rend indéfinie juste après le front d'après).
bram_data, lui, garde la donnée jusqu'à la lecture suivante : l'enveloppe présente donc la sortie de la
macro lue (`sel`) au cycle qui suit readRq (`pend`), puis la valeur gardée dans `hold`. readRs ne
dépend d'aucune entrée du même cycle, comme dans mkBramInst engendré.
"""
import sys

MACRO = "sky130_sram_2kbyte_1rw1r_32x512_8"
WORDS_LOG = 9  # 512 mots par macro


def main() -> int:
    aw = int(sys.argv[1])
    if aw <= WORDS_LOG:
        print(f"AW={aw} : au moins {WORDS_LOG + 1} bits d'index attendus", file=sys.stderr)
        return 1
    nb = 1 << (aw - WORDS_LOG)
    sw = aw - WORDS_LOG
    hi = f"[{aw - 1} : {WORDS_LOG}]"
    o = []
    o.append(f"""// Engendré par scripts/asic-bram.py {aw} : ne pas modifier à la main.
// J9 : mkBramInst (mémoire d'instructions de 2^{aw} mots) en {nb} macros SRAM sky130 {MACRO}.
// NON VÉRIFIÉ (hors preuve, comme le Verilog de bsc : écart T3) ; contrôlé en simulation contre le
// mkBramInst engendré (scripts/asic-sim.sh). Interface identique à celle de mkBramInst.v engendré.
// Les broches d'alimentation des macros (vccd1, vssd1) sont reliées par le flux (PDN_MACRO_CONNECTIONS).
module mkBramInst(CLK, RST_N,
                  readRq_idx, EN_readRq, RDY_readRq,
                  readRs, RDY_readRs,
                  write_idx, write_d, EN_write, RDY_write);
  input  CLK;
  input  RST_N;
  input  [{aw - 1} : 0] readRq_idx;
  input  EN_readRq;
  output RDY_readRq;
  output [31 : 0] readRs;
  output RDY_readRs;
  input  [{aw - 1} : 0] write_idx;
  input  [31 : 0] write_d;
  input  EN_write;
  output RDY_write;

  assign RDY_readRq = 1'd1;
  assign RDY_readRs = 1'd1;
  assign RDY_write = 1'd1;

  // sel : banc du dernier readRq ; pend : une lecture a été demandée au cycle précédent (sortie de la
  // macro valide) ; hold : dernière donnée lue (rôle de bram_data)
  reg [{sw - 1} : 0] sel;
  reg pend;
  reg [31 : 0] hold;
  wire [31 : 0] dout_sel;
  always @(posedge CLK) begin
    if (EN_readRq) sel <= readRq_idx{hi};
    if (RST_N == 1'b0) pend <= 1'b0; else pend <= EN_readRq;
    if (pend) hold <= dout_sel;
  end
  assign readRs = pend ? dout_sel : hold;
""")
    for b in range(nb):
        o.append(f"  wire [31 : 0] dout{b};")
    o.append("  assign dout_sel =")
    for b in range(nb - 1):
        o.append(f"    sel == {sw}'d{b} ? dout{b} :")
    o.append(f"    dout{nb - 1};")
    o.append("")
    for b in range(nb):
        o.append(f"""  {MACRO} ram{b}(
    .clk0(CLK), .csb0(~(EN_write & (write_idx{hi} == {sw}'d{b}))), .web0(1'b0), .wmask0(4'hf),
    .addr0(write_idx[{WORDS_LOG - 1} : 0]), .din0(write_d), .dout0(),
    .clk1(CLK), .csb1(~(EN_readRq & (readRq_idx{hi} == {sw}'d{b}))), .addr1(readRq_idx[{WORDS_LOG - 1} : 0]),
    .dout1(dout{b}));
""")
    o.append("endmodule")
    print("\n".join(o))
    return 0


if __name__ == "__main__":
    sys.exit(main())
