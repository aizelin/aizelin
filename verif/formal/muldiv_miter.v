// Comparateur (miter) des deux compilations de verif/formal/MulDivW.bsv : MulDiv.bsv patché (kami/0005, diviseurs de
// largeur n ; module mkMulDivW) et MulDiv.bsv d'origine (largeur 2n ; module renommé mkMulDivW_orig par
// scripts/formal-m.sh). Pour tout sélecteur et tout diviseur non nul, les deux résultats sont égaux (le cas b = 0 est
// exclu : Kami ne l'appelle pas, l'ISA le traite à part). Largeur W = celle de la compilation (-D N=W).
module muldiv_miter #(parameter integer W = 8) (input wire CLK, input wire RST_N,
                                                input wire [1:0] sel, input wire [W-1:0] a, input wire [W-1:0] b);
  wire [W-1:0] f_patch, f_orig;
  mkMulDivW      p(.CLK(CLK), .RST_N(RST_N), .f_sel(sel), .f_a(a), .f_b(b), .f(f_patch), .RDY_f());
  mkMulDivW_orig o(.CLK(CLK), .RST_N(RST_N), .f_sel(sel), .f_a(a), .f_b(b), .f(f_orig),  .RDY_f());
`ifdef FORMAL
  always @(*) if (b != 0) assert (f_patch == f_orig);
`endif
endmodule
