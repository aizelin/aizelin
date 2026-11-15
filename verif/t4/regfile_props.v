// T4, RegFile.v (bibliothèque de bsc, copie déployée par mkBramInst.v) : un banc de registres à une écriture synchrone et
// cinq lectures combinatoires. Preuve (SymbiYosys, induction) que, pour toute adresse pa, la lecture de pa par n'importe quel
// port rend la valeur que le banc y garde, et que cette valeur ne change que par une écriture (WE) en pa, qui la remplace
// au cycle suivant par D_IN.
//
// Le port P sert de sonde : son adresse vaut pa en permanence, sa sortie pv est donc le contenu de la case pa ; les quatre
// autres ports ont une adresse libre. Le module est instancié une fois par port-sonde (P = 1..5) pour que chaque port
// soit prouvé aussi bien comme sonde que comme port libre.
//   have : la case a été observée (vrai dès le deuxième cycle) ; val : sa valeur suivie par le modèle écrit ici.
// Le contenu initial est quelconque (BSV_NO_INITIAL_BLOCKS) : la preuve vaut pour toute mémoire de départ.
`default_nettype none
module rfp #(parameter AW = 10, parameter P = 5) (
  input wire clk, input wire [AW-1:0] f1, f2, f3, f4, f5, ainw, input wire [31:0] din, input wire we);
  (* anyconst *) reg [AW-1:0] pa;
  wire [AW-1:0] a1 = (P == 1) ? pa : f1;
  wire [AW-1:0] a2 = (P == 2) ? pa : f2;
  wire [AW-1:0] a3 = (P == 3) ? pa : f3;
  wire [AW-1:0] a4 = (P == 4) ? pa : f4;
  wire [AW-1:0] a5 = (P == 5) ? pa : f5;
  wire [31:0] o1, o2, o3, o4, o5;
  RegFile #(.addr_width(AW), .data_width(32), .lo(0), .hi((1 << AW) - 1)) r (
    .CLK(clk), .ADDR_IN(ainw), .D_IN(din), .WE(we),
    .ADDR_1(a1), .D_OUT_1(o1), .ADDR_2(a2), .D_OUT_2(o2), .ADDR_3(a3), .D_OUT_3(o3),
    .ADDR_4(a4), .D_OUT_4(o4), .ADDR_5(a5), .D_OUT_5(o5));
  wire [31:0] pv = (P == 1) ? o1 : (P == 2) ? o2 : (P == 3) ? o3 : (P == 4) ? o4 : o5;
  reg have = 1'b0;
  reg [31:0] val = 32'd0;
  always @(posedge clk) begin
    have <= 1'b1;
    if (we && ainw == pa) val <= din;
    else val <= pv;
  end
  always @(*) begin
    if (have) assert (pv == val);
    assert (a1 != pa || o1 == pv);
    assert (a2 != pa || o2 == pv);
    assert (a3 != pa || o3 == pv);
    assert (a4 != pa || o4 == pv);
    assert (a5 != pa || o5 == pv);
  end
endmodule
