// Recoupement par simulation de RegFile.v (bibliothèque de bsc) : RegFile lu par Icarus contre RegFile_y, le même
// module lu par Yosys (proc, tableau conservé), mêmes entrées. Paramètres déployés (mkBramInst.v) : adresse de 10 bits,
// mot de 32 bits. Entrées xorshift ; une adresse sur deux est tirée dans 16 mots pour que les lectures retrouvent
// les écritures. Comparaison à chaque cycle des cinq sorties, puis des 1 024 mots.
`timescale 1ns/1ps
module tb;
  parameter AW = 10;
  localparam DW = 32;
  reg clk = 0, we = 0;
  reg [AW-1:0] ai, a1, a2, a3, a4, a5;
  reg [DW-1:0] di;
  wire [DW-1:0] o1, o2, o3, o4, o5, y1, y2, y3, y4, y5;
  RegFile   #(.addr_width(AW), .data_width(DW), .lo(0), .hi(2**AW-1)) o(.CLK(clk), .ADDR_IN(ai), .D_IN(di), .WE(we),
     .ADDR_1(a1), .D_OUT_1(o1), .ADDR_2(a2), .D_OUT_2(o2), .ADDR_3(a3), .D_OUT_3(o3), .ADDR_4(a4), .D_OUT_4(o4), .ADDR_5(a5), .D_OUT_5(o5));
  RegFile_y #(.addr_width(AW), .data_width(DW), .lo(0), .hi(2**AW-1)) y(.CLK(clk), .ADDR_IN(ai), .D_IN(di), .WE(we),
     .ADDR_1(a1), .D_OUT_1(y1), .ADDR_2(a2), .D_OUT_2(y2), .ADDR_3(a3), .D_OUT_3(y3), .ADDR_4(a4), .D_OUT_4(y4), .ADDR_5(a5), .D_OUT_5(y5));
  integer n, i, errs = 0, hits = 0;
  reg [63:0] r = 64'h1234567887654321;
  function [AW-1:0] pick; input [63:0] x; begin pick = x[40] ? {{AW-4{1'b0}}, x[3:0]} : x[AW-1:0]; end endfunction
  initial begin
    for (n = 0; n < 400000; n = n + 1) begin
      r = r ^ (r << 13); r = r ^ (r >> 7); r = r ^ (r << 17);
      ai = pick(r); we = r[50] | r[51]; di = r[63:32] ^ r[31:0];
      a1 = pick(r >> 5); a2 = pick(r >> 11); a3 = pick(r >> 17); a4 = pick(r >> 23); a5 = pick(r >> 29);
      #1;
      if (o1 !== y1 || o2 !== y2 || o3 !== y3 || o4 !== y4 || o5 !== y5) begin
        errs = errs + 1;
        if (errs <= 10) $display("ECART cycle %0d : %h %h %h %h %h / %h %h %h %h %h", n, o1, o2, o3, o4, o5, y1, y2, y3, y4, y5);
      end
      if (a1 == ai && o1 === y1) hits = hits + 1;
      #1 clk = 1; #1 clk = 0;
    end
    for (i = 0; i < 2**AW; i = i + 1)
      if (o.arr[i] !== y.arr[i]) begin
        errs = errs + 1; if (errs <= 10) $display("ECART mot %0d : %h / %h", i, o.arr[i], y.arr[i]);
      end
    $display("tb_regfile : 400000 cycles, %0d lectures a l'adresse d'ecriture, %0d ecarts", hits, errs);
    if (errs == 0) $display("PASS"); else $display("FAIL");
    $finish;
  end
endmodule
