// Recoupement par simulation du CLINT de system.v : `clint` (Icarus, Verilog d'origine) contre `clint_y` (même module lu
// par Yosys). Entrées xorshift, mais la donnée écrite vaut une fois sur deux la valeur de mtime (moitié basse ou haute)
// plus 0 à 3 : le comparateur mtime >= mtimecmp rencontre l'égalité, ce que des écritures aléatoires ne font jamais.
// Comparaison à chaque cycle de hit, rdata, mtip et des deux compteurs.
`timescale 1ns/1ps
module tb;
  reg clk = 0, resetn = 0, en = 0, iswrite = 0;
  reg [31:0] addr = 0, wdata = 0;
  wire hit_o, hit_y, mtip_o, mtip_y;
  wire [31:0] rd_o, rd_y;
  clint   o(.clk(clk), .resetn(resetn), .en(en), .iswrite(iswrite), .addr(addr), .wdata(wdata), .hit(hit_o), .rdata(rd_o), .mtip(mtip_o));
  clint_y y(.clk(clk), .resetn(resetn), .en(en), .iswrite(iswrite), .addr(addr), .wdata(wdata), .hit(hit_y), .rdata(rd_y), .mtip(mtip_y));
  integer n, errs = 0, eq = 0, hi = 0;
  reg [63:0] r = 64'h0f1e2d3c4b5a6978;
  reg [31:0] pick;
  initial begin
    for (n = 0; n < 400000; n = n + 1) begin
      r = r ^ (r << 13); r = r ^ (r >> 7); r = r ^ (r << 17);
      resetn = (n > 3) && (r[63:56] != 8'h00);
      en = r[0] | r[1]; iswrite = r[2];
      case (r[5:3])
        0: addr = 32'h02004000; 1: addr = 32'h02004004; 2: addr = 32'h0200BFF8; 3: addr = 32'h0200BFFC;
        4: addr = 32'h02004000; 5: addr = 32'h02004004; default: addr = r[47:16];
      endcase
      pick = (r[9:8] == 0) ? r[41:10] : (r[9:8] == 1) ? o.mtime[31:0] + r[11:10] : (r[9:8] == 2) ? o.mtime[63:32] + r[11:10] : 32'hffffffff;
      wdata = pick;
      #1;
      if (hit_o !== hit_y || rd_o !== rd_y || mtip_o !== mtip_y || o.mtime !== y.mtime || o.mtimecmp !== y.mtimecmp) begin
        errs = errs + 1;
        if (errs <= 10) $display("ECART cycle %0d : hit %b/%b rdata %h/%h mtip %b/%b mtime %h/%h cmp %h/%h", n, hit_o, hit_y, rd_o, rd_y, mtip_o, mtip_y, o.mtime, y.mtime, o.mtimecmp, y.mtimecmp);
      end
      if (o.mtime == o.mtimecmp) eq = eq + 1;
      if (o.mtime[63:32] == o.mtimecmp[63:32] && o.mtime[31:0] != o.mtimecmp[31:0]) hi = hi + 1;
      #1 clk = 1; #1 clk = 0;
    end
    $display("tb_clint : 400000 cycles, %0d cycles a mtime = mtimecmp, %0d a moitie haute egale, %0d ecarts", eq, hi, errs);
    if (errs == 0 && eq > 100) $display("PASS"); else $display("FAIL");
    $finish;
  end
endmodule
