// Générateur de requêtes à la place de mkTop (recoupement des deux lecteurs de Verilog, scripts/t4-lecteur-sim.sh).
// Mêmes ports que mkTop.v. Les requêtes viennent d'un xorshift64 qui ne dépend pas des réponses : les deux copies de
// `system` (Verilog d'origine lu par Icarus, netlist écrite par Yosys) reçoivent exactement les mêmes requêtes.
// `chk` résume les réponses reçues. Avec BLACKBOX, seul l'en-tête est déclaré (boîte noire pour Yosys).
`ifdef BLACKBOX
(* blackbox *)
`endif
module mkTop(CLK, RST_N, EN_obtain_rq_get, obtain_rq_get, RDY_obtain_rq_get, send_rs_put, EN_send_rs_put,
             RDY_send_rs_put, setMtip_v, EN_setMtip);
  input CLK, RST_N, EN_obtain_rq_get;
  output [68:0] obtain_rq_get;
  output RDY_obtain_rq_get;
  input [31:0] send_rs_put;
  input EN_send_rs_put;
  output RDY_send_rs_put;
  input setMtip_v, EN_setMtip;
`ifndef BLACKBOX
  parameter [63:0] SEED = 64'h9e3779b97f4a7c15;
  reg [63:0] s = SEED;
  reg [63:0] t = 64'h0123456789abcdef;
  reg [31:0] chk = 32'd0;
  reg [31:0] nreq = 32'd0;
  wire [63:0] s1 = s ^ (s << 13);
  wire [63:0] s2 = s1 ^ (s1 >> 7);
  wire [63:0] s3 = s2 ^ (s2 << 17);
  wire [63:0] t1 = t ^ (t << 13);
  wire [63:0] t2 = t1 ^ (t1 >> 7);
  wire [63:0] t3 = t2 ^ (t2 << 17);
  always @(posedge CLK) begin
    s <= s3;
    t <= t3;
    if (EN_send_rs_put) chk <= {chk[30:0], chk[31]} ^ send_rs_put;
    if (EN_obtain_rq_get) nreq <= nreq + 1;
  end
  // catégorie d'adresse : RAM (petite fenêtre, toute la RAM, au-delà), CLINT, registres de system.v, aléatoire
  wire [3:0] cat = t[63:60];
  reg [31:0] addr;
  always @(*) begin
    case (cat)
      4'd0, 4'd1, 4'd2, 4'd3: addr = {24'b0, s[31:24]};
      4'd4, 4'd5:             addr = {17'b0, s[46:32]};
      4'd6:                   addr = {16'b0, s[47:32]};
      4'd7:                   addr = 32'h02004000 + {28'b0, s[35:32] & 4'b0101};
      4'd8:                   addr = (s[33:32] == 0) ? 32'h0200BFF8 : (s[33:32] == 1) ? 32'h0200BFFC : 32'h02004004;
      4'd9, 4'd10:            addr = (s[34:32] == 0) ? 32'h10012008 : (s[34:32] == 1) ? 32'h1001200c :
                                      (s[34:32] == 2) ? 32'h10024018 : (s[34:32] == 3) ? 32'h10024048 :
                                      (s[34:32] == 4) ? 32'h1002404c : (s[34:32] == 5) ? 32'h10012038 : 32'h10012000 + s[39:35];
      default:                addr = s[63:32];
    endcase
  end
  wire [3:0] be = (t[59:58] == 0) ? 4'hf : (t[59:58] == 1) ? t[57:54] : (t[59:58] == 2) ? (4'b0001 << t[53:52]) : (4'b0011 << t[53:52]);
  wire iswrite = t[40];
  assign obtain_rq_get = {addr, iswrite, be, s[31:0] ^ t[31:0]};
  assign RDY_obtain_rq_get = RST_N & (t[45:43] != 3'b000);
  assign RDY_send_rs_put = 1'b1;
`endif
endmodule
