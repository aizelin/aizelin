// Cœur générique pour le lien system.v <-> sysMem (T6, scripts/formal-t6.sh) : mêmes ports que le mkTop engendré
// par bsc (Top.bsv), plus des ports d'observation f_*. Il contient les deux files `rqs` et `rss` (deux instances de
// FIFO2, bibliothèque de bsc, câblées comme dans mkTop.v : rqs.DEQ = EN_obtain_rq_get, rqs.D_OUT = obtain_rq_get,
// RDY_obtain_rq_get = rqs.EMPTY_N, rss.D_IN = send_rs_put, rss.ENQ = EN_send_rs_put, RDY_send_rs_put = rss.FULL_N ;
// scripts/formal-t6.sh contrôle ces lignes dans le mkTop.v engendré) ; le processeur lui-même est libre : il dépose
// une requête (f_enq) ou retire une réponse (f_deq) quand il veut, sous les gardes que bsc impose à l'appelant.
// Ses autres hypothèses (au plus deux requêtes en vol, plus d'événement après une requête perdue) sont dans
// t6_link_props.v ; la composition avec le vrai mkTop.v les prouve (verif/formal/top_compose.v).
module mkTop(
  input  wire        CLK,
  input  wire        RST_N,
  input  wire        EN_setMtip,
  input  wire        setMtip_v,
  input  wire        EN_obtain_rq_get,
  output wire [68:0] obtain_rq_get,
  output wire        RDY_obtain_rq_get,
  input  wire [31:0] send_rs_put,
  input  wire        EN_send_rs_put,
  output wire        RDY_send_rs_put,
  output wire        f_enq,
  output wire [68:0] f_enq_d,
  output wire        f_deq,
  output wire        f_rq_ne,
  output wire        f_rq_nf,
  output wire [68:0] f_rq0,
  output wire [68:0] f_rq1,
  output wire        f_rs_ne,
  output wire        f_rs_nf,
  output wire [31:0] f_rs0,
  output wire [31:0] f_rs1
);
  assign f_enq   = $anyseq;
  assign f_enq_d = $anyseq;
  assign f_deq   = $anyseq;
  // gardes de l'interface Bluespec : pas d'enq dans une file pleine, pas de deq d'une file vide
  always @(*) begin
    assume (!f_enq || f_rq_nf);
    assume (!f_deq || f_rs_ne);
  end
  FIFO2 #(.width(32'd69), .guarded(1'd1)) rqs(.RST(RST_N), .CLK(CLK), .D_IN(f_enq_d), .ENQ(f_enq),
      .DEQ(EN_obtain_rq_get), .CLR(1'b0), .D_OUT(f_rq0), .FULL_N(f_rq_nf), .EMPTY_N(f_rq_ne), .F_D1(f_rq1));
  FIFO2 #(.width(32'd32), .guarded(1'd1)) rss(.RST(RST_N), .CLK(CLK), .D_IN(send_rs_put), .ENQ(EN_send_rs_put),
      .DEQ(f_deq), .CLR(1'b0), .D_OUT(f_rs0), .FULL_N(f_rs_nf), .EMPTY_N(f_rs_ne), .F_D1(f_rs1));
  assign obtain_rq_get     = f_rq0;
  assign RDY_obtain_rq_get = f_rq_ne;
  assign RDY_send_rs_put   = f_rs_nf;
endmodule
