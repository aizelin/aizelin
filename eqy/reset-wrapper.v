// Enveloppe du miter RTL/netlist pour ABC (PDR / BMC) : maintient RST_N bas aux 2 premiers cycles
// (comme scripts/bmc-equiv.sh), puis laisse toutes les entrées libres. Tous les registres partent de 0.
module top(input CLK, input RST_Nx, input in_EN_obtain_rq_get, input in_EN_send_rs_put,
  input \in_proc_m1_bram.RDY_readRq , input \in_proc_m1_bram.RDY_readRs , input \in_proc_m1_bram.RDY_write ,
  input [31:0] \in_proc_m1_bram.readRs , input \in_rqs.D_OUT , input \in_rqs.EMPTY_N , input \in_rqs.FULL_N ,
  input \in_rss.D_OUT , input \in_rss.EMPTY_N , input \in_rss.FULL_N , input [31:0] in_send_rs_put,
  output trigger);
  reg [1:0] c = 2'd0;
  always @(posedge CLK) if (c != 2'd2) c <= c + 2'd1;
  wire in_CLK = CLK;
  wire in_RST_N = (c == 2'd2) & RST_Nx;
  miter m(.*);
endmodule
