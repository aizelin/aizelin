// Fonction d'état suivant de FIFO2.v (bibliothèque de bsc) pour le miter de l'ordonnanceur (scripts/formal-sched.py) :
// même logique que FIFO2.v (fifo2_props.v la prouve file en ordre), mais l'état (full_reg, empty_reg, data0_reg,
// data1_reg) entre en ports s_* et sort en ports n_* ; pas de reset (RST_N supposé inactif).
`default_nettype none
module FIFO2_ns #(parameter width = 1) (
  input wire [width-1:0] D_IN, input wire ENQ, input wire DEQ, input wire CLR,
  output wire FULL_N, output wire EMPTY_N, output wire [width-1:0] D_OUT,
  input wire s_full, input wire s_empty, input wire [width-1:0] s_data0, input wire [width-1:0] s_data1,
  output wire n_full, output wire n_empty, output wire [width-1:0] n_data0, output wire [width-1:0] n_data1);
  assign FULL_N = s_full;
  assign EMPTY_N = s_empty;
  assign D_OUT = s_data0;
  wire d0di = (ENQ && !s_empty) || (ENQ && DEQ && s_full);
  wire d0d1 = DEQ && !s_full;
  wire d0h  = (!DEQ && !ENQ) || (!DEQ && s_empty) || (!ENQ && s_full);
  wire d1di = ENQ && s_empty;
  assign n_empty = CLR ? 1'b0 : (ENQ && !DEQ) ? 1'b1 : (DEQ && !ENQ) ? !s_full : s_empty;
  assign n_full  = CLR ? 1'b1 : (ENQ && !DEQ) ? !s_empty : (DEQ && !ENQ) ? 1'b1 : s_full;
  assign n_data0 = ({width{d0di}} & D_IN) | ({width{d0d1}} & s_data1) | ({width{d0h}} & s_data0);
  assign n_data1 = d1di ? D_IN : s_data1;
endmodule
