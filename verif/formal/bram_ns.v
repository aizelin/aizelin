// Fonction d'état suivant de mkBramInst.v (engendré) pour le miter de l'ordonnanceur (scripts/formal-sched.py) : le
// registre bram_data entre en s_data et sort en n_data ; le banc RegFile (mémoire d'instructions) reste extérieur,
// ses ports deviennent ceux du module (lecture : rf_ADDR_1 -> rf_D_OUT_1 ; écriture : rf_ADDR_IN, rf_D_IN, rf_WE).
`default_nettype none
module mkBramInst_ns(
  input wire [13:0] readRq_idx, input wire EN_readRq, output wire [31:0] readRs,
  input wire [13:0] write_idx, input wire [31:0] write_d, input wire EN_write,
  input wire [31:0] s_data, output wire [31:0] n_data,
  output wire [13:0] rf_ADDR_1, input wire [31:0] rf_D_OUT_1,
  output wire [13:0] rf_ADDR_IN, output wire [31:0] rf_D_IN, output wire rf_WE);
  assign readRs = s_data;
  assign n_data = EN_readRq ? rf_D_OUT_1 : s_data;
  assign rf_ADDR_1 = readRq_idx;
  assign rf_ADDR_IN = write_idx;
  assign rf_D_IN = write_d;
  assign rf_WE = EN_write;
endmodule
