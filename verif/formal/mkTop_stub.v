// Bouchon du cœur pour la vérification formelle de system.v (T6, scripts/formal-system.sh) : mêmes ports que le
// mkTop engendré par bsc (Top.bsv), sorties libres (toute suite de requêtes), entrées ignorées. Il remplace le
// processeur, dont on ne vérifie ici que l'environnement : décodage d'adresses, RAM, CLINT, émetteur série.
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
  output wire        RDY_send_rs_put
);
  assign obtain_rq_get     = $anyseq;
  assign RDY_obtain_rq_get = $anyseq;
  assign RDY_send_rs_put   = $anyseq;
endmodule
