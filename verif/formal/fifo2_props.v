  // ---- Vérification formelle (T6, scripts/formal-system.sh) : FIFO2 est une file de deux places, en ordre ----
  // FIFO2.v est le module Verilog écrit à la main de la bibliothèque de bsc qui réalise les files `rqs` et `rss`
  // de Top.bsv (homologues matériels des files `rqFromProc`/`rsToProc` du module Kami `iom`). Modèle indépendant :
  // une file f_q0, f_q1 de f_cnt éléments, qui ne change que par ENQ (ajout en queue), DEQ (retrait de la tête),
  // CLR et le reset. Gardes de l'interface Bluespec (celles que bsc impose à l'appelant, `guarded = 1`) : pas d'ENQ
  // quand la file est pleine, pas de DEQ quand elle est vide — supposées quand FIFO2 est vérifiée seule
  // (FIFO2_STANDALONE), à prouver de l'appelant quand elle est instanciée dans mkTop (top_props.v).
`ifdef FORMAL
  reg        f_init = 1'b0;
  reg [1:0]  f_cnt = 2'd0;
  reg [width - 1 : 0] f_q0, f_q1;
  always @(posedge CLK) f_init <= 1'b1;
  // le reset est actif au premier cycle (mise sous tension : RST_N de mkTop à 0)
  always @(*) if (!f_init) assume (RST == `BSV_RESET_VALUE);
`ifdef FIFO2_STANDALONE
  always @(*) begin
    assume (!ENQ || FULL_N);
    assume (!DEQ || EMPTY_N);
  end
`endif
  always @(posedge CLK) begin
    if (RST == `BSV_RESET_VALUE || CLR) f_cnt <= 2'd0;
    else case ({ENQ, DEQ})
      2'b10: begin
        if (f_cnt == 2'd0) f_q0 <= D_IN; else f_q1 <= D_IN;
        f_cnt <= f_cnt + 2'd1;
      end
      2'b01: begin
        f_q0 <= f_q1;
        f_cnt <= f_cnt - 2'd1;
      end
      2'b11: begin
        if (f_cnt == 2'd1) f_q0 <= D_IN; else begin f_q0 <= f_q1; f_q1 <= D_IN; end
      end
      default: ;
    endcase
  end
  always @(*) if (f_init) begin
    assert (f_cnt <= 2'd2);
    assert (EMPTY_N == (f_cnt != 2'd0));
    assert (FULL_N == (f_cnt != 2'd2));
    if (f_cnt != 2'd0) assert (D_OUT == f_q0);
    if (f_cnt == 2'd2) assert (data1_reg == f_q1);
  end
`endif
