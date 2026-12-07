  // ---- Vérification formelle (T6, scripts/formal-system.sh) : le processeur engendré respecte le protocole de
  // mémoire que suppose system.v ----
  // mkTop.v est le Verilog engendré par bsc depuis Top.bsv et le processeur Kami (files `rqs`, `rss` : FIFO2 de la
  // bibliothèque de bsc). L'environnement est system.v, abstrait par trois hypothèses que la vérification de system.v
  // établit (system_props.v) : il retire une requête dès qu'elle est présentée (en_obtain_rq_get = rdy_obtain_rq_get) ;
  // il ne répond qu'à une requête retirée (une réponse par requête) ; il répond le cycle même (registre MMIO) ou le
  // cycle suivant (RAM). Les propriétés disent ce que system.v attend du cœur : jamais d'ENQ dans une file pleine ni de
  // DEQ d'une file vide ; jamais de réponse vers une file `rss` pleine (system.v ignore RDY_send_rs_put) ; pendant le
  // chargement initial toutes les requêtes sont des lectures de la fenêtre RAM ; après lui une seule requête en vol,
  // donc jamais deux requêtes retirées à deux cycles consécutifs (hypothèse de system_props.v) ; le fil mtip suit
  // setMtip avec un cycle de retard.
`ifdef FORMAL
  reg        f_init = 1'b0;
  reg [1:0]  f_rq_occ = 2'd0;   // éléments dans rqs
  reg [1:0]  f_pend   = 2'd0;   // requêtes retirées par l'environnement, pas encore répondues
  reg [1:0]  f_rs_occ = 2'd0;   // éléments dans rss
  reg        f_deq_prev = 1'b0;
  reg        f_mtip_prev = 1'b0;
  reg        f_rst_prev = 1'b0;    // RST_N au cycle précédent
  wire [2:0] f_inflight = f_rq_occ + f_pend + f_rs_occ;   // requêtes émises par le cœur, pas encore consommées
  wire [14:0] f_issued = proc_m10_pinitRq ? 15'd16384 : {1'b0, proc_m10_pinitRqOfs};   // requêtes du chargement émises
  always @(posedge CLK) f_init <= 1'b1;
  // mise sous tension : reset actif au premier cycle (bsc : RST_N à 0)
  always @(*) if (!f_init) assume (RST_N == 1'b0);
  // l'environnement (system.v) : retrait immédiat ; une réponse par requête retirée, le cycle même ou le suivant
  always @(*) begin
    assume (EN_obtain_rq_get == RDY_obtain_rq_get);
    assume (!EN_send_rs_put || f_pend != 2'd0 || rqs$DEQ);
    assume (f_pend == 2'd0 || EN_send_rs_put);
  end
  always @(posedge CLK) begin
    if (RST_N == 1'b0) begin
      f_rq_occ <= 2'd0; f_pend <= 2'd0; f_rs_occ <= 2'd0; f_deq_prev <= 1'b0;
    end else begin
      f_rq_occ <= f_rq_occ + {1'b0, rqs$ENQ} - {1'b0, rqs$DEQ};
      f_pend   <= f_pend + {1'b0, rqs$DEQ} - {1'b0, rss$ENQ};
      f_rs_occ <= f_rs_occ + {1'b0, rss$ENQ} - {1'b0, rss$DEQ};
      f_deq_prev <= rqs$DEQ;
    end
    f_mtip_prev <= EN_setMtip && setMtip_v;
    f_rst_prev <= RST_N;
  end
  always @(*) if (f_init) begin
    // les compteurs du modèle et les drapeaux des files
    assert (f_rq_occ <= 2'd2 && f_rs_occ <= 2'd2 && f_pend <= 2'd1);
    assert (rqs$EMPTY_N == (f_rq_occ != 2'd0));
    assert (rqs$FULL_N == (f_rq_occ != 2'd2));
    assert (rss$EMPTY_N == (f_rs_occ != 2'd0));
    assert (rss$FULL_N == (f_rs_occ != 2'd2));
    // gardes des files (bsc) et pas de CLR
    assert (!rqs$ENQ || rqs$FULL_N);
    assert (!rss$DEQ || rss$EMPTY_N);
    assert (!rqs$CLR && !rss$CLR);
    // jamais de réponse vers une file pleine : system.v peut ignorer RDY_send_rs_put
    assert (!rss$ENQ || rss$FULL_N);
    // chargement initial : étage d'exécution vide, requêtes en vol = émises - consommées, toutes des lectures RAM
    if (!proc_m10_pinit) begin
      assert (!proc_m13_stall && !proc_m1_readRq);
      assert (!proc_m3_pff_rv[97] && !proc_m6_pff_rv[204] && !proc_m9_pff_rv[236]);
      assert ({12'd0, f_inflight} == f_issued - {1'b0, proc_m10_pinitRsOfs});
      if (rqs$ENQ) assert (rqs$D_IN[68:37] < 32'd65536 && !rqs$D_IN[36]);
      if (rqs$DEQ) assert (rqs$D_OUT[68:37] < 32'd65536 && !rqs$D_OUT[36]);
    end else begin
      // exécution : une seule requête en vol, marquée par `stall`
      assert ({2'd0, f_inflight} == {2'd0, proc_m13_stall});
      // donc jamais deux retraits à deux cycles consécutifs (hypothèse de system_props.v)
      assert (!(rqs$DEQ && f_deq_prev));
    end
    // le fil d'interruption
    assert (proc_m13_mtip == f_mtip_prev || !f_rst_prev);
  end
`endif
