  // ---- Vérification formelle (T14, scripts/formal-system.sh, tâches top_gap_prove et full_gap_prove) : borne en
  // cycles entre deux retraits, **dans mkTop.v** ----
  // Après le chargement initial, le dernier étage retire une instruction (ou prend son trap) au moins une fois
  // tous les GAP_N + 1 cycles : f_gap compte les cycles écoulés sans qu'une règle de retrait tire (wbNm, wbNmZ,
  // repLd, repLdZ, repSt, reqLdF, reqStF ; reqLd et reqSt émettent une requête sans retirer, wrongEpoch abandonne
  // une instruction d'époque périmée). Induction sur le pipeline entier (k = GAP_N + 2), avec top_props.v et
  // top_epoch_props.v, et deux invariants sans lesquels un état de départ quelconque peut être bloqué :
  //  - un drapeau levé du tableau des registres en attente (sbFlags) désigne la destination d'une instruction en
  //    vol, dans d2e, dans e2w ou en attente de la réponse de la mémoire (KamiPipeInvC.p3st_prog_inv en Rocq) ;
  //  - une instruction en vol est de classe chargement (0), rangement (1) ou normale (3) : le décodage ne produit
  //    pas la classe 2, qu'aucune règle du dernier étage ne retire.
  // En composition avec le vrai system.v (GAP_COMPOSE), la borne vaut tant qu'aucune requête n'a visé une adresse
  // que system.v ne sert pas (f_lost de top_compose.v : hors de la fenêtre RAM et des dix registres MMIO, le cœur
  // attend la réponse pour toujours).
  // Dispositions : d2e (`proc_m6_pff_rv`) valide 204, classe 203:202, destination 201:197, de même `proc_m13_stalled` ;
  // e2w (`proc_m9_pff_rv`) valide 236, classe 235:234, destination 233:229.
`ifdef FORMAL
`ifndef GAP_N
`define GAP_N 8'd8
`endif
  reg [7:0] f_gap = 8'd0;
  wire f_retire = WILL_FIRE_RL_proc_m13_repLd || WILL_FIRE_RL_proc_m13_repLdZ || WILL_FIRE_RL_proc_m13_repSt ||
                  WILL_FIRE_RL_proc_m13_reqLdF || WILL_FIRE_RL_proc_m13_reqStF ||
                  WILL_FIRE_RL_proc_m13_wbNm || WILL_FIRE_RL_proc_m13_wbNmZ;
  always @(posedge CLK)
    if (RST_N == 1'b0 || !proc_m10_pinit || f_retire) f_gap <= 8'd0;
    else if (f_gap != 8'd255) f_gap <= f_gap + 8'd1;
  wire f_d2e_w = proc_m6_pff_rv[204] && (proc_m6_pff_rv[203:202] == 2'h0 || proc_m6_pff_rv[203:202] == 2'h3);
  wire f_e2w_w = proc_m9_pff_rv[236] && (proc_m9_pff_rv[235:234] == 2'h0 || proc_m9_pff_rv[235:234] == 2'h3);
  wire f_st_w  = proc_m13_stall && (proc_m13_stalled[203:202] == 2'h0 || proc_m13_stalled[203:202] == 2'h3);
`ifdef GAP_COMPOSE
  wire f_gap_off = f_lost;
`else
  wire f_gap_off = 1'b0;
`endif
  integer f_i;
  always @(*) if (f_init) begin
    assert (f_gap <= `GAP_N || f_gap_off);
    for (f_i = 0; f_i < 32; f_i = f_i + 1)
      if (proc_m5_sbFlags[f_i])
        assert ((f_d2e_w && proc_m6_pff_rv[201:197] == f_i) || (f_e2w_w && proc_m9_pff_rv[233:229] == f_i) ||
                (f_st_w && proc_m13_stalled[201:197] == f_i));
    if (proc_m6_pff_rv[204]) assert (proc_m6_pff_rv[203:202] != 2'h2);
    if (proc_m9_pff_rv[236]) assert (proc_m9_pff_rv[235:234] != 2'h2);
    if (proc_m13_stall) assert (proc_m13_stalled[203:202] == 2'h0 || proc_m13_stalled[203:202] == 2'h1);
  end
`ifdef LOAD_GAP
  // ---- Chargement du programme (T14, lot 5.5 b ; tâche full_load_prove, avec le vrai system.v : GAP_COMPOSE) ----
  // Pendant le chargement initial (pinit faux), une règle de chargement (pgmInitRq, pgmInitRqEnd, pgmInitRs,
  // pgmInitRsEnd) tire au moins une fois tous les LOAD_N + 1 cycles : f_lgap compte les cycles écoulés sans qu'aucune ne
  // tire.  Comme le chargement compte au plus 2 · 2^instrMemSizeLg + 2 règles (les mesures KamiHwProg.MuIs), il finit en
  // au plus (LOAD_N + 1) · (2 · 2^instrMemSizeLg + 2) cycles.
  reg [7:0] f_lgap = 8'd0;
`ifdef LOAD_MUT_NOEV
  // Contre-épreuve (tâche full_load_mut) : le moniteur ne voit plus aucune règle de chargement ; f_lgap ne se remet à
  // zéro qu'à la fin du chargement et doit donc dépasser LOAD_N en LOAD_N + 2 cycles.
  wire f_load_ev = 1'b0;
`else
  wire f_load_ev = WILL_FIRE_RL_proc_m10_pgmInitRq || WILL_FIRE_RL_proc_m10_pgmInitRqEnd ||
                   WILL_FIRE_RL_proc_m10_pgmInitRs || WILL_FIRE_RL_proc_m10_pgmInitRsEnd;
`endif
  always @(posedge CLK)
    if (RST_N == 1'b0 || proc_m10_pinit || f_load_ev) f_lgap <= 8'd0;
    else if (f_lgap != 8'd255) f_lgap <= f_lgap + 8'd1;
  always @(*) if (f_init && !proc_m10_pinit) assert (f_lgap <= `LOAD_N);
`endif
`endif
