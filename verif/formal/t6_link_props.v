  // ---- Miter T6 : le matériel (system.v + deux FIFO2 + RAM) raffine le modèle Kami `sysMem` ----
  // Le modèle est le Bluespec que l'imprimeur de Kami tire de `sysMem` (KSysMem.v), compilé par bsc : deux files de
  // deux places (m1 : requêtes, m2 : réponses), la mémoire `mmWin` (m3) et le relais `processLd`/`processSt`. Son état
  // est le registre t6_g_* (hors mémoire : l'état mémoire du modèle est, par définition de la correspondance, celui
  // de la RAM du matériel, t6_f_mem). À chaque cycle du matériel, les pas de Kami qui lui correspondent sont appliqués
  // dans cet ordre, par trois copies chaînées de la fonction d'état suivant du modèle :
  //   A  le cœur retire une réponse de rss (deq_rsToProc)          si t6_f_deq
  //   B  system.v retire la requête de tête de rqs et y répond      si en_obtain_rq_get
  //        (relais : deq_rqFromProc, memOp, enq_rsToProc ; processLd ou processSt selon le bit d'écriture)
  //   C  le cœur dépose une requête dans rqs (enq_rqFromProc)       si t6_f_enq
  // La réponse de la RAM n'arrive dans rss qu'au cycle suivant : le modèle l'a déjà déposée (pas B), la
  // correspondance range donc dans m2 les réponses de rss puis la réponse de la RAM en route (ram_rs_en, ram_read).
  // Les réponses aux rangements (et seulement elles) ont une donnée sans signification dans le matériel (le dernier
  // mot lu) là où le modèle rend 0 : le cœur les ignore, elles sont exclues de la comparaison (t6_isst).
  // Les registres des périphériques (mmioExec) sont une entrée du modèle : sa valeur est la réponse instantanée du
  // matériel, seuls l'appel (adresse, argument) et le moment sont comparés.
  reg t6_pr = 1'b0, t6_init = 1'b0, t6_dead = 1'b0;
  reg [1:0] t6_isst = 2'b00;
  (* anyconst *) wire [LGSZW+1:0] t6_B;
  wire t6_hole = !instant_rs_en && !rq_addr_is_bram;
  wire t6_ok = resetn && !t6_dead;
  always @(posedge clk) begin
    t6_pr <= resetn;
    t6_init <= 1'b1;
    if (!resetn) t6_dead <= 1'b0;
    else if (t6_e_rel && t6_hole) t6_dead <= 1'b1;
    if (t6_e_rel) t6_isst[t6_a_m2_enqP_rsToProc] <= t6_op;
  end
  // occupation des files du matériel (FIFO2 : EMPTY_N = non vide, FULL_N = non pleine) et du modèle
  wire [1:0] t6_h1  = !t6_f_rq_ne ? 2'd0 : !t6_f_rq_nf ? 2'd2 : 2'd1;
  wire [1:0] t6_h2r = !t6_f_rs_ne ? 2'd0 : !t6_f_rs_nf ? 2'd2 : 2'd1;
  wire [1:0] t6_h2  = t6_h2r + {1'b0, ram_rs_en};
  wire [1:0] t6_g1  = t6_g_m1_empty_rqFromProc ? 2'd0 : t6_g_m1_full_rqFromProc ? 2'd2 : 2'd1;
  wire [1:0] t6_g2  = t6_g_m2_empty_rsToProc ? 2'd0 : t6_g_m2_full_rsToProc ? 2'd2 : 2'd1;
  // éléments du modèle, dans l'ordre de la file (tête d'abord)
  wire [68:0] t6_g1_e0 = t6_g_m1_deqP_rqFromProc ? t6_g_m1_elt_rqFromProc[137:69] : t6_g_m1_elt_rqFromProc[68:0];
  wire [68:0] t6_g1_e1 = t6_g_m1_deqP_rqFromProc ? t6_g_m1_elt_rqFromProc[68:0] : t6_g_m1_elt_rqFromProc[137:69];
  wire [31:0] t6_g2_e0 = t6_g_m2_deqP_rsToProc ? t6_g_m2_elt_rsToProc[63:32] : t6_g_m2_elt_rsToProc[31:0];
  wire [31:0] t6_g2_e1 = t6_g_m2_deqP_rsToProc ? t6_g_m2_elt_rsToProc[31:0] : t6_g_m2_elt_rsToProc[63:32];
  wire t6_m0 = t6_isst[t6_g_m2_deqP_rsToProc];
  wire t6_m1 = t6_isst[!t6_g_m2_deqP_rsToProc];
  // éléments du matériel : rss d'abord, puis la réponse de la RAM en route
  wire [31:0] t6_h2_e0 = (t6_h2r >= 2'd1) ? t6_f_rs0 : ram_read;
  wire [31:0] t6_h2_e1 = (t6_h2r == 2'd2) ? t6_f_rs1 : ram_read;
  // hypothèses sur le cœur (prouvées du vrai mkTop.v : verif/formal/top_compose.v) : de la place pour la réponse
  // d'une requête relayée (réponses du modèle moins le retrait du cycle : au plus une), plus aucun événement de mémoire
  // après une requête perdue (le cœur attend alors pour toujours)
  wire [2:0] t6_room = {1'b0, t6_g2} - {2'b0, t6_f_deq};
  always @(*) begin
    if (resetn && t6_e_rel) assume (t6_room <= 3'd1);
    if (t6_dead) assume (!t6_f_enq && !t6_f_deq);
    // pas de requête de registre pendant qu'une réponse de la RAM est en route (un seul port de réponse : system_props.v)
    if (ram_rs_en && en_obtain_rq_get) assume (rq_addr_is_bram);
    // mise sous tension : files vides (EMPTY_N = 0 avant le reset synchrone ; voir top_compose.v)
    if (!t6_init) assume (!t6_f_rq_ne && !t6_f_rs_ne);
  end
  // mémoire : l'octet B du modèle après le pas B (calculé depuis la RAM du cycle précédent) est celui de la RAM
  reg [7:0] t6_gmemB = 8'h00;
  wire [7:0] t6_hwB = t6_f_mem[8*t6_B +: 8];
  always @(posedge clk) t6_gmemB <= t6_b_m3_mem[8*t6_B +: 8];
  always @(*) begin
    if (t6_ok) begin
      // codage de FIFO2 cohérent
      assert (t6_f_rq_ne || t6_f_rq_nf);
      assert (t6_f_rs_ne || t6_f_rs_nf);
      // invariant interne des deux files de Kami (simpleFifo) : vide ou pleine => pointeurs égaux, sinon décalés d'un
      assert (!(t6_g_m1_empty_rqFromProc && t6_g_m1_full_rqFromProc));
      assert (!(t6_g_m2_empty_rsToProc && t6_g_m2_full_rsToProc));
      assert ((t6_g_m1_empty_rqFromProc || t6_g_m1_full_rqFromProc) == (t6_g_m1_enqP_rqFromProc == t6_g_m1_deqP_rqFromProc));
      assert ((t6_g_m2_empty_rsToProc || t6_g_m2_full_rsToProc) == (t6_g_m2_enqP_rsToProc == t6_g_m2_deqP_rsToProc));
      // état du modèle = état du matériel
      assert (t6_g1 == t6_h1);
      assert (t6_g2 == t6_h2);
      if (t6_g1 >= 2'd1) assert (t6_g1_e0 == t6_f_rq0);
      if (t6_g1 == 2'd2) assert (t6_g1_e1 == t6_f_rq1);
      if (t6_g2 >= 2'd1) assert (t6_g2_e0 == t6_h2_e0 || t6_m0);
      if (t6_g2 == 2'd2) assert (t6_g2_e1 == t6_h2_e1 || t6_m1);
      if (t6_pr) assert (t6_gmemB == t6_hwB);
      // pas A : la réponse retirée par le cœur est la tête de la file du modèle
      if (t6_e_deq) begin
        assert (t6_a_rdy_deq);
        assert (t6_a_deq == t6_f_rs0 || t6_m0);
      end
      // pas B : le relais est permis exactement pour une requête RAM ou d'un registre connu ; l'appel externe a lieu
      // exactement pour un registre connu, avec la requête pour argument
      if (t6_e_rel && !t6_hole) begin
        assert (t6_op ? t6_b_rdy_st : t6_b_rdy_ld);
        assert (t6_b_mmio_en == instant_rs_en);
        if (t6_b_mmio_en) assert (t6_b_mmio_arg == obtain_rq_get);
      end
      // une requête hors fenêtre et hors registres : le modèle ne peut pas la relayer (le cœur attend pour toujours)
      if (t6_e_rel && t6_hole) assert (!t6_b_rdy_ld && !t6_b_rdy_st);
      // pas C : le modèle accepte ce que la file du matériel accepte
      if (t6_e_enq) assert (t6_c_rdy_enq);
    end
  end
  // atteignabilité : les cas que le miter compare ne sont pas vides (tâche t6_cover)
  always @(*) if (t6_ok) begin
    cover (t6_e_rel && !t6_op && rq_addr_is_bram);                 // chargement dans la RAM relayé
    cover (t6_e_rel && t6_op && rq_addr_is_bram);                  // rangement dans la RAM relayé
    cover (t6_e_rel && instant_rs_en && !t6_op);                   // lecture d'un registre relayée (mmioExec)
    cover (t6_e_rel && instant_rs_en && t6_op);                    // écriture d'un registre relayée (mmioExec)
    cover (t6_e_deq && !t6_m0 && t6_h2r == 2'd2);                  // réponse de chargement retirée, rss pleine
    cover (t6_e_enq && t6_e_rel && t6_e_deq);                      // les trois pas dans un même cycle
    cover (t6_e_rel && t6_hole);                                   // requête perdue
  end
