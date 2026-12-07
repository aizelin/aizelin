  // ---- Composition avec le vrai system.v (scripts/formal-system.py --compose, tâche full_prove) ----
  // Les trois hypothèses de top_props.v sur system.v deviennent des assertions. Pour l'induction, le compteur f_pend
  // (requêtes retirées, pas encore répondues) est relié à l'histoire visible depuis mkTop : une requête de la fenêtre
  // RAM (64 Kio, LGSZW = 14 dans system.v) est servie le cycle suivant, un registre MMIO connu le cycle même, une
  // adresse hors des deux n'est jamais servie (f_lost : le cœur attend alors pour toujours — constat T6).
  wire [31:0] f_addr = rqs$D_OUT[68:37];
  wire f_is_ram  = f_addr < 32'h00010000;
  wire f_is_mmio = (f_addr == 32'h10012008 || f_addr == 32'h1001200c || f_addr == 32'h10024018 ||
                    f_addr == 32'h10024048 || f_addr == 32'h1002404c || f_addr == 32'h10012038 ||
                    f_addr == 32'h02004000 || f_addr == 32'h02004004 ||
                    f_addr == 32'h0200BFF8 || f_addr == 32'h0200BFFC);
  reg f_ram_deq_prev = 1'b0;   // une requête RAM a été retirée au cycle précédent : sa réponse arrive ce cycle
  reg f_lost = 1'b0;           // une requête hors fenêtre et hors registres connus a été retirée : jamais servie
  always @(posedge CLK) begin
    if (RST_N == 1'b0) begin f_ram_deq_prev <= 1'b0; f_lost <= 1'b0; end
    else begin
      f_ram_deq_prev <= rqs$DEQ && f_is_ram;
      if (rqs$DEQ && !f_is_ram && !f_is_mmio) f_lost <= 1'b1;
    end
  end
  always @(*) begin
    assert (EN_obtain_rq_get == RDY_obtain_rq_get);
    assert (!EN_send_rs_put || f_pend != 2'd0 || rqs$DEQ);
    assert (f_pend == 2'd0 || EN_send_rs_put || f_lost);
  end
  always @(*) if (f_init) begin
    assert (f_pend == {1'b0, f_ram_deq_prev} + {1'b0, f_lost});
    if (!proc_m10_pinit) assert (!f_lost);
  end
  // mise sous tension : files vides (EMPTY_N = 0 au premier cycle, avant le reset synchrone : les `initial` de FIFO2.v
  // sont sous translate_off et ignorés par Yosys, c'est la mise sous tension à zéro des bascules de l'ECP5 qui le donne ;
  // sans cette hypothèse le premier cycle présenterait une requête fantôme que la RAM de system.v servirait)
  always @(*) if (!f_init) assume (!rqs$EMPTY_N && !rss$EMPTY_N);
  // ---- Hypothèses du lien system.v <-> sysMem (t6_link_props.v) sur le cœur, prouvées du vrai mkTop.v ----
  // À chaque retrait d'une requête par system.v, de la place pour sa réponse dans le modèle : réponses déjà dans rss,
  // plus la réponse de la RAM en route, moins le retrait du cycle, au plus une ; aucun dépôt de requête ni retrait de
  // réponse après une requête perdue.
  always @(*) if (f_init) begin
    if (rqs$DEQ) assert ({1'b0, f_rs_occ} + {2'b0, f_ram_deq_prev} - {2'b0, rss$DEQ} <= 3'd1);
    if (f_lost) assert (!rqs$ENQ && !rss$DEQ);
  end
