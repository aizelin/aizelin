  // ---- Vérification formelle (T3, scripts/formal-system.sh, tâche top_fetch_prove) : l'étage de fetch **dans mkTop.v** ----
  // Référence écrite d'après les règles de Kami (`instFetchRq`, `instFetchRs`, `instFetchRsIgnore`, `modifyPc`) et la
  // définition de son prédicteur de branchement (module BTB : huit entrées indexées par pc[4:2], étiquette {pc[1:0],
  // pc[31:5]}, cible ; prédiction = cible si l'entrée est valide et l'étiquette égale, sinon pc + 4), appliquée à la copie
  // inlinée dans le Verilog engendré. Propriétés : la requête à la mémoire d'instructions porte pc[15:2] (IADDR = 14) ; la réponse est
  // déposée dans f2d avec {instruction lue, pc, pc prédit, époque} et le pc avance au pc prédit ; après une correction la
  // réponse en attente est ignorée sans toucher au pc ; la correction (file w2d = {pc, pc suivant réel}) écrit le pc réel,
  // bascule l'époque, vide f2d et met le prédicteur à jour comme Kami l'écrit (quand elle tire le même cycle qu'une
  // requête ou une réponse d'instruction, bsc l'ordonne après : c'est elle qui fixe le pc et le drapeau) (entrée posée si pc suivant ≠ pc + 1 — c'est
  // bien + 1 dans la source de Kami, non + 4, sans conséquence : un prédicteur ne décide de rien — sinon invalidée si
  // l'étiquette est celle du pc). Dispositions : f2d (`proc_m3_pff_rv`) = valide 97, rawInst 96:65, curPc 64:33,
  // nextPc 32:1, epoch 0 ; w2d (`proc_m7_pff_rv`) = valide 64, prevPc 63:32, nextPc 31:0 ; `btbTargets` 8 × 32 bits,
  // `btbTags` 8 × 29 bits, `btbValid` 8 bits, élément 0 en poids faibles. Tout état admis : contrôle borné de profondeur 1.
`ifdef FORMAL
  wire [31:0] ff_pc = proc_m10_pc;
  wire [2:0]  ff_idx = ff_pc[4:2];
  wire [28:0] ff_tag = {ff_pc[1:0], ff_pc[31:5]};
  wire        ff_hit = proc_m2_btbValid[ff_idx] && (proc_m2_btbTags[ff_idx * 29 +: 29] == ff_tag);
  wire [31:0] ff_pred = ff_hit ? proc_m2_btbTargets[ff_idx * 32 +: 32] : ff_pc + 32'd4;
  wire        ff_rq = WILL_FIRE_RL_proc_m10_instFetchRq, ff_rs = WILL_FIRE_RL_proc_m10_instFetchRs;
  wire        ff_ign = WILL_FIRE_RL_proc_m10_instFetchRsIgnore, ff_mod = WILL_FIRE_RL_proc_m10_modifyPc;
  wire [31:0] ff_wprev = proc_m7_pff_rv$port1__read[63:32], ff_wnext = proc_m7_pff_rv$port1__read[31:0];
  wire [2:0]  ff_widx = ff_wprev[4:2];
  wire [28:0] ff_wtag = {ff_wprev[1:0], ff_wprev[31:5]};
  integer ff_i;
  always @(*) begin
    // requête d'instruction : l'adresse de mot du pc ; la réponse n'est pas (encore) à ignorer
    if (ff_rq) begin
      assert (proc_m10_pinit && proc_m1_bram$EN_readRq && proc_m1_bram$readRq_idx == ff_pc[15:2]);
      assert (proc_m10_pcUpdated$EN && proc_m10_pcUpdated$D_IN == ff_mod);   // modifyPc, s'il tire aussi, l'emporte
    end
    // réponse : f2d reçoit l'instruction lue, le pc, la prédiction et l'époque ; le pc avance à la prédiction
    if (ff_rs) begin
      assert (proc_m10_pinit && !proc_m10_pcUpdated);
      // modifyPc peut tirer le même cycle (bsc l'ordonne après) : il vide f2d et impose le pc réel
      if (ff_mod) assert (!proc_m3_pff_rv$D_IN[97]);
      else assert (proc_m3_pff_rv$D_IN == {1'b1, proc_m1_bram$readRs, ff_pc, ff_pred, proc_m10_fEpoch});
      assert (proc_m10_pc$EN && proc_m10_pc$D_IN == (ff_mod ? ff_wnext : ff_pred));
    end
    // réponse à ignorer après une correction : rien dans f2d, pc intact
    if (ff_ign) begin
      assert (proc_m10_pinit && proc_m10_pcUpdated);
      if (!ff_mod) assert (proc_m3_pff_rv$D_IN == proc_m3_pff_rv$port1__read);   // f2d intacte (hors retrait par le décodage)
      assert (proc_m10_pcUpdated$EN && proc_m10_pcUpdated$D_IN == ff_mod);
      assert (proc_m10_pc$EN == ff_mod);
    end
    // correction : pc réel, époque basculée, f2d vidée, prédicteur mis à jour
    if (ff_mod) begin
      assert (proc_m10_pinit);
      assert (proc_m10_pc$EN && proc_m10_pc$D_IN == ff_wnext);
      assert (proc_m10_fEpoch$EN && proc_m10_fEpoch$D_IN == !proc_m10_fEpoch);
      assert (proc_m10_pcUpdated$EN && proc_m10_pcUpdated$D_IN);
      assert (!proc_m3_pff_rv$D_IN[97]);
      if (ff_wnext != ff_wprev + 32'd1) begin
        assert (proc_m2_btbValid$EN && proc_m2_btbTags$EN && proc_m2_btbTargets$EN);
        for (ff_i = 0; ff_i < 8; ff_i = ff_i + 1)
          if (ff_i == ff_widx) begin
            assert (proc_m2_btbValid$D_IN[ff_i] && proc_m2_btbTags$D_IN[ff_i * 29 +: 29] == ff_wtag);
            assert (proc_m2_btbTargets$D_IN[ff_i * 32 +: 32] == ff_wnext);
          end else begin
            assert (proc_m2_btbValid$D_IN[ff_i] == proc_m2_btbValid[ff_i]);
            assert (proc_m2_btbTags$D_IN[ff_i * 29 +: 29] == proc_m2_btbTags[ff_i * 29 +: 29]);
            assert (proc_m2_btbTargets$D_IN[ff_i * 32 +: 32] == proc_m2_btbTargets[ff_i * 32 +: 32]);
          end
      end else begin
        assert (!proc_m2_btbTags$EN && !proc_m2_btbTargets$EN);
        if (proc_m2_btbTags[ff_widx * 29 +: 29] == ff_wtag) begin
          assert (proc_m2_btbValid$EN);
          for (ff_i = 0; ff_i < 8; ff_i = ff_i + 1)
            assert (proc_m2_btbValid$D_IN[ff_i] == ((ff_i == ff_widx) ? 1'b0 : proc_m2_btbValid[ff_i]));
        end else assert (!proc_m2_btbValid$EN);
      end
    end
  end
`endif
