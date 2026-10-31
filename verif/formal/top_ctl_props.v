  // ---- Vérification formelle (T3, scripts/formal-system.sh, tâche top_ctl_prove) : le contrôle du pipeline **dans mkTop.v** ----
  // Référence écrite d'après les règles de Kami (`execBypass`, `wrongEpoch`, gardes d'époque de `reqLd`, `reqSt`, `reqLdF`,
  // `reqStF`, `wbNm`, `wbNmZ`), appliquée à la copie inlinée dans le Verilog engendré. Propriétés : un chargement ou un
  // rangement traverse l'étage d'exécution sans calcul (élément e2w = structure d2e, valeur 0) et exactement une des deux
  // règles d'exécution dépose dans e2w ; une instruction dont l'époque n'est plus celle du cœur est abandonnée sans effet
  // (ni requête mémoire, ni correction du pc, ni écriture de registre), seule sa marque de registre en attente est levée ;
  // les règles qui consomment e2w pour exécuter (requêtes, retraits, fautes) n'acceptent qu'une instruction de l'époque
  // courante, et une seule d'entre elles tire par cycle ; une faute (PMP, désalignement) n'émet aucune requête mémoire et
  // ne met pas le cœur en attente. Dispositions : d2e (`proc_m6_pff_rv`) valide 204, opType 203:202 ; e2w (`proc_m9_pff_rv`)
  // valide 236, opType 235:234, dst 233:229, epoch 32 ; `proc_m8_eEpoch` l'époque du cœur ; `proc_m5_sbFlags` les marques.
  // Tout état admis : contrôle borné de profondeur 1 exhaustif.
`ifdef FORMAL
  wire fc_exn = WILL_FIRE_RL_proc_m12_execNm, fc_exb = WILL_FIRE_RL_proc_m12_execBypass;
  wire fc_we = WILL_FIRE_RL_proc_m13_wrongEpoch;
  wire fc_rqld = WILL_FIRE_RL_proc_m13_reqLd, fc_rqst = WILL_FIRE_RL_proc_m13_reqSt;
  wire fc_rqldf = WILL_FIRE_RL_proc_m13_reqLdF, fc_rqstf = WILL_FIRE_RL_proc_m13_reqStF;
  wire fc_wb = WILL_FIRE_RL_proc_m13_wbNm, fc_wbz = WILL_FIRE_RL_proc_m13_wbNmZ;
  wire fc_dec = WILL_FIRE_RL_proc_m11_decodeLd || WILL_FIRE_RL_proc_m11_decodeSt || WILL_FIRE_RL_proc_m11_decodeNm;
  wire fc_init = WILL_FIRE_RL_proc_m10_pgmInitRq || WILL_FIRE_RL_proc_m10_pgmInitRqEnd;   // requêtes du chargement initial
  wire [1:0] fc_e2w_op = proc_m9_pff_rv[235:234];
  wire [4:0] fc_e2w_dst = proc_m9_pff_rv[233:229];
  wire       fc_e2w_ep = proc_m9_pff_rv[32];
  wire [3:0] fc_n = {3'd0, fc_rqld} + {3'd0, fc_rqst} + {3'd0, fc_rqldf} + {3'd0, fc_rqstf} + {3'd0, fc_wb} + {3'd0, fc_wbz} + {3'd0, fc_we};
  always @(*) begin
    // étage d'exécution : une règle au plus, et le passage direct recopie la structure avec une valeur nulle
    assert (!(fc_exn && fc_exb));
    assert (proc_m9_pff_rv$EN_port1__write == (fc_exn || fc_exb));
    if (fc_exb) begin
      assert (proc_m6_pff_rv[204] && proc_m6_pff_rv[203:202] != 2'd3);
      assert (proc_m9_pff_rv$port1__write_1 == {1'b1, proc_m6_pff_rv[203:0], 32'd0});
    end
    if (fc_exn) assert (proc_m6_pff_rv[204] && proc_m6_pff_rv[203:202] == 2'd3);
    // une seule règle consomme e2w par cycle ; toutes exigent un cœur qui n'attend pas
    assert (fc_n <= 4'd1);
    if (fc_n == 4'd1) assert (!proc_m13_stall && proc_m9_pff_rv[236] && proc_m9_pff_rv$EN_port0__write);
    // seule une instruction de l'époque courante s'exécute ; une instruction périmée est abandonnée
    if (fc_rqld || fc_rqst || fc_rqldf || fc_rqstf || fc_wb || fc_wbz) assert (fc_e2w_ep == proc_m8_eEpoch);
    if (fc_we) begin
      assert (fc_e2w_ep != proc_m8_eEpoch);
      assert (rqs$ENQ == fc_init && !proc_m7_pff_rv$EN_port0__write && !proc_m4_rf$EN);   // aucune requête de sa part
      assert (!(proc_m13_stall$EN && proc_m13_stall$D_IN));
      if (!fc_dec) begin
        if (fc_e2w_op == 2'd0 || fc_e2w_op == 2'd3)
          assert (proc_m5_sbFlags$EN && proc_m5_sbFlags$D_IN == (proc_m5_sbFlags & ~(32'd1 << fc_e2w_dst)));
        else
          assert (!proc_m5_sbFlags$EN || proc_m5_sbFlags$D_IN == proc_m5_sbFlags);
      end
    end
    // une faute n'émet pas de requête et ne met pas en attente
    if (fc_rqldf || fc_rqstf) begin
      assert (rqs$ENQ == fc_init);
      assert (!(proc_m13_stall$EN && proc_m13_stall$D_IN));
      if (fc_rqldf) assert (fc_e2w_op == 2'd0);
      if (fc_rqstf) assert (fc_e2w_op == 2'd1);
    end
  end
`endif
