  // ---- Vérification formelle (T3, scripts/formal-system.sh, tâche top_pmpd_prove) : la PMP des données **dans mkTop.v** ----
  // Référence écrite d'après la spécification privilégiée en Coq (proofs/priv/PmpSpec.v : `pmp_ok` — la première entrée TOR
  // dont la région [pmpaddr(i-1), pmpaddr(i)) en indices de mot touche les mots w0 = addr/4 à w1 = (addr + taille - 1)/4
  // décide : elle doit contenir l'accès entier et, hors mode M, porter R pour un chargement ou W pour un rangement ; sans
  // entrée, l'accès n'est permis qu'en mode M — ; KamiPrivGlue.mem_sz : 1, 2 ou 4 octets selon funct3 ; data_mode_hw : le
  // mode des données est U si umode, ou si MPRV = 1 et MPP = U — isa-conf2 lot C, `rv32PmpUm`), appliquée à la copie inlinée
  // dans le Verilog engendré des règles reqLd, reqSt (requête émise) et reqLdF, reqStF (faute d'accès, A4.2 : trap de cause
  // 5 ou 7, mtval = l'adresse ; C4b : la faute PMP du fetch au pc, mode umode seul, prend le pas, cause 1, mtval = pc).
  // Propriétés : (1) une requête n'est émise que si le fetch et l'accès sont permis par la PMP ; (2) la règle de faute ne
  // tire que si l'un des deux est refusé, et l'entrée en trap est celle de la spécification (mepc = pc & ~3, mcause, mtval,
  // MIE ← 0, MPIE ← MIE, MPP ← mode, mode ← M, le reste du bloc privilégié inchangé — TW et MPRV compris —, pc suivant
  // réel = mtvec & ~3 avec correction si la prédiction différait, registre non écrit, pas de requête, pas d'attente).
  // Dispositions : e2w (`proc_m9_pff_rv`) = valide 236, opType 235:234, addr 228:197, rawInst 128:97, curPc 96:65,
  // nextPc 64:33 ; `proc_m13_priv` (330 bits) = mtvec 297:266, mepc 265:234, mcause 233:202, mtval 201:170, mie 169,
  // mpie 168, mppm 167, umode 166, pmpcfg0 161:130, pmpaddr0 129:98, pmpaddr1 97:66, pmpaddr2 65:34, pmpaddr3 33:2,
  // tw 1, mprv 0. Tout état admis : contrôle borné de profondeur 1 exhaustif.
`ifdef FORMAL
  // PmpSpec.pmp_ok : `um` = mode U effectif ; `st` = rangement (W) sinon chargement (R) ; `x` = accès instruction (X)
  function fd_pmp_ok;
    input [31:0] cfg, a0, a1, a2, a3; input [31:0] w0, w1; input um, st, x;
    reg [31:0] lo, hi; reg [7:0] c; reg found; integer i;
    begin
      found = 1'b0; fd_pmp_ok = !um;   // aucune entrée : permis en mode M seulement
      for (i = 0; i < 4; i = i + 1) begin
        c  = cfg[8*i +: 8];
        lo = (i == 0) ? 32'd0 : (i == 1) ? a0 : (i == 2) ? a1 : a2;
        hi = (i == 0) ? a0 : (i == 1) ? a1 : (i == 2) ? a2 : a3;
        if (!found && c[3] && lo < hi && lo <= w1 && w0 < hi) begin   // première entrée TOR qui touche l'accès
          found = 1'b1;
          fd_pmp_ok = (lo <= w0 && w1 < hi) && (!um || (x ? c[2] : st ? c[1] : c[0]));
        end
      end
    end
  endfunction
  wire        fd_rqld = WILL_FIRE_RL_proc_m13_reqLd, fd_rqst = WILL_FIRE_RL_proc_m13_reqSt;
  wire        fd_ldf = WILL_FIRE_RL_proc_m13_reqLdF, fd_stf = WILL_FIRE_RL_proc_m13_reqStF;
  wire [31:0] fd_inst = proc_m9_pff_rv[128:97], fd_pc = proc_m9_pff_rv[96:65], fd_npc = proc_m9_pff_rv[64:33];
  wire [31:0] fd_addr = proc_m9_pff_rv[228:197];
  wire        fd_st = (fd_inst[6:0] == 7'h23);
  wire [33:0] fd_szm1 = (fd_inst[13:12] == 2'd0) ? 34'd0 : (fd_inst[13:12] == 2'd1) ? 34'd1 : 34'd3;   // taille - 1
  wire [33:0] fd_a34 = {2'b00, fd_addr} + fd_szm1;
  wire [31:0] fd_w0 = fd_addr[31:2], fd_w1 = fd_a34[33:2];                                      // mots touchés
  wire [329:0] fd_pv = proc_m13_priv, fd_nv = proc_m13_priv$D_IN;
  wire [31:0] fd_cfg = fd_pv[161:130], fd_a0 = fd_pv[129:98], fd_a1 = fd_pv[97:66], fd_a2 = fd_pv[65:34], fd_a3 = fd_pv[33:2];
  wire        fd_mie = fd_pv[169], fd_mppm = fd_pv[167], fd_umode = fd_pv[166], fd_mprv = fd_pv[0];
  wire        fd_um = fd_umode || (fd_mprv && !fd_mppm);                                        // rv32PmpUm, data_mode_hw
  wire [33:0] fd_f34 = {2'b00, fd_pc} + 34'd3;                                                  // fetch de 4 octets, pc quelconque
  wire        fd_fetch_ok = fd_pmp_ok(fd_cfg, fd_a0, fd_a1, fd_a2, fd_a3, fd_pc[31:2], fd_f34[33:2], fd_umode, 1'b0, 1'b1);
  wire        fd_data_ok  = fd_pmp_ok(fd_cfg, fd_a0, fd_a1, fd_a2, fd_a3, fd_w0, fd_w1, fd_um, fd_st, 1'b0);
  wire [31:0] fd_cause = !fd_fetch_ok ? 32'd1 : fd_st ? 32'd7 : 32'd5;
  wire [31:0] fd_info  = !fd_fetch_ok ? fd_pc : fd_addr;
  wire [31:0] fd_vec   = {fd_pv[297:268], 2'b00};   // mtvec & ~3
  always @(*) begin
    // (1) une requête émise est permise par la PMP (fetch au pc, puis donnée)
    if (fd_rqld || fd_rqst) assert (fd_fetch_ok && fd_data_ok);
    // (2) la faute ne tire que sur un refus, et entre en trap comme la spécification
    if (fd_ldf || fd_stf) begin
      assert (!(fd_fetch_ok && fd_data_ok));
      assert (proc_m9_pff_rv[235:234] == (fd_stf ? 2'd1 : 2'd0));   // la classe ; la cause et le droit (R/W) suivent l'opcode, comme Kami
      assert (proc_m13_priv$EN);
      assert (fd_nv[265:234] == {fd_pc[31:2], 2'b00});                  // mepc
      assert (fd_nv[233:202] == fd_cause);                              // mcause
      assert (fd_nv[201:170] == fd_info);                               // mtval
      assert (!fd_nv[169] && fd_nv[168] == fd_mie && fd_nv[167] == !fd_umode && !fd_nv[166]);   // MIE, MPIE, MPP, mode
      assert (fd_nv[329:266] == fd_pv[329:266] && fd_nv[165:0] == fd_pv[165:0]);                // le reste, dont TW et MPRV
      assert (proc_m7_pff_rv$EN_port0__write == (fd_npc != fd_vec));
      if (proc_m7_pff_rv$EN_port0__write) assert (proc_m7_pff_rv$port0__write_1 == {1'b1, fd_pc, fd_vec});
      assert (!proc_m4_rf$EN && !proc_m13_stall$EN);
      if (!WILL_FIRE_RL_proc_m10_pgmInitRq && !WILL_FIRE_RL_proc_m10_pgmInitRqEnd) assert (!rqs$ENQ);   // hors chargement initial (tout état admis)
    end
  end
`endif
