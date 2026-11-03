  // ---- Vérification formelle (T3, scripts/formal-system.sh, tâche top_trap_prove) : l'entrée en trap au retrait **dans mkTop.v** ----
  // Référence écrite d'après la spécification privilégiée en Coq du projet (proofs/priv : CsrSpec.trap_hw_i, trap_target,
  // mret_hw, sys_post ; PrivPlatform.irq_pend, irq_takenR, irq_code, irq_final, trap_ok), elle-même recoupée par Sail et QEMU
  // (T2) — et non d'après l'expression imprimée par Kami : c'est l'imprimeur et bsc que l'on vérifie ici. Règles wbNm et
  // wbNmZ, dans les deux modes, à pc aligné, opérandes capturés :
  //  0. faute PMP du fetch (mode U, PmpSpec.pmp_ok sur l'accès Instr de 4 octets au pc) : cause 1, mtval = pc ;
  //  1. sinon interruption prise — source en attente et activée (mtie·mtip ou msie·msip), et le mode l'autorise (toujours
  //     en U, MIE en M) — : mepc = pc, mcause = 2^31 + 3 (logicielle, prioritaire) ou + 7 (timer), mtval = 0 ;
  //  2. sinon, saut ou branchement pris à cible désalignée : cause 0, mtval = la cible (A2.2) ;
  //  3. sinon, ecall : cause 11 (mode M) ou 8 (mode U) ; ebreak : cause 3 ; mtval = 0 ;
  //  4. sinon, mret : en mode M pas de trap — pc = mepc, MIE ← MPIE, MPIE ← 1, MPP ← 0, mode ← MPP, MPRV ← 0 si MPP ≠ M
  //     (CsrSpec.mret_mprv, lot C d'isa-conf2) — ; en mode U, illégale
  //     (cause 2, mtval 0) ; wfi (0x10500073) : un nop — pc + 4, rien d'écrit (le matériel n'attend pas) ;
  //  5. sinon, instruction illégale hors système (opcode inconnu, funct3/funct7 interdits) : cause 2, mtval = le mot, ou ses
  //     16 bits bas quand ses deux bits bas ne valent pas 11 (codage d'une instruction de 16 bits ; DecodeValid.ill_tval).
  // Entrée en trap (0 à 5) : mepc = pc & ~3, mcause, mtval, MIE ← 0, MPIE ← MIE, MPP ← mode courant (1 = M), mode ← M, le reste
  // du bloc privilégié inchangé, pc suivant réel = mtvec & ~3 (la correction part si la prédiction différait), registre non
  // écrit, pas d'attente. L'ordre 0 > 1 > 2 > 3 > 5 est celui du matériel ; la spécification admet l'une ou l'autre issue
  // quand une interruption est en attente (sat_step_irq). Les instructions CSR sont dans top_csr_props.v. Dispositions : e2w (`proc_m9_pff_rv`) = dst 233:229, val1 192:161, val2 160:129, rawInst 128:97,
  // curPc 96:65, nextPc 64:33 ; `proc_m13_priv` (330 bits depuis isa-conf2) = mscratch 329:298, mtvec 297:266, mepc 265:234,
  // mcause 233:202, mtval 201:170, mie 169, mpie 168, mppm 167, umode 166, mtie 165, msie 164, meie 163, msip 162, pmp 161:2,
  // tw 1, mprv 0 (mstatus.TW et MPRV, en fin de structure ; conservés par le trap ; mret conserve TW, et MPRV seulement s'il
  // retourne en mode M).
  // États où la destination de la structure est le champ rd (ce que le décodage garantit) ; sinon tout état admis :
  // contrôle borné de profondeur 1 exhaustif.
`ifdef FORMAL
  // PMP du fetch (PmpSpec.pmp_ok, accès Instr de 4 octets au pc aligné : un seul mot w) : la première entrée TOR
  // (bit 3 de son octet de pmpcfg0) dont la région [pmpaddr(i-1), pmpaddr(i)) (pmpaddr(-1) = 0) touche w décide ;
  // en mode U elle doit contenir w et porter X (bit 2) ; aucune entrée : refus en mode U. En mode M : toujours permis.
  function ft_pmp_fetch_ok;
    input [31:0] cfg0; input [31:0] a0; input [31:0] a1; input [31:0] a2; input [31:0] a3; input [31:0] pc; input umode;
    reg [31:0] w; reg [31:0] lo [0:3]; reg [31:0] hi [0:3]; reg [7:0] cf [0:3]; integer i; reg decided;
    begin
      w = {{2'b00, pc[31:2]}};
      lo[0] = 32'd0; lo[1] = a0; lo[2] = a1; lo[3] = a2;
      hi[0] = a0; hi[1] = a1; hi[2] = a2; hi[3] = a3;
      cf[0] = cfg0[7:0]; cf[1] = cfg0[15:8]; cf[2] = cfg0[23:16]; cf[3] = cfg0[31:24];
      ft_pmp_fetch_ok = !umode; decided = 1'b0;
      for (i = 0; i < 4; i = i + 1)
        if (!decided && cf[i][3] && lo[i] < hi[i] && lo[i] <= w && w < hi[i]) begin
          decided = 1'b1;
          ft_pmp_fetch_ok = !umode || cf[i][2];
        end
    end
  endfunction
  wire        ft_fire = WILL_FIRE_RL_proc_m13_wbNm || WILL_FIRE_RL_proc_m13_wbNmZ;
  wire [31:0] ft_inst = proc_m9_pff_rv[128:97], ft_pc = proc_m9_pff_rv[96:65], ft_npc = proc_m9_pff_rv[64:33];
  wire [31:0] ft_a = proc_m9_pff_rv[192:161], ft_b = proc_m9_pff_rv[160:129];
  wire [6:0]  ft_op = ft_inst[6:0], ft_f7 = ft_inst[31:25];
  wire [2:0]  ft_f3 = ft_inst[14:12];
  wire [329:0] ft_pv = proc_m13_priv, ft_nv = proc_m13_priv$D_IN;
  wire [31:0] ft_mtvec = ft_pv[297:266], ft_mepc = ft_pv[265:234];
  wire ft_mie = ft_pv[169], ft_mpie = ft_pv[168], ft_mppm = ft_pv[167], ft_umode = ft_pv[166];
  wire ft_mtie = ft_pv[165], ft_msie = ft_pv[164], ft_msip = ft_pv[162];
  // légalité hors système (comme top_wb_props.v)
  wire ft_legal_opimm = (ft_f3 != 3'd1 && ft_f3 != 3'd5) || (ft_f3 == 3'd1 && ft_f7 == 7'h00) || (ft_f3 == 3'd5 && (ft_f7 == 7'h00 || ft_f7 == 7'h20));
  wire ft_legal_op = (ft_f7 == 7'h00) || (ft_f7 == 7'h01) || (ft_f7 == 7'h20 && (ft_f3 == 3'd0 || ft_f3 == 3'd5));
  wire ft_legal = (ft_op == 7'h03) || (ft_op == 7'h23) || (ft_op == 7'h63) || (ft_op == 7'h37) || (ft_op == 7'h17) || (ft_op == 7'h6f) ||
                  (ft_op == 7'h67 && ft_f3 == 3'd0) || (ft_op == 7'h13 && ft_legal_opimm) || (ft_op == 7'h33 && ft_legal_op) ||
                  (ft_op == 7'h0f && (ft_f3 == 3'd0 || ft_f3 == 3'd1));
  // cible d'un saut ou d'un branchement pris, sur les opérandes capturés
  wire [31:0] ft_imm_j = {{12{ft_inst[31]}}, ft_inst[19:12], ft_inst[20], ft_inst[30:21], 1'b0};
  wire [31:0] ft_imm_b = {{20{ft_inst[31]}}, ft_inst[7], ft_inst[30:25], ft_inst[11:8], 1'b0};
  wire [31:0] ft_imm_i = {{20{ft_inst[31]}}, ft_inst[31:20]};
  reg ft_take;
  always @(*) case (ft_f3)
    3'd0: ft_take = (ft_a == ft_b);
    3'd1: ft_take = (ft_a != ft_b);
    3'd4: ft_take = ($signed(ft_a) < $signed(ft_b));
    3'd5: ft_take = !($signed(ft_a) < $signed(ft_b));
    3'd6: ft_take = (ft_a < ft_b);
    3'd7: ft_take = !(ft_a < ft_b);
    default: ft_take = 1'b0;
  endcase
  wire        ft_jump = (ft_op == 7'h6f) || (ft_op == 7'h67 && ft_f3 == 3'd0) || (ft_op == 7'h63 && ft_take);
  wire [31:0] ft_target = (ft_op == 7'h6f) ? ft_pc + ft_imm_j : (ft_op == 7'h67) ? (ft_a + ft_imm_i) & ~32'd1 : ft_pc + ft_imm_b;
  // les cas
  wire ft_pmpf  = !ft_pmp_fetch_ok(ft_pv[161:130], ft_pv[129:98], ft_pv[97:66], ft_pv[65:34], ft_pv[33:2], ft_pc, ft_umode);
  wire ft_irq   = !ft_pmpf && ((ft_mtie && proc_m13_mtip) || (ft_msie && ft_msip)) && (ft_umode || ft_mie);
  wire ft_misal = !ft_pmpf && !ft_irq && ft_jump && ft_target[1:0] != 2'b00;
  wire ft_ecall = !ft_pmpf && !ft_irq && !ft_misal && ft_inst == 32'h00000073;
  wire ft_ebrk  = !ft_pmpf && !ft_irq && !ft_misal && ft_inst == 32'h00100073;
  wire ft_mretx = !ft_pmpf && !ft_irq && !ft_misal && ft_inst == 32'h30200073;
  wire ft_mret  = ft_mretx && !ft_umode;
  wire ft_wfi   = !ft_pmpf && !ft_irq && !ft_misal && ft_inst == 32'h10500073;   // wfi : un nop pour le matériel
  wire ft_illeg = !ft_pmpf && !ft_irq && !ft_misal && ((!ft_legal && ft_op != 7'h73) || (ft_mretx && ft_umode));
  wire ft_trap  = ft_pmpf || ft_irq || ft_misal || ft_ecall || ft_ebrk || ft_illeg;
  wire [31:0] ft_cause = ft_pmpf ? 32'd1 : ft_irq ? {1'b1, 28'd0, ((ft_msie && ft_msip) ? 3'd3 : 3'd7)} : ft_misal ? 32'd0 :
                         ft_ecall ? (ft_umode ? 32'd8 : 32'd11) : ft_ebrk ? 32'd3 : 32'd2;
  // mtval d'une instruction illégale : le mot, ou ses 16 bits bas s'il code une instruction de 16 bits (DecodeValid.ill_tval)
  wire [31:0] ft_info  = ft_pmpf ? ft_pc : ft_misal ? ft_target :
                         (ft_illeg && !(ft_mretx && ft_umode)) ? ((ft_inst[1:0] == 2'b11) ? ft_inst : {16'd0, ft_inst[15:0]}) : 32'd0;
  wire [31:0] ft_vec = {ft_mtvec[31:2], 2'b00};
  integer ft_i;
  // structure cohérente : la destination est le champ rd (ce que le décodage garantit, § top_dec_props.v)
  wire ft_cons = (proc_m9_pff_rv[233:229] == ft_inst[11:7]);
  always @(*) if (ft_fire && ft_pc[1:0] == 2'b00 && ft_cons) begin
    if (ft_trap) begin
      assert (proc_m13_priv$EN);
      assert (ft_nv[265:234] == {ft_pc[31:2], 2'b00});                  // mepc
      assert (ft_nv[233:202] == ft_cause);                              // mcause
      assert (ft_nv[201:170] == ft_info);                               // mtval
      assert (!ft_nv[169] && ft_nv[168] == ft_mie && ft_nv[167] == !ft_umode && !ft_nv[166]);   // MIE, MPIE, MPP, mode
      assert (ft_nv[329:266] == ft_pv[329:266] && ft_nv[165:162] == ft_pv[165:162] && ft_nv[161:0] == ft_pv[161:0]);   // dont tw, mprv
      assert (proc_m7_pff_rv$EN_port0__write == (ft_npc != ft_vec));
      if (proc_m7_pff_rv$EN_port0__write) assert (proc_m7_pff_rv$port0__write_1 == {1'b1, ft_pc, ft_vec});
      if (proc_m4_rf$EN) assert (proc_m4_rf$D_IN == proc_m4_rf);
      assert (!(proc_m13_stall$EN && proc_m13_stall$D_IN));
    end
    if (ft_wfi) begin
      if (proc_m13_priv$EN) assert (ft_nv == ft_pv);
      assert (proc_m7_pff_rv$EN_port0__write == (ft_npc != ft_pc + 32'd4));
      if (proc_m7_pff_rv$EN_port0__write) assert (proc_m7_pff_rv$port0__write_1 == {1'b1, ft_pc, ft_pc + 32'd4});
      if (proc_m4_rf$EN) assert (proc_m4_rf$D_IN == proc_m4_rf);
    end
    if (ft_mret) begin
      assert (proc_m13_priv$EN);
      assert (ft_nv[169] == ft_mpie && ft_nv[168] && !ft_nv[167] && ft_nv[166] == !ft_mppm);   // MIE ← MPIE, MPIE ← 1, MPP ← 0, mode ← MPP
      assert (ft_nv[329:170] == ft_pv[329:170] && ft_nv[165:162] == ft_pv[165:162] && ft_nv[161:1] == ft_pv[161:1]);   // dont tw
      assert (ft_nv[0] == (ft_mppm ? ft_pv[0] : 1'b0));                                            // MPRV ← 0 si retour en U
      assert (proc_m7_pff_rv$EN_port0__write == (ft_npc != ft_mepc));
      if (proc_m7_pff_rv$EN_port0__write) assert (proc_m7_pff_rv$port0__write_1 == {1'b1, ft_pc, ft_mepc});
      if (proc_m4_rf$EN) assert (proc_m4_rf$D_IN == proc_m4_rf);
    end
  end
`endif
