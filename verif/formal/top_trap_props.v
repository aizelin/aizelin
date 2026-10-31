  // ---- Vérification formelle (T3, scripts/formal-system.sh, tâche top_trap_prove) : l'entrée en trap au retrait **dans mkTop.v** ----
  // Référence écrite d'après la spécification privilégiée en Coq du projet (proofs/priv : CsrSpec.trap_hw_i, trap_target,
  // mret_hw, sys_post ; PrivPlatform.irq_pend, irq_takenR, irq_code, irq_final, trap_ok), elle-même recoupée par Sail et QEMU
  // (T2) — et non d'après l'expression imprimée par Kami : c'est l'imprimeur et bsc que l'on vérifie ici. Règles wbNm et
  // wbNmZ, en mode M et à pc aligné (sans faute PMP de fetch, qui n'existe qu'en mode U), opérandes capturés :
  //  1. interruption prise — source en attente et activée (mtie·mtip ou msie·msip), MIE posé — : mepc = pc, mcause = 2^31 + 3
  //     (logicielle, prioritaire) ou + 7 (timer), mtval = 0 ;
  //  2. sinon, saut ou branchement pris à cible désalignée : cause 0, mtval = la cible (A2.2) ;
  //  3. sinon, ecall : cause 11 (mode M) ; ebreak : cause 3 ; mtval = 0 ;
  //  4. sinon, mret : pas de trap — pc = mepc, MIE ← MPIE, MPIE ← 1, MPP ← 0, mode ← MPP ;
  //  5. sinon, instruction illégale hors système (opcode inconnu, funct3/funct7 interdits) : cause 2, mtval = le mot, ou ses
  //     16 bits bas quand ses deux bits bas ne valent pas 11 (codage d'une instruction de 16 bits ; DecodeValid.ill_tval).
  // Entrée en trap (1, 2, 3, 5) : mepc = pc & ~3, mcause, mtval, MIE ← 0, MPIE ← MIE, MPP ← 1 (mode M), mode ← M, le reste
  // du bloc privilégié inchangé, pc suivant réel = mtvec & ~3 (la correction part si la prédiction différait), registre non
  // écrit, pas d'attente. L'ordre 1 > 2 > 3 > 5 est celui du matériel ; la spécification admet l'une ou l'autre issue quand
  // une interruption est en attente (sat_step_irq). Les instructions CSR et les fautes PMP de fetch (mode U) sont hors de
  // cette propriété. Dispositions : e2w (`proc_m9_pff_rv`) = dst 233:229, val1 192:161, val2 160:129, rawInst 128:97,
  // curPc 96:65, nextPc 64:33 ; `proc_m13_priv` = mscratch 327:296, mtvec 295:264, mepc 263:232, mcause 231:200,
  // mtval 199:168, mie 167, mpie 166, mppm 165, umode 164, mtie 163, msie 162, meie 161, msip 160, pmp 159:0.
  // États où la destination de la structure est le champ rd (ce que le décodage garantit) ; sinon tout état admis :
  // contrôle borné de profondeur 1 exhaustif.
`ifdef FORMAL
  wire        ft_fire = WILL_FIRE_RL_proc_m13_wbNm || WILL_FIRE_RL_proc_m13_wbNmZ;
  wire [31:0] ft_inst = proc_m9_pff_rv[128:97], ft_pc = proc_m9_pff_rv[96:65], ft_npc = proc_m9_pff_rv[64:33];
  wire [31:0] ft_a = proc_m9_pff_rv[192:161], ft_b = proc_m9_pff_rv[160:129];
  wire [6:0]  ft_op = ft_inst[6:0], ft_f7 = ft_inst[31:25];
  wire [2:0]  ft_f3 = ft_inst[14:12];
  wire [327:0] ft_pv = proc_m13_priv, ft_nv = proc_m13_priv$D_IN;
  wire [31:0] ft_mtvec = ft_pv[295:264], ft_mepc = ft_pv[263:232];
  wire ft_mie = ft_pv[167], ft_mpie = ft_pv[166], ft_mppm = ft_pv[165], ft_umode = ft_pv[164];
  wire ft_mtie = ft_pv[163], ft_msie = ft_pv[162], ft_msip = ft_pv[160];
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
  // les cinq cas
  wire ft_irq   = ((ft_mtie && proc_m13_mtip) || (ft_msie && ft_msip)) && ft_mie;
  wire ft_misal = !ft_irq && ft_jump && ft_target[1:0] != 2'b00;
  wire ft_ecall = !ft_irq && !ft_misal && ft_inst == 32'h00000073;
  wire ft_ebrk  = !ft_irq && !ft_misal && ft_inst == 32'h00100073;
  wire ft_mret  = !ft_irq && !ft_misal && ft_inst == 32'h30200073;
  wire ft_illeg = !ft_irq && !ft_misal && !ft_legal && ft_op != 7'h73;
  wire ft_trap  = ft_irq || ft_misal || ft_ecall || ft_ebrk || ft_illeg;
  wire [31:0] ft_cause = ft_irq ? {1'b1, 28'd0, ((ft_msie && ft_msip) ? 3'd3 : 3'd7)} : ft_misal ? 32'd0 : ft_ecall ? 32'd11 : ft_ebrk ? 32'd3 : 32'd2;
  // mtval d'une instruction illégale : le mot, ou ses 16 bits bas s'il code une instruction de 16 bits (DecodeValid.ill_tval)
  wire [31:0] ft_info  = ft_misal ? ft_target : ft_illeg ? ((ft_inst[1:0] == 2'b11) ? ft_inst : {16'd0, ft_inst[15:0]}) : 32'd0;
  wire [31:0] ft_vec = {ft_mtvec[31:2], 2'b00};
  integer ft_i;
  // structure cohérente : la destination est le champ rd (ce que le décodage garantit, § top_dec_props.v)
  wire ft_cons = (proc_m9_pff_rv[233:229] == ft_inst[11:7]);
  always @(*) if (ft_fire && !ft_umode && ft_pc[1:0] == 2'b00 && ft_cons) begin
    if (ft_trap) begin
      assert (proc_m13_priv$EN);
      assert (ft_nv[263:232] == {ft_pc[31:2], 2'b00});                  // mepc
      assert (ft_nv[231:200] == ft_cause);                              // mcause
      assert (ft_nv[199:168] == ft_info);                               // mtval
      assert (!ft_nv[167] && ft_nv[166] == ft_mie && ft_nv[165] && !ft_nv[164]);   // MIE, MPIE, MPP, mode
      assert (ft_nv[327:264] == ft_pv[327:264] && ft_nv[163:160] == ft_pv[163:160] && ft_nv[159:0] == ft_pv[159:0]);
      assert (proc_m7_pff_rv$EN_port0__write == (ft_npc != ft_vec));
      if (proc_m7_pff_rv$EN_port0__write) assert (proc_m7_pff_rv$port0__write_1 == {1'b1, ft_pc, ft_vec});
      if (proc_m4_rf$EN) assert (proc_m4_rf$D_IN == proc_m4_rf);
      assert (!(proc_m13_stall$EN && proc_m13_stall$D_IN));
    end
    if (ft_mret) begin
      assert (proc_m13_priv$EN);
      assert (ft_nv[167] == ft_mpie && ft_nv[166] && !ft_nv[165] && ft_nv[164] == !ft_mppm);   // MIE ← MPIE, MPIE ← 1, MPP ← 0, mode ← MPP
      assert (ft_nv[327:168] == ft_pv[327:168] && ft_nv[163:160] == ft_pv[163:160] && ft_nv[159:0] == ft_pv[159:0]);
      assert (proc_m7_pff_rv$EN_port0__write == (ft_npc != ft_mepc));
      if (proc_m7_pff_rv$EN_port0__write) assert (proc_m7_pff_rv$port0__write_1 == {1'b1, ft_pc, ft_mepc});
      if (proc_m4_rf$EN) assert (proc_m4_rf$D_IN == proc_m4_rf);
    end
  end
`endif
