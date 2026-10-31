  // ---- Vérification formelle (T3, scripts/formal-system.sh, tâche top_wb_prove) : le retrait sans trap **dans mkTop.v** ----
  // Référence écrite d'après l'ISA RISC-V (RV32IM : chapitres 2 et 7 ; privilégié : conditions d'interruption et de trap,
  // chapitre 3) pour les règles wbNm et wbNmZ, qui retirent une instruction sans mémoire : hors de tout trap, le registre de
  // destination reçoit la valeur calculée à l'exécution (§ top_exec_props.v) et les autres ne changent pas, et le pc suivant
  // réel est celui de l'ISA (cible de jal, de jalr bit 0 effacé, de branchement pris, sinon pc + 4), la file de correction ne
  // recevant {pc, pc réel} que si la prédiction en différait. Les opérandes sont ceux capturés au décodage (val1, val2 de la
  // structure), ceux que Kami emploie pour la condition de désalignement ; la propriété ne porte que sur les états où ils
  // égalent les registres (ce que les marques d'attente garantissent dans tout état atteignable). « Sans trap » est écrit d'après l'ISA et le périmètre du cœur : instruction légale de
  // RV32IM hors système (op, op-imm, lui, auipc, jal, jalr, branchement, fence), cible de saut ou de branchement pris
  // alignée sur 4 (pas de C), pas d'interruption en attente et validée (mtie·mtip ou msie·msip, et le mode l'autorise :
  // toujours en U, MIE en M), fetch permis par la PMP (PmpSpec.pmp_ok ; toujours en mode M), pc aligné. Dispositions : e2w (`proc_m9_pff_rv`) = valide 236, dst 233:229, val1 192:161, val2 160:129, rawInst 128:97,
  // curPc 96:65, nextPc 64:33, val 31:0 ; `proc_m13_priv` (330 bits depuis isa-conf2 : tw 1, mprv 0 en fin de bloc) : mie 169, umode 166, mtie 165, msie 164, msip 162.
  // Tout état admis : contrôle borné de profondeur 1 exhaustif.
`ifdef FORMAL
  wire        fw_fire = WILL_FIRE_RL_proc_m13_wbNm || WILL_FIRE_RL_proc_m13_wbNmZ;
  wire [31:0] fw_inst = proc_m9_pff_rv[128:97], fw_pc = proc_m9_pff_rv[96:65], fw_npc = proc_m9_pff_rv[64:33];
  wire [31:0] fw_a = proc_m9_pff_rv[192:161], fw_b = proc_m9_pff_rv[160:129], fw_val = proc_m9_pff_rv[31:0];
  wire [4:0]  fw_dst = proc_m9_pff_rv[233:229];
  wire [6:0]  fw_op = fw_inst[6:0], fw_f7 = fw_inst[31:25];
  wire [2:0]  fw_f3 = fw_inst[14:12];
  // légalité (RV32IM hors système)
  wire fw_legal_opimm = (fw_f3 != 3'd1 && fw_f3 != 3'd5) || (fw_f3 == 3'd1 && fw_f7 == 7'h00) || (fw_f3 == 3'd5 && (fw_f7 == 7'h00 || fw_f7 == 7'h20));
  wire fw_legal_op = (fw_f7 == 7'h00) || (fw_f7 == 7'h01) || (fw_f7 == 7'h20 && (fw_f3 == 3'd0 || fw_f3 == 3'd5));
  wire fw_legal = (fw_op == 7'h37) || (fw_op == 7'h17) || (fw_op == 7'h6f) || (fw_op == 7'h67 && fw_f3 == 3'd0) ||
                  (fw_op == 7'h63 && fw_f3 != 3'd2 && fw_f3 != 3'd3) || (fw_op == 7'h13 && fw_legal_opimm) ||
                  (fw_op == 7'h33 && fw_legal_op) || (fw_op == 7'h0f && (fw_f3 == 3'd0 || fw_f3 == 3'd1));
  // pc suivant selon l'ISA, sur les opérandes capturés
  wire [31:0] fw_imm_j = {{12{fw_inst[31]}}, fw_inst[19:12], fw_inst[20], fw_inst[30:21], 1'b0};
  wire [31:0] fw_imm_b = {{20{fw_inst[31]}}, fw_inst[7], fw_inst[30:25], fw_inst[11:8], 1'b0};
  wire [31:0] fw_imm_i = {{20{fw_inst[31]}}, fw_inst[31:20]};
  reg fw_take;
  always @(*) case (fw_f3)
    3'd0: fw_take = (fw_a == fw_b);
    3'd1: fw_take = (fw_a != fw_b);
    3'd4: fw_take = ($signed(fw_a) < $signed(fw_b));
    3'd5: fw_take = !($signed(fw_a) < $signed(fw_b));
    3'd6: fw_take = (fw_a < fw_b);
    3'd7: fw_take = !(fw_a < fw_b);
    default: fw_take = 1'b0;
  endcase
  wire        fw_jump = (fw_op == 7'h6f) || (fw_op == 7'h67) || (fw_op == 7'h63 && fw_take);
  wire [31:0] fw_target = (fw_op == 7'h6f) ? fw_pc + fw_imm_j : (fw_op == 7'h67) ? (fw_a + fw_imm_i) & ~32'd1 : fw_pc + fw_imm_b;
  wire [31:0] fw_real = fw_jump ? fw_target : fw_pc + 32'd4;
  // sans trap
  // PMP du fetch (PmpSpec.pmp_ok, accès Instr de 4 octets au pc aligné : un seul mot w) : la première entrée TOR
  // (bit 3 de son octet de pmpcfg0) dont la région [pmpaddr(i-1), pmpaddr(i)) (pmpaddr(-1) = 0) touche w décide ;
  // en mode U elle doit contenir w et porter X (bit 2) ; aucune entrée : refus en mode U. En mode M : toujours permis.
  function fw_pmp_fetch_ok;
    input [31:0] cfg0; input [31:0] a0; input [31:0] a1; input [31:0] a2; input [31:0] a3; input [31:0] pc; input umode;
    reg [31:0] w; reg [31:0] lo [0:3]; reg [31:0] hi [0:3]; reg [7:0] cf [0:3]; integer i; reg decided;
    begin
      w = {{2'b00, pc[31:2]}};
      lo[0] = 32'd0; lo[1] = a0; lo[2] = a1; lo[3] = a2;
      hi[0] = a0; hi[1] = a1; hi[2] = a2; hi[3] = a3;
      cf[0] = cfg0[7:0]; cf[1] = cfg0[15:8]; cf[2] = cfg0[23:16]; cf[3] = cfg0[31:24];
      fw_pmp_fetch_ok = !umode; decided = 1'b0;
      for (i = 0; i < 4; i = i + 1)
        if (!decided && cf[i][3] && lo[i] < hi[i] && lo[i] <= w && w < hi[i]) begin
          decided = 1'b1;
          fw_pmp_fetch_ok = !umode || cf[i][2];
        end
    end
  endfunction
  wire fw_umode = proc_m13_priv[166];
  wire fw_irq = (fw_umode || proc_m13_priv[169]) && ((proc_m13_priv[165] && proc_m13_mtip) || (proc_m13_priv[164] && proc_m13_priv[162]));
  wire fw_pmpf = !fw_pmp_fetch_ok(proc_m13_priv[161:130], proc_m13_priv[129:98], proc_m13_priv[97:66], proc_m13_priv[65:34], proc_m13_priv[33:2], fw_pc, fw_umode);
  wire fw_notrap = fw_legal && !(fw_jump && fw_target[1:0] != 2'b00) && !fw_irq && !fw_pmpf && fw_pc[1:0] == 2'b00;
  // opérandes capturés cohérents avec le banc de registres (ce que les marques d'attente garantissent dans tout état
  // atteignable ; Kami lit le banc pour la cible, les opérandes capturés pour le désalignement)
  wire fw_cons = (fw_a == proc_m4_rf[fw_inst[19:15] * 32 +: 32]) && (fw_b == proc_m4_rf[fw_inst[24:20] * 32 +: 32]);
  integer fw_i;
  always @(*) if (fw_fire && fw_notrap && fw_cons) begin
    // correction du pc : seulement si la prédiction différait, vers le pc réel
    assert (proc_m7_pff_rv$EN_port0__write == (fw_npc != fw_real));
    if (proc_m7_pff_rv$EN_port0__write) assert (proc_m7_pff_rv$port0__write_1 == {1'b1, fw_pc, fw_real});
    // registre de destination : la valeur de l'exécution (wbNm), rien (wbNmZ, destination x0)
    if (WILL_FIRE_RL_proc_m13_wbNm) begin
      assert (fw_dst != 5'd0 && proc_m4_rf$EN);
      for (fw_i = 0; fw_i < 32; fw_i = fw_i + 1)
        if (fw_i == fw_dst) assert (proc_m4_rf$D_IN[fw_i*32 +: 32] == fw_val);
        else                assert (proc_m4_rf$D_IN[fw_i*32 +: 32] == proc_m4_rf[fw_i*32 +: 32]);
    end else begin
      assert (fw_dst == 5'd0 && !proc_m4_rf$EN);
    end
    // ni requête mémoire ni mise en attente
    assert (!(proc_m13_stall$EN && proc_m13_stall$D_IN));
  end
`endif
