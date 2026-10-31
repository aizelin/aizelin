  // ---- Vérification formelle (T3, scripts/formal-system.sh, tâche top_mem_prove) : l'étage mémoire et le retrait **dans mkTop.v** ----
  // Référence écrite d'après l'ISA RISC-V (chargements et rangements, chapitre 2.6 ; sauts et branchements, 2.5) et le
  // protocole de requête de Kami (`RqFromProc` : adresse, op, octets, donnée ; voir t6-system-formel.md §1.1), appliquée à
  // la copie inlinée dans le Verilog engendré des règles reqLd, reqSt (émission de la requête, mise en attente) et repLd,
  // repLdZ, repSt (réponse). Le retrait des instructions sans mémoire (wbNm) passe par la logique des traps et des CSR
  // (instruction illégale, system, interruptions, PMP de fetch, pc désaligné) : hors de cette propriété. Dispositions : e2w (`proc_m9_pff_rv`)
  // = valide 236, opType 235:234, dst 233:229, addr 228:197, byteEn 196:193, val1 192:161, val2 160:129, rawInst 128:97,
  // curPc 96:65, nextPc 64:33, epoch 32, val 31:0 ; `stalled` = la structure d2e en attente (opType 203:202, dst 201:197,
  // rawInst 96:65, curPc 64:33, nextPc 32:1).
  // Propriétés : la requête émise porte l'adresse décodée, `op` et les octets de la classe, la donnée rs2 d'un rangement
  // (zéro pour un chargement) ; l'instruction est mise en attente telle quelle ; à la réponse d'un chargement, le registre
  // de destination reçoit la valeur étendue selon funct3 (lb/lh signés, lbu/lhu non signés, lw entière) et les autres
  // registres ne changent pas ; à toute réponse, **le pc suivant réel est celui que l'ISA donne à l'instruction en
  // attente** — la fonction générale de Kami (cible de jal, de jalr bit 0 effacé, de branchement pris selon les registres,
  // sinon pc + 4) est comparée à la fonction ISA sur tout état, même une structure en attente incohérente ; pour un
  // chargement ou un rangement réel, c'est pc + 4 — et la file de correction (w2d) ne reçoit {pc, pc suivant réel} que si
  // la prédiction en différait. Tout état admis : contrôle borné de profondeur 1 exhaustif.
`ifdef FORMAL
  // pc suivant selon l'ISA pour l'instruction `i` au pc `p`, registres `r`
  function [31:0] fx_isa_npc;
    input [31:0] i; input [31:0] p; input [1023:0] r;
    reg [31:0] r1, r2; reg [31:0] imm_j, imm_b, imm_i; reg take;
    begin
      r1 = r[i[19:15] * 32 +: 32]; r2 = r[i[24:20] * 32 +: 32];
      imm_j = {{12{i[31]}}, i[19:12], i[20], i[30:21], 1'b0};
      imm_b = {{20{i[31]}}, i[7], i[30:25], i[11:8], 1'b0};
      imm_i = {{20{i[31]}}, i[31:20]};
      case (i[14:12])
        3'd0: take = (r1 == r2);
        3'd1: take = (r1 != r2);
        3'd4: take = ($signed(r1) < $signed(r2));
        3'd5: take = !($signed(r1) < $signed(r2));
        3'd6: take = (r1 < r2);
        3'd7: take = !(r1 < r2);
        default: take = 1'b0;
      endcase
      case (i[6:0])
        7'h6f: fx_isa_npc = p + imm_j;
        7'h67: fx_isa_npc = (r1 + imm_i) & ~32'd1;
        7'h63: fx_isa_npc = take ? p + imm_b : p + 32'd4;
        default: fx_isa_npc = p + 32'd4;
      endcase
    end
  endfunction
  wire [31:0] fx_addr = proc_m9_pff_rv[228:197], fx_val1 = proc_m9_pff_rv[192:161];
  wire [3:0]  fx_be = proc_m9_pff_rv[196:193];
  wire        fx_rqld = WILL_FIRE_RL_proc_m13_reqLd, fx_rqst = WILL_FIRE_RL_proc_m13_reqSt;
  wire        fx_rpld = WILL_FIRE_RL_proc_m13_repLd, fx_rpldz = WILL_FIRE_RL_proc_m13_repLdZ, fx_rpst = WILL_FIRE_RL_proc_m13_repSt;
  wire [4:0]  fx_dst = proc_m13_stalled[201:197];
  wire [2:0]  fx_f3 = proc_m13_stalled[79:77];
  wire [31:0] fx_inst = proc_m13_stalled[96:65], fx_pc = proc_m13_stalled[64:33], fx_npc = proc_m13_stalled[32:1];
  wire [31:0] fx_real = fx_isa_npc(fx_inst, fx_pc, proc_m4_rf);
  wire [31:0] fx_data = rss$D_OUT;
  reg  [31:0] fx_ext;
  integer fx_i;
  always @(*) begin
    case (fx_f3)
      3'd0: fx_ext = {{24{fx_data[7]}}, fx_data[7:0]};     // lb
      3'd1: fx_ext = {{16{fx_data[15]}}, fx_data[15:0]};   // lh
      3'd4: fx_ext = {24'd0, fx_data[7:0]};                // lbu
      3'd5: fx_ext = {16'd0, fx_data[15:0]};               // lhu
      default: fx_ext = fx_data;                           // lw
    endcase
    // émission : la requête et la mise en attente
    if (fx_rqld) begin
      assert (proc_m9_pff_rv[235:234] == 2'd0);
      assert (rqs$ENQ && rqs$D_IN == {fx_addr, 1'b0, 4'd0, 32'd0});
    end
    if (fx_rqst) begin
      assert (proc_m9_pff_rv[235:234] == 2'd1);
      assert (rqs$ENQ && rqs$D_IN == {fx_addr, 1'b1, fx_be, fx_val1});
    end
    if (fx_rqld || fx_rqst) begin
      assert (proc_m13_stall$EN && proc_m13_stall$D_IN);
      assert (proc_m13_stalled$EN && proc_m13_stalled$D_IN == proc_m9_pff_rv[235:32]);
    end
    // réponse d'un chargement : le registre de destination, les autres inchangés
    if (fx_rpld) begin
      assert (proc_m13_stalled[203:202] == 2'd0 && fx_dst != 5'd0 && rss$DEQ);
      assert (proc_m4_rf$EN);
      for (fx_i = 0; fx_i < 32; fx_i = fx_i + 1)
        if (fx_i == fx_dst) assert (proc_m4_rf$D_IN[fx_i*32 +: 32] == fx_ext);
        else                assert (proc_m4_rf$D_IN[fx_i*32 +: 32] == proc_m4_rf[fx_i*32 +: 32]);
    end
    if (fx_rpldz) assert (proc_m13_stalled[203:202] == 2'd0 && fx_dst == 5'd0 && rss$DEQ);
    if (fx_rpst)  assert (proc_m13_stalled[203:202] == 2'd1 && rss$DEQ);
    // toute réponse : fin de l'attente, pc suivant réel de l'ISA, correction seulement si la prédiction différait
    if (fx_rpld || fx_rpldz || fx_rpst) begin
      assert (proc_m13_stall$EN && !proc_m13_stall$D_IN);
      assert (proc_m7_pff_rv$EN_port0__write == (fx_npc != fx_real));
      if (proc_m7_pff_rv$EN_port0__write) assert (proc_m7_pff_rv$port0__write_1 == {1'b1, fx_pc, fx_real});
    end
  end
`endif
