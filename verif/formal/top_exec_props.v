  // ---- Vérification formelle (T3, scripts/formal-system.sh, tâche top_exec_prove) : l'étage d'exécution **dans mkTop.v** ----
  // Référence écrite d'après l'ISA RISC-V (RV32I chapitres 2.4 à 2.5, RV32M chapitre 7), appliquée à la copie inlinée dans
  // le Verilog engendré de l'expression d'exécution de Kami (`rv32DoExec`, règle execNm) : quand la règle tire, la valeur
  // qu'elle dépose dans la file e2w (champ `val`, bits 31:0 de la structure) égale la fonction ISA de l'instruction, du
  // pc et des deux opérandes lus dans la structure d2e (disposition d2ePack de Kami : val1 = bits 160:129, val2 = 128:97,
  // rawInst = 96:65, curPc = 64:33). Instructions couvertes, pour leurs codages légaux : LUI, AUIPC, JAL et JALR (valeur
  // écrite dans rd : pc + 4), OP-IMM (addi, slti, sltiu, xori, ori, andi, slli, srli, srai), OP (add, sub, sll, slt, sltu,
  // xor, srl, sra, or, and ; mul, mulh, mulhsu, mulhu, div, divu, rem, remu). La division signée est écrite par sa définition
  // (valeurs absolues et signes ; voir m_props.v et divdef.v), le produit bas a son propre multiplieur de 32 bits.
  // Propriété combinatoire sur l'état courant, tout état étant admis : un contrôle borné de profondeur 1 est exhaustif.
`ifdef FORMAL
  wire [31:0] fe_inst = proc_m6_pff_rv[96:65], fe_pc = proc_m6_pff_rv[64:33];
  wire [31:0] fe_a = proc_m6_pff_rv[160:129], fe_b = proc_m6_pff_rv[128:97];
  wire [6:0]  fe_op = fe_inst[6:0], fe_f7 = fe_inst[31:25];
  wire [2:0]  fe_f3 = fe_inst[14:12];
  wire [4:0]  fe_sh = fe_inst[24:20];
  wire [31:0] fe_imm_i = {{20{fe_inst[31]}}, fe_inst[31:20]};
  wire [31:0] fe_imm_u = {fe_inst[31:12], 12'd0};
  // comparaisons et décalages signés, isolés dans leurs fils (contexte signé)
  wire fe_slt_rr = $signed(fe_a) < $signed(fe_b);
  wire fe_slt_ri = $signed(fe_a) < $signed(fe_imm_i);
  wire signed [31:0] fe_sra_r = $signed(fe_a) >>> fe_b[4:0];
  wire signed [31:0] fe_sra_i = $signed(fe_a) >>> fe_sh;
  // extension M (comme m_props.v)
  wire [63:0] fe_as = {{32{fe_a[31]}}, fe_a}, fe_bs = {{32{fe_b[31]}}, fe_b};
  wire [63:0] fe_au = {32'd0, fe_a},          fe_bu = {32'd0, fe_b};
  wire [63:0] fe_p_ss = fe_as * fe_bs, fe_p_su = fe_as * fe_bu, fe_p_uu = fe_au * fe_bu;
  wire [31:0] fe_p_lo = fe_a * fe_b;
  wire [31:0] fe_abs_a = fe_a[31] ? -fe_a : fe_a, fe_abs_b = fe_b[31] ? -fe_b : fe_b;
  wire [31:0] fe_q_abs = fe_abs_a / fe_abs_b, fe_r_abs = fe_abs_a % fe_abs_b;
  wire [31:0] fe_q_s = (fe_a[31] ^ fe_b[31]) ? -fe_q_abs : fe_q_abs;
  wire [31:0] fe_r_s = fe_a[31] ? -fe_r_abs : fe_r_abs;
  wire [31:0] fe_q_u = fe_a / fe_b, fe_r_u = fe_a % fe_b;
  wire fe_bz  = (fe_b == 32'd0);
  wire fe_ovf = (fe_a == 32'h80000000) && (fe_b == 32'hFFFFFFFF);
  reg [31:0] fe_ref;
  reg        fe_legal;   // codage couvert par la référence
  always @(*) begin
    fe_legal = 1'b1; fe_ref = 32'd0;
    case (fe_op)
      7'h37: fe_ref = fe_imm_u;                       // lui
      7'h17: fe_ref = fe_pc + fe_imm_u;               // auipc
      7'h6f, 7'h67: fe_ref = fe_pc + 32'd4;           // jal, jalr : rd <- pc + 4
      7'h13: case (fe_f3)                             // op-imm
        3'd0: fe_ref = fe_a + fe_imm_i;
        3'd1: begin fe_ref = fe_a << fe_sh;  fe_legal = (fe_f7 == 7'h00); end
        3'd2: fe_ref = {31'd0, fe_slt_ri};
        3'd3: fe_ref = {31'd0, fe_a < fe_imm_i};
        3'd4: fe_ref = fe_a ^ fe_imm_i;
        3'd5: begin
          if (fe_f7 == 7'h00) fe_ref = fe_a >> fe_sh;
          else if (fe_f7 == 7'h20) fe_ref = fe_sra_i;
          else fe_legal = 1'b0;
        end
        3'd6: fe_ref = fe_a | fe_imm_i;
        default: fe_ref = fe_a & fe_imm_i;
      endcase
      7'h33: case (fe_f7)                             // op
        7'h00: case (fe_f3)
          3'd0: fe_ref = fe_a + fe_b;
          3'd1: fe_ref = fe_a << fe_b[4:0];
          3'd2: fe_ref = {31'd0, fe_slt_rr};
          3'd3: fe_ref = {31'd0, fe_a < fe_b};
          3'd4: fe_ref = fe_a ^ fe_b;
          3'd5: fe_ref = fe_a >> fe_b[4:0];
          3'd6: fe_ref = fe_a | fe_b;
          default: fe_ref = fe_a & fe_b;
        endcase
        7'h20: case (fe_f3)
          3'd0: fe_ref = fe_a - fe_b;
          3'd5: fe_ref = fe_sra_r;
          default: fe_legal = 1'b0;
        endcase
        7'h01: case (fe_f3)                           // extension M
          3'd0: fe_ref = fe_p_lo;
          3'd1: fe_ref = fe_p_ss[63:32];
          3'd2: fe_ref = fe_p_su[63:32];
          3'd3: fe_ref = fe_p_uu[63:32];
          3'd4: fe_ref = fe_bz ? 32'hFFFFFFFF : fe_ovf ? 32'h80000000 : fe_q_s;
          3'd5: fe_ref = fe_bz ? 32'hFFFFFFFF : fe_q_u;
          3'd6: fe_ref = fe_bz ? fe_a : fe_ovf ? 32'd0 : fe_r_s;
          default: fe_ref = fe_bz ? fe_a : fe_r_u;
        endcase
        default: fe_legal = 1'b0;
      endcase
      default: fe_legal = 1'b0;                        // autres opcodes : hors de cette règle ou d'un autre étage
    endcase
    if (WILL_FIRE_RL_proc_m12_execNm && fe_legal) assert (proc_m9_pff_rv$D_IN[31:0] == fe_ref);
  end
`endif
