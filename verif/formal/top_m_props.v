  // ---- Vérification formelle (T3, scripts/formal-system.sh, tâche top_m_prove) : l'extension M **dans mkTop.v** ----
  // Même référence ISA que verif/formal/m_props.v (enveloppe compilée à part), appliquée cette fois à la copie inlinée
  // dans le Verilog engendré : quand la règle execNm tire sur une instruction M (opcode OP, funct7 = 1), la valeur
  // qu'elle dépose dans la file e2w (champ `val`, bits 31:0 de la structure) égale la fonction ISA des deux opérandes
  // de la structure d2e (val1 = bits 160:129, val2 = bits 128:97, rawInst = bits 96:65 ; disposition d2ePack de Kami).
  // Propriété combinatoire sur l'état courant, tout état étant admis : un contrôle borné de profondeur 1 est exhaustif.
`ifdef FORMAL
  wire [31:0] fm_inst = proc_m6_pff_rv[96:65];
  wire [31:0] fm_a = proc_m6_pff_rv[160:129], fm_b = proc_m6_pff_rv[128:97];
  wire [2:0]  fm_f3 = fm_inst[14:12];
  wire        fm_is_m = (fm_inst[6:0] == 7'h33) && (fm_inst[31:25] == 7'h1);
  wire [63:0] fm_as = {{32{fm_a[31]}}, fm_a}, fm_bs = {{32{fm_b[31]}}, fm_b};
  wire [63:0] fm_au = {32'd0, fm_a},          fm_bu = {32'd0, fm_b};
  wire [63:0] fm_p_ss = fm_as * fm_bs, fm_p_su = fm_as * fm_bu, fm_p_uu = fm_au * fm_bu;
  wire [31:0] fm_p_lo = fm_a * fm_b;
  wire [31:0] fm_abs_a = fm_a[31] ? -fm_a : fm_a, fm_abs_b = fm_b[31] ? -fm_b : fm_b;
  wire [31:0] fm_q_abs = fm_abs_a / fm_abs_b, fm_r_abs = fm_abs_a % fm_abs_b;
  wire [31:0] fm_q_s = (fm_a[31] ^ fm_b[31]) ? -fm_q_abs : fm_q_abs;
  wire [31:0] fm_r_s = fm_a[31] ? -fm_r_abs : fm_r_abs;
  wire [31:0] fm_q_u = fm_a / fm_b, fm_r_u = fm_a % fm_b;
  wire fm_bz  = (fm_b == 32'd0);
  wire fm_ovf = (fm_a == 32'h80000000) && (fm_b == 32'hFFFFFFFF);
  reg [31:0] fm_ref;
  always @(*) begin
    case (fm_f3)
      3'd0: fm_ref = fm_p_lo;
      3'd1: fm_ref = fm_p_ss[63:32];
      3'd2: fm_ref = fm_p_su[63:32];
      3'd3: fm_ref = fm_p_uu[63:32];
      3'd4: fm_ref = fm_bz ? 32'hFFFFFFFF : fm_ovf ? 32'h80000000 : fm_q_s;
      3'd5: fm_ref = fm_bz ? 32'hFFFFFFFF : fm_q_u;
      3'd6: fm_ref = fm_bz ? fm_a : fm_ovf ? 32'd0 : fm_r_s;
      default: fm_ref = fm_bz ? fm_a : fm_r_u;
    endcase
    if (WILL_FIRE_RL_proc_m12_execNm && fm_is_m) assert (proc_m9_pff_rv$D_IN[31:0] == fm_ref);
  end
`endif
