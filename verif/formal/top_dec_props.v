  // ---- Vérification formelle (T3, scripts/formal-system.sh, tâche top_dec_prove) : l'étage de décodage **dans mkTop.v** ----
  // Référence écrite d'après l'ISA RISC-V (formats I et S, chapitre 2.2 ; chargements et rangements, 2.6) et les
  // conventions déclarées de Kami (`rv32Dec` : classe d'instruction, octets d'un rangement), appliquée à la copie inlinée
  // dans le Verilog engendré des règles decodeLd, decodeSt et decodeNm. Quand l'une d'elles tire, l'élément déposé dans la
  // file d2e (disposition d2ePack : valide 204, opType 203:202, dst 201:197, addr 196:165, byteEn 164:161, val1 160:129,
  // val2 128:97, puis rawInst, curPc, nextPc, epoch recopiés de f2d en 96:0) vérifie : la classe (chargement 0, rangement 1,
  // autre 3) est celle de l'opcode et c'est la règle de cette classe qui a tiré ; un chargement porte rd et l'adresse
  // rs1 + immédiat I ; un rangement ne porte pas de destination, l'adresse rs1 + immédiat S, les octets de sb/sh/sw et la
  // donnée rs2 ; une autre instruction porte rd (0 pour un branchement ou fence) et les deux opérandes rs1, rs2 lus dans
  // le banc de registres (`proc_m4_rf`, 32 mots, élément 0 en poids faibles). Propriété combinatoire sur l'état courant,
  // tout état étant admis : un contrôle borné de profondeur 1 est exhaustif.
`ifdef FORMAL
  wire [31:0]  fd_inst = proc_m3_pff_rv[96:65];
  wire [6:0]   fd_op = fd_inst[6:0];
  wire [2:0]   fd_f3 = fd_inst[14:12];
  wire [4:0]   fd_rs1 = fd_inst[19:15], fd_rs2 = fd_inst[24:20], fd_rd = fd_inst[11:7];
  wire [31:0]  fd_rf1 = proc_m4_rf[fd_rs1 * 32 +: 32];
  wire [31:0]  fd_rf2 = proc_m4_rf[fd_rs2 * 32 +: 32];
  wire [31:0]  fd_imm_i = {{20{fd_inst[31]}}, fd_inst[31:20]};
  wire [31:0]  fd_imm_s = {{20{fd_inst[31]}}, fd_inst[31:25], fd_inst[11:7]};
  wire [204:0] fd_new = proc_m6_pff_rv$D_IN;
  wire fd_ld = WILL_FIRE_RL_proc_m11_decodeLd, fd_st = WILL_FIRE_RL_proc_m11_decodeSt, fd_nm = WILL_FIRE_RL_proc_m11_decodeNm;
  wire fd_fire = fd_ld || fd_st || fd_nm;
  wire [1:0] fd_class = (fd_op == 7'h03) ? 2'd0 : (fd_op == 7'h23) ? 2'd1 : 2'd3;
  always @(*) if (fd_fire) begin
    assert (fd_new[204]);
    assert (fd_new[203:202] == fd_class);
    assert (fd_ld == (fd_class == 2'd0));
    assert (fd_st == (fd_class == 2'd1));
    assert (fd_nm == (fd_class == 2'd3));
    assert (fd_new[96:0] == proc_m3_pff_rv[96:0]);
    case (fd_class)
      2'd0: begin                                              // chargement
        assert (fd_new[201:197] == fd_rd);
        assert (fd_new[196:165] == fd_rf1 + fd_imm_i);
        assert (fd_new[164:161] == 4'd0 && fd_new[160:129] == 32'd0 && fd_new[128:97] == 32'd0);
      end
      2'd1: begin                                              // rangement
        assert (fd_new[201:197] == 5'd0);
        assert (fd_new[196:165] == fd_rf1 + fd_imm_s);
        if (fd_f3 == 3'd0) assert (fd_new[164:161] == 4'b0001);      // sb
        if (fd_f3 == 3'd1) assert (fd_new[164:161] == 4'b0011);      // sh
        if (fd_f3 == 3'd2) assert (fd_new[164:161] == 4'b1111);      // sw
        assert (fd_new[160:129] == fd_rf2 && fd_new[128:97] == 32'd0);
      end
      default: begin                                           // autre
        assert (fd_new[201:197] == ((fd_op == 7'h63 || fd_op == 7'h0f) ? 5'd0 : fd_rd));
        assert (fd_new[196:161] == 36'd0);
        assert (fd_new[160:129] == fd_rf1 && fd_new[128:97] == fd_rf2);
      end
    endcase
  end
`endif
