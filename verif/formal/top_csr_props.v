  // ---- Vérification formelle (T3, scripts/formal-system.sh, tâche top_csr_prove) : les instructions CSR au retrait **dans mkTop.v** ----
  // Référence écrite d'après la spécification privilégiée en Coq du projet (proofs/priv/CsrSpec.v : csr_get, csr_set,
  // ccls_of, cread, cwrite, csr_isw, csr_nontrap, csr_post ; PmpSpec.pmp_legal ; carte des CSR existantes de
  // patches/riscv-coq/0004, relevée sur Sail), non d'après l'expression imprimée par Kami. Règles wbNm et wbNmZ, dans les
  // deux modes, pc aligné, sans faute PMP de fetch ni interruption prise, destination cohérente, pour les six formes de
  // Zicsr (csrrw, csrrs, csrrc et leurs formes immédiates) :
  //  - une adresse inexistante, une écriture sur une CSR en lecture seule (bits 11:10 à 11), ou tout accès depuis le mode U
  //    (toutes les CSR existantes sont de niveau M), lève l'instruction illégale
  //    (cause 2, mtval 0, entrée en trap de top_trap_props.v) ;
  //  - sinon rd reçoit la valeur lue : les treize CSR mémorisées (mscratch, mtvec, mepc, mcause, mtval, mstatus = TW·MPRV·MPP·MPIE·MIE,
  //    mie = MSIE·MTIE·MEIE, mip = MSIP, pmpcfg0, pmpaddr0..3), misa = 0x40101100, les autres CSR existantes 0 ;
  //  - l'écriture a lieu pour csrrw/csrrwi, et pour les autres formes si rs1 ou l'immédiat n'est pas nul : la valeur
  //    écrite est rs1 (opérande capturé) ou l'immédiat, ou la lecture avec ces bits posés ou effacés ; elle n'a d'effet que
  //    sur les treize CSR mémorisées, avec leurs filtres (mtvec et mepc alignés sur 4, MPP seulement 0 ou 3, mip inchangée,
  //    pmpcfg0 légalisée : W sans R effacé) ;
  //  - le pc suivant est pc + 4 (la correction part si la prédiction différait) ; pas d'attente.
  // Dispositions : voir top_trap_props.v. États où la destination de la structure est le champ rd ; sinon tout état admis :
  // contrôle borné de profondeur 1 exhaustif.
`ifdef FORMAL
`ifdef CSR_F3
  // une forme à la fois (tâches top_csr_prove1 .. 7) : la preuve entière dépasse le solveur
  always @(*) assume (proc_m9_pff_rv[111:109] == `CSR_F3);
`endif
  wire        fs_fire = WILL_FIRE_RL_proc_m13_wbNm || WILL_FIRE_RL_proc_m13_wbNmZ;
  wire [31:0] fs_inst = proc_m9_pff_rv[128:97], fs_pc = proc_m9_pff_rv[96:65], fs_npc = proc_m9_pff_rv[64:33];
  wire [31:0] fs_a = proc_m9_pff_rv[192:161];
  wire [4:0]  fs_dst = proc_m9_pff_rv[233:229], fs_rs1 = fs_inst[19:15];
  wire [2:0]  fs_f3 = fs_inst[14:12];
  wire [11:0] fs_c = fs_inst[31:20];
  wire        fs_iscsr = (fs_inst[6:0] == 7'h73) && fs_f3 != 3'd0 && fs_f3 != 3'd4;
  wire [329:0] fs_pv = proc_m13_priv, fs_nv = proc_m13_priv$D_IN;
  wire fs_mie = fs_pv[169], fs_mpie = fs_pv[168], fs_mppm = fs_pv[167], fs_umode = fs_pv[166];
  wire fs_mtie = fs_pv[165], fs_msie = fs_pv[164], fs_meie = fs_pv[163], fs_msip = fs_pv[162];
  wire fs_tw = fs_pv[1], fs_mprv = fs_pv[0];   // isa-conf2 : mstatus.TW (bit 21) et MPRV (bit 17), écrivables (lot C pour MPRV)
  wire fs_irq = ((fs_mtie && proc_m13_mtip) || (fs_msie && fs_msip)) && (fs_umode || fs_mie);
  // PMP du fetch (PmpSpec.pmp_ok, accès Instr de 4 octets au pc aligné : un seul mot w) : la première entrée TOR
  // (bit 3 de son octet de pmpcfg0) dont la région [pmpaddr(i-1), pmpaddr(i)) (pmpaddr(-1) = 0) touche w décide ;
  // en mode U elle doit contenir w et porter X (bit 2) ; aucune entrée : refus en mode U. En mode M : toujours permis.
  function fs_pmp_fetch_ok;
    input [31:0] cfg0; input [31:0] a0; input [31:0] a1; input [31:0] a2; input [31:0] a3; input [31:0] pc; input umode;
    reg [31:0] w; reg [31:0] lo [0:3]; reg [31:0] hi [0:3]; reg [7:0] cf [0:3]; integer i; reg decided;
    begin
      w = {{2'b00, pc[31:2]}};
      lo[0] = 32'd0; lo[1] = a0; lo[2] = a1; lo[3] = a2;
      hi[0] = a0; hi[1] = a1; hi[2] = a2; hi[3] = a3;
      cf[0] = cfg0[7:0]; cf[1] = cfg0[15:8]; cf[2] = cfg0[23:16]; cf[3] = cfg0[31:24];
      fs_pmp_fetch_ok = !umode; decided = 1'b0;
      for (i = 0; i < 4; i = i + 1)
        if (!decided && cf[i][3] && lo[i] < hi[i] && lo[i] <= w && w < hi[i]) begin
          decided = 1'b1;
          fs_pmp_fetch_ok = !umode || cf[i][2];
        end
    end
  endfunction
  wire fs_pmpf = !fs_pmp_fetch_ok(fs_pv[161:130], fs_pv[129:98], fs_pv[97:66], fs_pv[65:34], fs_pv[33:2], fs_pc, fs_umode);
  // la carte des CSR existantes (patches/riscv-coq/0004)
  wire fs_exists = (fs_c == 12'h300) || (fs_c == 12'h301) || (fs_c == 12'h304) || (fs_c == 12'h305) || (fs_c == 12'h306) ||
                   (fs_c == 12'h30a) || (fs_c == 12'h310) || (fs_c == 12'h31a) ||
                   (fs_c[11:5] == 7'd25 && fs_c[4:0] != 5'd0 && fs_c[4:0] != 5'd1 && fs_c[4:0] != 5'd2) ||
                   (fs_c[11:3] == 9'd104 && fs_c[2:0] != 3'd5 && fs_c[2:0] != 3'd6 && fs_c[2:0] != 3'd7) ||
                   (fs_c[11:2] == 10'd232) || (fs_c[11:4] == 8'd59) ||
                   ((fs_c[11:5] == 7'd88 || fs_c[11:5] == 7'd92) && fs_c[4:0] != 5'd1) ||
                   (fs_c[11:3] == 9'd482 && fs_c[2:0] != 3'd0 && fs_c[2:0] != 3'd6 && fs_c[2:0] != 3'd7);
  wire fs_isw = (fs_f3 == 3'd1) || (fs_f3 == 3'd5) || (fs_rs1 != 5'd0);
  // en mode U, toute CSR existante est de niveau M (bit 8 de l'adresse) : accès interdit (CsrSpec.perm_trap, mode < minMode)
  wire fs_perm_trap = !fs_exists || (fs_c[11:10] == 2'b11 && fs_isw) || fs_umode;
  // lecture
  wire [31:0] fs_mstatus = {10'd0, fs_tw, 3'd0, fs_mprv, 4'd0, (fs_mppm ? 2'b11 : 2'b00), 3'd0, fs_mpie, 3'd0, fs_mie, 3'd0};   // CsrSpec.mstatus_word
  wire [31:0] fs_mieW = {20'd0, fs_meie, 3'd0, fs_mtie, 3'd0, fs_msie, 3'd0};
  wire [31:0] fs_mip = {28'd0, fs_msip, 3'd0};
  reg  [31:0] fs_y;
  always @(*) case (fs_c)
    12'h340: fs_y = fs_pv[329:298];   // mscratch
    12'h305: fs_y = fs_pv[297:266];   // mtvec
    12'h341: fs_y = fs_pv[265:234];   // mepc
    12'h342: fs_y = fs_pv[233:202];   // mcause
    12'h343: fs_y = fs_pv[201:170];   // mtval
    12'h300: fs_y = fs_mstatus;
    12'h304: fs_y = fs_mieW;
    12'h344: fs_y = fs_mip;
    12'h3a0: fs_y = fs_pv[161:130];   // pmpcfg0
    12'h3b0: fs_y = fs_pv[129:98];
    12'h3b1: fs_y = fs_pv[97:66];
    12'h3b2: fs_y = fs_pv[65:34];
    12'h3b3: fs_y = fs_pv[33:2];
    12'h301: fs_y = 32'h40101100;     // misa
    default: fs_y = 32'd0;
  endcase
  // valeur écrite
  wire [31:0] fs_src = fs_f3[2] ? {27'd0, fs_rs1} : fs_a;
  wire [31:0] fs_v = (fs_f3[1:0] == 2'd1) ? fs_src : (fs_f3[1:0] == 2'd2) ? (fs_y | fs_src) : (fs_y & ~fs_src);
  // pmpcfg0 légalisée (PmpSpec.pmp_legal) : W sans R efface R, W et X de l'entrée
  wire [31:0] fs_wo = fs_v & 32'h02020202 & ~(fs_v << 1);
  wire [31:0] fs_pmp_legal = fs_v & 32'h0F0F0F0F & ~(fs_wo | (fs_wo >> 1) | (fs_wo << 1));
  wire fs_mpp_ok = (fs_v[12:11] == 2'b00) || (fs_v[12:11] == 2'b11);
  // l'état privilégié attendu après l'écriture (csr_set)
  reg [329:0] fs_hn;
  always @(*) begin
    fs_hn = fs_pv;
    if (fs_isw) case (fs_c)
      12'h340: fs_hn[329:298] = fs_v;
      12'h305: fs_hn[297:266] = {fs_v[31:2], 2'b00};
      12'h341: fs_hn[265:234] = {fs_v[31:2], 2'b00};
      12'h342: fs_hn[233:202] = fs_v;
      12'h343: fs_hn[201:170] = fs_v;
      12'h300: begin fs_hn[167] = fs_mpp_ok ? fs_v[12] : fs_mppm; fs_hn[168] = fs_v[7]; fs_hn[169] = fs_v[3]; fs_hn[1] = fs_v[21]; fs_hn[0] = fs_v[17]; end   // + TW, MPRV
      12'h304: begin fs_hn[164] = fs_v[3]; fs_hn[165] = fs_v[7]; fs_hn[163] = fs_v[11]; end
      12'h3a0: fs_hn[161:130] = fs_pmp_legal;
      12'h3b0: fs_hn[129:98] = fs_v;
      12'h3b1: fs_hn[97:66] = fs_v;
      12'h3b2: fs_hn[65:34] = fs_v;
      12'h3b3: fs_hn[33:2] = fs_v;
      default: ;
    endcase
  end
  wire fs_cons = (fs_dst == fs_inst[11:7]);
  integer fs_i;
  always @(*) if (fs_fire && fs_iscsr && fs_pc[1:0] == 2'b00 && !fs_pmpf && !fs_irq && fs_cons) begin
    if (fs_perm_trap) begin
`ifndef CSR_SKIP_TRAP
      // instruction illégale (top_trap_props.v détaille l'entrée en trap) : cause 2, mtval 0
      assert (proc_m13_priv$EN && fs_nv[233:202] == 32'd2 && fs_nv[201:170] == 32'd0 && fs_nv[265:234] == fs_pc);
      if (proc_m4_rf$EN) assert (proc_m4_rf$D_IN == proc_m4_rf);
`endif
    end else begin
      // rd reçoit la lecture ; le bloc privilégié devient csr_set (ou reste) ; pc + 4
`ifndef CSR_SKIP_RD
      if (WILL_FIRE_RL_proc_m13_wbNm) begin
        assert (fs_dst != 5'd0 && proc_m4_rf$EN);
`ifndef CSR_SKIP_RD1
        assert (proc_m4_rf$D_IN[fs_dst*32 +: 32] == fs_y);
`endif
`ifndef CSR_SKIP_RD2
        for (fs_i = 0; fs_i < 32; fs_i = fs_i + 1)
          if (fs_i != fs_dst) assert (proc_m4_rf$D_IN[fs_i*32 +: 32] == proc_m4_rf[fs_i*32 +: 32]);
`endif
      end else assert (fs_dst == 5'd0 && !proc_m4_rf$EN);
`endif
`ifndef CSR_SKIP_PRIV
      if (proc_m13_priv$EN) assert (fs_nv == fs_hn); else assert (fs_hn == fs_pv);
`endif
`ifndef CSR_SKIP_PC
      assert (proc_m7_pff_rv$EN_port0__write == (fs_npc != fs_pc + 32'd4));
      if (proc_m7_pff_rv$EN_port0__write) assert (proc_m7_pff_rv$port0__write_1 == {1'b1, fs_pc, fs_pc + 32'd4});
      assert (!(proc_m13_stall$EN && proc_m13_stall$D_IN));
`endif
    end
  end
`endif
