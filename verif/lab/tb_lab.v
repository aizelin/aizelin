// Aizelin Lab : banc de trace.  Même système que verif/demo/tb.v (processeur pipeliné p4mm extrait de Kami,
// mémoire et périphériques de system.v) ; écrit dans un fichier texte un événement par ligne :
//
//   R <cycle> <genre> <pc> <instruction> <rd> <valeur>   retrait d'une instruction (troisième étage)
//       genre : N = wbNm (écriture d'un registre), Z = wbNmZ (rd = x0), L = repLd (chargement, réponse
//       mémoire), l = repLdZ (chargement vers x0), S = repSt (rangement acquitté), F = reqLdF / G = reqStF
//       (accès refusé par la PMP : trap) ; rd et valeur valent "-" quand rien n'est écrit dans le banc.
//   M <cycle> <W|R> <adresse> <donnée> <octets>          requête sur le bus mémoire (RAM, périphériques)
//   C <cycle> <code>                                     caractère écrit sur le port de sortie 0x1001200c
//   D <cycle> <pc>                                       instruction de mauvais chemin écartée (wrongEpoch)
//   E <cycles>                                           fin de la simulation
//   P <cycle> <pc lu> <fEpoch> <eEpoch> <f2d> <d2e> <e2w> <attente> <règles>
//       contenu des étages du pipeline à ce cycle (avant le front), seulement dans la fenêtre
//       [+pipefrom, +pipefrom + +pipelen) ; chaque étage vaut "-" s'il est vide, sinon pc:instruction:époque
//       (l'attente mémoire, pc:instruction) ; <règles> : masque hexadécimal des règles de p4mm qui tirent à ce
//       cycle (signaux WILL_FIRE_RL_proc_* du Verilog engendré), bit i = règle i de cette liste :
//         0 instFetchRq, 1 instFetchRs, 2 instFetchRsIgnore, 3 modifyPc, 4 pgmInitRq, 5 pgmInitRqEnd,
//         6 pgmInitRs, 7 pgmInitRsEnd (m10, lecture) ; 8 decodeLd, 9 decodeNm, 10 decodeSt (m11) ;
//         11 execBypass, 12 execNm (m12) ; 13 reqLd, 14 reqSt, 15 reqLdF, 16 reqStF, 17 repLd, 18 repLdZ,
//         19 repSt, 20 wbNm, 21 wbNmZ, 22 wrongEpoch (m13) ; 23 irqSample (bsc en a fait l'écriture du
//         registre proc_m13_mtip par la méthode setMtip : proc_m13_mtip$EN).
//
// Les champs des éléments de file viennent du Verilog engendré par bsc (champs rangés poids forts d'abord) :
// e2w (proc_m9_pff_rv, bit 236 = valide) : opType[235:234] dst[233:229] addr[228:197] byteEn[196:193]
// val1[192:161] val2[160:129] rawInst[128:97] curPc[96:65] nextPc[64:33] epoch[32] val[31:0] ;
// stalled (proc_m13_stalled, 204 bits) : même disposition que l'élément d2e (sans val), rawInst[96:65],
// curPc[64:33], dst[201:197].  Le banc de registres (proc_m4_rf, 1024 bits) range x_i aux bits [32i+31:32i].
// scripts/lab-trace.py contrôle ces positions sur la trace (champ rd de l'instruction, valeurs de lui/addi).
//
// f2d (proc_m3_pff_rv, bit 97 = valide) : rawInst[96:65] curPc[64:33] nextPc[32:1] epoch[0] ; d2e
// (proc_m6_pff_rv, bit 204 = valide) : rawInst[96:65] curPc[64:33] epoch[0].
//
// Plusargs : +cycles=<N> (défaut 200000), +trace=<fichier> (défaut lab-trace.txt), +pipefrom=<cycle> et
// +pipelen=<N> (fenêtre des lignes P, vide par défaut), +pipefile=<fichier> (lignes P de tous les cycles, dans ce
// fichier à part : scripts/lab-trace.sh avec PIPEALL=1), +rvfi=<fichier> (moniteur RVFI en simulation, scripts/rvfi-sim.sh :
// une ligne V par retrait, champs de l'élément retiré, et une ligne W par redirection du fetch, voir vlines),
// +mtimecmp=<hex> (comparateur du CLINT réglé par le banc, voir plus bas : ligne « #@ banc » d'un programme nu).
module tb;
  reg clk = 0;
  always #1 clk = !clk;
  wire spi_mosi, spi_clk, spi_csn, lightbulb;
  wire [7:0] led;
  system dut(.clk(clk), .spi_miso(spi_mosi), .led(led), .spi_clk(spi_clk),
             .spi_mosi(spi_mosi), .spi_csn(spi_csn), .lightbulb(lightbulb));

  integer cycles, c = 0, fd, fdp = 0, fdv = 0, pipefrom, pipelen;
  string fname, pname, vname;
  wire [97:0] f2d = dut.mkTop.proc_m3_pff_rv;
  wire [204:0] d2e = dut.mkTop.proc_m6_pff_rv;

  wire [236:0] e2w = dut.mkTop.proc_m9_pff_rv;
  wire [203:0] st = dut.mkTop.proc_m13_stalled;
  wire [1023:0] rfn = dut.mkTop.proc_m4_rf$D_IN;
  wire [31:0] e2w_pc = e2w[96:65], e2w_inst = e2w[128:97];
  wire [4:0] e2w_rd = e2w[233:229];
  wire [31:0] st_pc = st[64:33], st_inst = st[96:65];
  wire [4:0] st_rd = st[201:197];
  wire [31:0] e2w_val = rfn[{e2w_rd, 5'b0} +: 32];
  wire [31:0] st_val = rfn[{st_rd, 5'b0} +: 32];
  wire [23:0] rules = {dut.mkTop.proc_m13_mtip$EN,
    dut.mkTop.WILL_FIRE_RL_proc_m13_wrongEpoch, dut.mkTop.WILL_FIRE_RL_proc_m13_wbNmZ, dut.mkTop.WILL_FIRE_RL_proc_m13_wbNm,
    dut.mkTop.WILL_FIRE_RL_proc_m13_repSt, dut.mkTop.WILL_FIRE_RL_proc_m13_repLdZ, dut.mkTop.WILL_FIRE_RL_proc_m13_repLd,
    dut.mkTop.WILL_FIRE_RL_proc_m13_reqStF, dut.mkTop.WILL_FIRE_RL_proc_m13_reqLdF, dut.mkTop.WILL_FIRE_RL_proc_m13_reqSt,
    dut.mkTop.WILL_FIRE_RL_proc_m13_reqLd, dut.mkTop.WILL_FIRE_RL_proc_m12_execNm, dut.mkTop.WILL_FIRE_RL_proc_m12_execBypass,
    dut.mkTop.WILL_FIRE_RL_proc_m11_decodeSt, dut.mkTop.WILL_FIRE_RL_proc_m11_decodeNm, dut.mkTop.WILL_FIRE_RL_proc_m11_decodeLd,
    dut.mkTop.WILL_FIRE_RL_proc_m10_pgmInitRsEnd, dut.mkTop.WILL_FIRE_RL_proc_m10_pgmInitRs,
    dut.mkTop.WILL_FIRE_RL_proc_m10_pgmInitRqEnd, dut.mkTop.WILL_FIRE_RL_proc_m10_pgmInitRq,
    dut.mkTop.WILL_FIRE_RL_proc_m10_modifyPc, dut.mkTop.WILL_FIRE_RL_proc_m10_instFetchRsIgnore,
    dut.mkTop.WILL_FIRE_RL_proc_m10_instFetchRs, dut.mkTop.WILL_FIRE_RL_proc_m10_instFetchRq};

  initial begin
    if (!$value$plusargs("cycles=%d", cycles)) cycles = 200000;
    if (!$value$plusargs("trace=%s", fname)) fname = "lab-trace.txt";
    if (!$value$plusargs("pipefrom=%d", pipefrom)) pipefrom = 0;
    if (!$value$plusargs("pipelen=%d", pipelen)) pipelen = 0;
    fd = $fopen(fname, "w");
    if ($value$plusargs("pipefile=%s", pname)) fdp = $fopen(pname, "w");
    if ($value$plusargs("rvfi=%s", vname)) fdv = $fopen(vname, "w");
    $fwrite(fd, "# aizelin-lab trace 1\n");
    repeat (cycles) @(posedge clk);
    $fwrite(fd, "E %0d\n", cycles);
    $fclose(fd);
    if (fdp != 0) $fclose(fdp);
    if (fdv != 0) $fclose(fdv);
    $finish;
  end

  // +mtimecmp=<hex> : valeur écrite par le banc dans le comparateur du CLINT (dut.clint.mtimecmp, hw/rtl/clint.v) juste
  // après le reset, au lieu de tout à un.  Avec 0, le fil du timer est levé dès le démarrage, comme dans la configuration
  // de Sail (pas de CLINT, MTIP posé) : un programme prend des interruptions du timer sans accéder au CLINT, dont le
  // comparateur est hors de la plateforme de la spécification exécutable (le fil y est un oracle).  Le CLINT sort du reset
  // au premier front (resetn de system.v) : l'écriture se fait au front descendant qui suit.
  reg [63:0] mtimecmp0;
  initial if ($value$plusargs("mtimecmp=%h", mtimecmp0)) begin
    @(posedge clk); @(negedge clk);
    dut.clint.mtimecmp = mtimecmp0;
  end

  // ligne P du cycle c (étages avant le front), dans le fichier f
  task pline(input integer f);
    begin
      $fwrite(f, "P %0d %h %0d %0d", c, dut.mkTop.proc_m10_pc, dut.mkTop.proc_m10_fEpoch, dut.mkTop.proc_m8_eEpoch);
      if (f2d[97]) $fwrite(f, " %h:%h:%0d", f2d[64:33], f2d[96:65], f2d[0]); else $fwrite(f, " -");
      if (d2e[204]) $fwrite(f, " %h:%h:%0d", d2e[64:33], d2e[96:65], d2e[0]); else $fwrite(f, " -");
      if (e2w[236]) $fwrite(f, " %h:%h:%0d", e2w_pc, e2w_inst, e2w[32]); else $fwrite(f, " -");
      if (dut.mkTop.proc_m13_stall) $fwrite(f, " %h:%h", st_pc, st_inst); else $fwrite(f, " -");
      $fwrite(f, " %h\n", rules);
    end
  endtask

  // Moniteur RVFI (+rvfi) : V <cycle> <genre> <pc> <instruction> <rd|-> <valeur|-> <val1> <val2> <adresse> <octets>
  // <pc prédit> pour chaque retrait (mêmes règles que les lignes R), et W <cycle> <prevPc> <nextPc> pour chaque
  // écriture de la file w2d.  Champs de l'élément retiré :
  //   e2w (wbNm, wbNmZ, reqLdF, reqStF) : addr[228:197] byteEn[196:193] val1[192:161] val2[160:129] nextPc[64:33] ;
  //   en attente (proc_m13_stalled : repLd, repLdZ, repSt), disposition de d2e sans le bit de validité :
  //   addr[196:165] byteEn[164:161] val1[160:129] val2[128:97] nextPc[32:1] ;
  //   w2d (proc_m7_pff_rv, port d'écriture port0) : valide[64] prevPc[63:32] nextPc[31:0], écrite par commitPc quand le pc suivant n'est pas
  //   la prédiction (ProcThreeStage.v).  scripts/rvfi-check.py contrôle ces champs comme le ferait riscv-formal.
  // port d'écriture de la file (port0) : modifyPc peut la vider dans le même cycle (port2), son D_IN ne la montre pas
  wire [64:0] w2dn = dut.mkTop.proc_m7_pff_rv$port0__write_1;
  task vline(input [7:0] k, input [31:0] pc, input [31:0] inst, input integer rd, input [31:0] val,
             input [31:0] v1, input [31:0] v2, input [31:0] ad, input [3:0] be, input [31:0] np);
    begin
      if (rd < 0) $fwrite(fdv, "V %0d %s %h %h - - %h %h %h %h %h\n", c, k, pc, inst, v1, v2, ad, be, np);
      else $fwrite(fdv, "V %0d %s %h %h %0d %h %h %h %h %h %h\n", c, k, pc, inst, rd, val, v1, v2, ad, be, np);
    end
  endtask
  task vlines;
    begin
      if (dut.mkTop.WILL_FIRE_RL_proc_m13_wbNm) vline("N", e2w_pc, e2w_inst, e2w_rd, e2w_val, e2w[192:161], e2w[160:129], e2w[228:197], e2w[196:193], e2w[64:33]);
      if (dut.mkTop.WILL_FIRE_RL_proc_m13_wbNmZ) vline("Z", e2w_pc, e2w_inst, -1, 0, e2w[192:161], e2w[160:129], e2w[228:197], e2w[196:193], e2w[64:33]);
      if (dut.mkTop.WILL_FIRE_RL_proc_m13_reqLdF) vline("F", e2w_pc, e2w_inst, -1, 0, e2w[192:161], e2w[160:129], e2w[228:197], e2w[196:193], e2w[64:33]);
      if (dut.mkTop.WILL_FIRE_RL_proc_m13_reqStF) vline("G", e2w_pc, e2w_inst, -1, 0, e2w[192:161], e2w[160:129], e2w[228:197], e2w[196:193], e2w[64:33]);
      if (dut.mkTop.WILL_FIRE_RL_proc_m13_repLd) vline("L", st_pc, st_inst, st_rd, st_val, st[160:129], st[128:97], st[196:165], st[164:161], st[32:1]);
      if (dut.mkTop.WILL_FIRE_RL_proc_m13_repLdZ) vline("l", st_pc, st_inst, -1, 0, st[160:129], st[128:97], st[196:165], st[164:161], st[32:1]);
      if (dut.mkTop.WILL_FIRE_RL_proc_m13_repSt) vline("S", st_pc, st_inst, -1, 0, st[160:129], st[128:97], st[196:165], st[164:161], st[32:1]);
      if (dut.mkTop.proc_m7_pff_rv$EN_port0__write && w2dn[64]) $fwrite(fdv, "W %0d %h %h\n", c, w2dn[63:32], w2dn[31:0]);
    end
  endtask

  always @(posedge clk) begin
    c = c + 1;
    if (c >= pipefrom && c < pipefrom + pipelen) pline(fd);
    if (fdp != 0) pline(fdp);
    if (fdv != 0) vlines;
    if (dut.mkTop.WILL_FIRE_RL_proc_m13_wbNm)
      $fwrite(fd, "R %0d N %h %h %0d %h\n", c, e2w_pc, e2w_inst, e2w_rd, e2w_val);
    if (dut.mkTop.WILL_FIRE_RL_proc_m13_wbNmZ)
      $fwrite(fd, "R %0d Z %h %h - -\n", c, e2w_pc, e2w_inst);
    if (dut.mkTop.WILL_FIRE_RL_proc_m13_repLd)
      $fwrite(fd, "R %0d L %h %h %0d %h\n", c, st_pc, st_inst, st_rd, st_val);
    if (dut.mkTop.WILL_FIRE_RL_proc_m13_repLdZ)
      $fwrite(fd, "R %0d l %h %h - -\n", c, st_pc, st_inst);
    if (dut.mkTop.WILL_FIRE_RL_proc_m13_repSt)
      $fwrite(fd, "R %0d S %h %h - -\n", c, st_pc, st_inst);
    if (dut.mkTop.WILL_FIRE_RL_proc_m13_reqLdF)
      $fwrite(fd, "R %0d F %h %h - -\n", c, e2w_pc, e2w_inst);
    if (dut.mkTop.WILL_FIRE_RL_proc_m13_reqStF)
      $fwrite(fd, "R %0d G %h %h - -\n", c, e2w_pc, e2w_inst);
    if (dut.mkTop.WILL_FIRE_RL_proc_m13_wrongEpoch)
      $fwrite(fd, "D %0d %h\n", c, e2w_pc);
    if (dut.en_obtain_rq_get) begin
      $fwrite(fd, "M %0d %s %h %h %h\n", c, dut.mem_rq_iswrite ? "W" : "R", dut.mem_rq_addr, dut.mem_rq_data,
              dut.obtain_rq_get[35:32]);
      if (dut.mem_rq_iswrite && dut.mem_rq_addr == 32'h1001200c)
        $fwrite(fd, "C %0d %0d\n", c, dut.mem_rq_data[23:16]);
    end
  end
endmodule
