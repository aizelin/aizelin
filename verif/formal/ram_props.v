  // ---- Vérification formelle (T6, scripts/formal-system.sh) : la RAM équivaut à une mémoire d'octets ----
  // Sémantique attendue (celle de la mémoire de Kami, Kami/Ex/SC.v, memStoreBytes / memLoadBytes) : une requête
  // (addr, write_enable, write_byte_enable, write) écrit, pour j = 0..3, l'octet j de la donnée à l'adresse d'octet
  // addr + j si write_byte_enable[j] ; une lecture renvoie, au cycle suivant, les octets d'adresses addr, addr+1,
  // addr+2, addr+3 (poids faible d'abord) ; les adresses sont prises modulo la taille (4*SZW octets).
  // Méthode : une adresse d'octet B arbitraire mais fixe (anyconst) ; f_sb est ce que vaut l'octet B dans le
  // modèle ; l'invariant « f_sb = l'octet B tel que la RAM le range » et la relecture correcte de B suffisent,
  // B étant quelconque, à l'égalité de toutes les lectures avec le modèle.
`ifdef FORMAL
  (* anyconst *) reg [LGSZW+1:0] fB;
  wire [LGSZW-1:0] fB_w = fB[LGSZW+1:2];
  wire [1:0]       fB_l = fB[1:0];
  // l'octet B tel que la RAM le range : voie fB_l, mot fB_w
  wire [7:0] f_dut = (fB_l == 2'd0) ? byte0[fB_w] : (fB_l == 2'd1) ? byte1[fB_w]
                   : (fB_l == 2'd2) ? byte2[fB_w] : byte3[fB_w];
  reg  [7:0] f_sb;
  initial assume (f_sb == f_dut);
  // la requête courante touche-t-elle l'octet B ? (adresses addr + j modulo la taille)
  wire [LGSZW+1:0] f_a1 = addr + 1, f_a2 = addr + 2, f_a3 = addr + 3;
  wire [3:0] f_touch = {f_a3 == fB, f_a2 == fB, f_a1 == fB, addr == fB};
  reg  [3:0] f_exp_touch = 4'd0;
  reg  [7:0] f_exp_val = 8'd0;
  reg        f_exp_read = 1'b0;
  reg        f_rs = 1'b0;
  always @(posedge clk) begin
    f_rs        <= rq_en;
    f_exp_read  <= rq_en && !write_enable;
    f_exp_touch <= f_touch;
    f_exp_val   <= f_sb;
    if (rq_en && write_enable) begin
      if (f_touch[0] && write_byte_enable[0]) f_sb <= write[7:0];
      if (f_touch[1] && write_byte_enable[1]) f_sb <= write[15:8];
      if (f_touch[2] && write_byte_enable[2]) f_sb <= write[23:16];
      if (f_touch[3] && write_byte_enable[3]) f_sb <= write[31:24];
    end
  end
  always @(*) begin
    // invariant : le modèle et la RAM s'accordent sur l'octet B
    assert (f_sb == f_dut);
    // une réponse exactement un cycle après chaque requête (lecture ou écriture)
    assert (rs_en == f_rs);
    // la relecture : l'octet B, s'il fait partie des quatre octets lus, est rendu à sa place
    if (f_exp_read) begin
      if (f_exp_touch[0]) assert (read[7:0]   == f_exp_val);
      if (f_exp_touch[1]) assert (read[15:8]  == f_exp_val);
      if (f_exp_touch[2]) assert (read[23:16] == f_exp_val);
      if (f_exp_touch[3]) assert (read[31:24] == f_exp_val);
    end
  end
`endif
