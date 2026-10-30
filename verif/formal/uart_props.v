  // ---- Vérification formelle (T6, scripts/formal-system.sh) : l'émetteur série produit la trame 8N1 attendue ----
  // Modèle indépendant : à l'acceptation d'un octet (émetteur au repos), la trame f_frame = {1, data, 0} est figée et
  // un compteur f_t de cycles démarre ; la ligne reste à 1 pendant DIV cycles (latence), puis porte le bit k de la trame
  // (bit de départ, données poids faible d'abord, bit d'arrêt) pendant les cycles DIV*(k+1) .. DIV*(k+2)-1 après
  // l'acceptation, puis le repos à 1 ; un octet écrit pendant l'émission est perdu. Les invariants qui relient le
  // compteur du modèle aux registres de l'émetteur (n, c, sh) rendent la preuve par induction immédiate.
`ifdef FORMAL
  reg [9:0]  f_frame = 10'h3ff;
  reg [15:0] f_t = 16'd0;
  reg        f_active = 1'b0;
  wire       f_busy = f_active && (f_t < 10 * DIV);
  always @(posedge clk) begin
    if (n == 0 && wr) begin
      f_frame  <= {1'b1, data, 1'b0};
      f_t      <= 16'd0;
      f_active <= 1'b1;
    end else if (f_active) begin
      f_t <= f_t + 16'd1;
      if (f_t >= 11 * DIV) f_active <= 1'b0;
    end
  end
  wire [15:0] f_q = f_t / DIV;          // nombre de bits déjà placés sur la ligne (le bit f_q - 1 est en cours)
  wire [15:0] f_r = f_t % DIV;          // cycles écoulés dans le bit courant
  wire        f_exp = (!f_active || f_q == 16'd0 || f_q > 16'd10) ? 1'b1 : f_frame[f_q[3:0] - 4'd1];
  always @(*) begin
    // la trame figée a un bit de départ à 0 et un bit d'arrêt à 1 ; le compteur ne dépasse pas la fin de trame
    if (f_active) begin
      assert (f_frame[9] == 1'b1 && f_frame[0] == 1'b0);
      assert (f_t <= 11 * DIV);
    end
    // la ligne : repos à 1, puis la trame bit à bit, DIV cycles chacun
    assert (tx == f_exp);
    // l'émetteur est occupé exactement pendant les dix bits
    assert ((n != 0) == f_busy);
    if (f_busy) begin
      // registres de l'émetteur en fonction du compteur du modèle
      assert (n == 4'd10 - f_q[3:0]);
      assert (c == DIV - 1 - f_r);
      assert (sh == ((f_frame >> f_q) | ~(10'h3ff >> f_q)));
    end else begin
      assert (sh == 10'h3ff);
    end
  end
`endif
