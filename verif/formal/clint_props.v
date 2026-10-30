  // ---- Vérification formelle (T6, scripts/formal-system.sh) : le CLINT fait ce que dit son en-tête ----
  // Spécification explicite : quatre registres de 32 bits aux adresses de la carte SiFive, `mtime` qui compte un
  // tick par cycle sauf écriture, `mtimecmp` à tout un au démarrage, le fil `mtip` = (mtime >= mtimecmp).
`ifdef FORMAL
  reg f_init = 1'b0;
  always @(posedge clk) f_init <= 1'b1;
  wire f_sel = (addr == 32'h02004000) || (addr == 32'h02004004) || (addr == 32'h0200BFF8) || (addr == 32'h0200BFFC);
  always @(*) begin
    // le fil d'interruption est la comparaison des deux compteurs
    assert (mtip == (mtime >= mtimecmp));
    // décodage : exactement les quatre registres, et seulement quand une requête est présentée
    assert (hit == (en && f_sel));
    // lecture : le registre désigné (moitié basse ou haute)
    if (hit) assert (rdata == ((addr == 32'h02004000) ? mtimecmp[31:0]  :
                               (addr == 32'h02004004) ? mtimecmp[63:32] :
                               (addr == 32'h0200BFF8) ? mtime[31:0]     : mtime[63:32]));
  end
  always @(posedge clk) if (f_init) begin
    if (!$past(resetn)) begin
      // reset : compteur à zéro, comparateur à tout un (aucune interruption)
      assert (mtime == 64'h0);
      assert (mtimecmp == 64'hFFFFFFFFFFFFFFFF);
    end else begin
      // mtime : un tick par cycle, sauf écriture d'une moitié (qui l'emporte sur l'incrément)
      if ($past(wr && sel_time_lo))      assert (mtime == {$past(mtime[63:32]), $past(wdata)});
      else if ($past(wr && sel_time_hi)) assert (mtime == {$past(wdata), $past(mtime[31:0])});
      else                               assert (mtime == $past(mtime) + 64'h1);
      // mtimecmp : chaque moitié ne change que par son écriture
      assert (mtimecmp[31:0]  == ($past(wr && sel_cmp_lo) ? $past(wdata) : $past(mtimecmp[31:0])));
      assert (mtimecmp[63:32] == ($past(wr && sel_cmp_hi) ? $past(wdata) : $past(mtimecmp[63:32])));
      // une lecture ne change rien
      if ($past(hit && !iswrite)) begin
        assert (mtimecmp == $past(mtimecmp));
        assert (mtime == $past(mtime) + 64'h1);
      end
    end
  end
`endif
