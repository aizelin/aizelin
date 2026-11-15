// Banc du recoupement par simulation (scripts/t4-lecteur-sim.sh) : `system` lu par Icarus depuis le Verilog d'origine
// (sys_o) et `system_y`, le même module lu par Yosys (proc, tableaux conservés, modules suffixés _y). Même horloge,
// même spi_miso, mkTop remplacé par verif/t4/mkTop_stim.v dans les deux. À chaque cycle, sorties et état interne
// (hiérarchie conservée) sont comparés par « !== » (les x aussi) ; à la fin, toute la RAM.
`timescale 1ns/1ps
module tb;
  reg clk = 0;
  reg miso = 0;
  wire [7:0] led_o, led_y;
  wire sclk_o, sclk_y, mosi_o, mosi_y, csn_o, csn_y, lb_o, lb_y, tx_o, tx_y;
  system   sys_o(.clk(clk), .spi_miso(miso), .led(led_o), .spi_clk(sclk_o), .spi_mosi(mosi_o), .spi_csn(csn_o), .lightbulb(lb_o), .uart_tx(tx_o));
  system_y sys_y(.clk(clk), .spi_miso(miso), .led(led_y), .spi_clk(sclk_y), .spi_mosi(mosi_y), .spi_csn(csn_y), .lightbulb(lb_y), .uart_tx(tx_y));
  integer cycles = 300000, n, errs = 0, i, ncl = 0, nuart = 0, nspi = 0, nram_w = 0, nbyte_part = 0, nmtip = 0;
  reg [63:0] r = 64'hdeadbeefcafef00d;
  task cmp;
    input [255:0] what; input [127:0] a; input [127:0] b;
    begin
      if (a !== b) begin
        errs = errs + 1;
        if (errs <= 10) $display("ECART cycle %0d : %0s = %h (Icarus) contre %h (Yosys)", n, what, a, b);
      end
    end
  endtask
  always #1 clk = !clk;
  always @(posedge clk) begin r <= r ^ (r << 13) ^ (r >> 7) ^ (r << 17); miso <= r[20]; end
  initial begin
    for (n = 0; n < cycles; n = n + 1) begin
      @(negedge clk);
      cmp("led", led_o, led_y); cmp("spi_clk", sclk_o, sclk_y); cmp("spi_mosi", mosi_o, mosi_y);
      cmp("spi_csn", csn_o, csn_y); cmp("lightbulb", lb_o, lb_y); cmp("uart_tx", tx_o, tx_y);
      cmp("ram_rs_en", sys_o.ram_rs_en, sys_y.ram_rs_en); cmp("ram_read", sys_o.ram_read, sys_y.ram_read);
      cmp("instant_rs", sys_o.instant_rs, sys_y.instant_rs); cmp("instant_rs_en", sys_o.instant_rs_en, sys_y.instant_rs_en);
      cmp("send_rs_put", sys_o.mkTop.chk, sys_y.mkTop.chk); cmp("nreq", sys_o.mkTop.nreq, sys_y.mkTop.nreq);
      cmp("mtime", sys_o.clint.mtime, sys_y.clint.mtime); cmp("mtimecmp", sys_o.clint.mtimecmp, sys_y.clint.mtimecmp);
      cmp("mtip", sys_o.clint_mtip, sys_y.clint_mtip);
      cmp("uart.sh", sys_o.uart.sh, sys_y.uart.sh); cmp("uart.n", sys_o.uart.n, sys_y.uart.n); cmp("uart.c", sys_o.uart.c, sys_y.uart.c);
      cmp("spi_tx_buf", sys_o.spi_tx_buf, sys_y.spi_tx_buf); cmp("spi_rx_buf", sys_o.spi_rx_buf, sys_y.spi_rx_buf);
      cmp("spi_tx_remaining", sys_o.spi_tx_remaining, sys_y.spi_tx_remaining); cmp("cnt", sys_o.cnt, sys_y.cnt);
      cmp("resetn", sys_o.resetn, sys_y.resetn);
      if (sys_o.clint_hit && sys_o.mem_rq_iswrite) ncl = ncl + 1;
      if (sys_o.mem_rq_addr == 32'h1001200c && sys_o.en_obtain_rq_get && sys_o.mem_rq_iswrite) nuart = nuart + 1;
      if (sys_o.spi_tx_en) nspi = nspi + 1;
      if (sys_o.clint_mtip) nmtip = nmtip + 1;
      if (sys_o.ram.rq_en && sys_o.ram.write_enable) begin
        nram_w = nram_w + 1; if (sys_o.ram.write_byte_enable != 4'hf) nbyte_part = nbyte_part + 1;
      end
    end
    for (i = 0; i < 8192; i = i + 1) begin
      cmp("byte0", sys_o.ram.byte0[i], sys_y.ram.byte0[i]); cmp("byte1", sys_o.ram.byte1[i], sys_y.ram.byte1[i]);
      cmp("byte2", sys_o.ram.byte2[i], sys_y.ram.byte2[i]); cmp("byte3", sys_o.ram.byte3[i], sys_y.ram.byte3[i]);
    end
    $display("couverture : %0d ecritures CLINT, %0d octets UART, %0d transferts SPI, %0d cycles mtip, %0d ecritures RAM dont %0d partielles",
             ncl, nuart, nspi, nmtip, nram_w, nbyte_part);
    $display("tb_sys : %0d cycles, %0d ecarts", cycles, errs);
    if (errs == 0) $display("PASS"); else $display("FAIL");
    $finish;
  end
endmodule
