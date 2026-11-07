// Banc de la netlist PLACÉE-ROUTÉE du sommet de la carte (module top : horloge de 12 MHz, division par 8, système).
// Décode la broche uart_tx (8N1) : un bit dure DIV cycles de l'horloge de 12 MHz (13 cycles du système x 8).
// Plusargs : +cycles=<N> cycles de l'horloge de 12 MHz.
module tb;
  parameter integer DIV = 104;
  reg clk = 0;
  always #1 clk = !clk;
  wire spi_mosi, spi_clk, spi_csn, lightbulb, uart_tx;
  wire [7:0] led;
  top dut(.clk(clk), .spi_miso(spi_mosi), .led(led), .spi_clk(spi_clk),
          .spi_mosi(spi_mosi), .spi_csn(spi_csn), .lightbulb(lightbulb), .uart_tx(uart_tx));
  integer cycles, n = 0, cyc = 0, first = -1;
  always @(posedge clk) cyc <= cyc + 1;
  initial begin
    if (!$value$plusargs("cycles=%d", cycles)) cycles = 20000000;
    repeat (cycles) @(posedge clk);
    $display("");
    $display("CYCLES %0d UARTCHARS %0d PREMIER_CARACTERE_AU_CYCLE %0d", cycles, n, first);
    $finish;
  end
  always @(led or uart_tx or spi_csn or spi_clk or lightbulb)
    if (cyc < 300000) $display("T %0d led=%h uart=%b csn=%b sclk=%b lb=%b", cyc, led, uart_tx, spi_csn, spi_clk, lightbulb);
  reg [7:0] b;
  integer i;
  initial begin
    forever begin
      @(negedge uart_tx);
      repeat (DIV + DIV / 2) @(posedge clk);
      for (i = 0; i < 8; i = i + 1) begin
        b[i] = uart_tx;
        repeat (DIV) @(posedge clk);
      end
      $write("%c", b);
      if (first < 0) first = cyc;
      n = n + 1;
    end
  end
endmodule
