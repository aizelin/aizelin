// Banc de la démo avec émetteur série : décode la broche uart_tx (8N1, DIV cycles par bit) et imprime les octets.
// Plusargs : +cycles=<N>.  DIV doit valoir le paramètre UART_DIV utilisé pour produire system.v.
module tb;
  parameter integer DIV = 27;
  reg clk = 0;
  always #1 clk = !clk;
  wire spi_mosi, spi_clk, spi_csn, lightbulb, uart_tx;
  wire [7:0] led;
  system dut(.clk(clk), .spi_miso(spi_mosi), .led(led), .spi_clk(spi_clk),
             .spi_mosi(spi_mosi), .spi_csn(spi_csn), .lightbulb(lightbulb), .uart_tx(uart_tx));
  integer cycles, n = 0;
  initial begin
    if (!$value$plusargs("cycles=%d", cycles)) cycles = 2000000;
    repeat (cycles) @(posedge clk);
    $display("");
    $display("CYCLES %0d UARTCHARS %0d", cycles, n);
    $finish;
  end
  // récepteur : attend le front descendant du bit de départ, échantillonne au milieu de chaque bit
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
      n = n + 1;
    end
  end
endmodule
