// Banc de la démo : même système que la démo ampoule (system.v + mkTop).  Le « port de sortie » des
// processus utilisateur est le registre LED (0x1001200c) : le banc imprime l'octet 23:16 de chaque
// écriture.  Plusargs : +cycles=<N>, +trace (imprime les entrées dans le noyau : écritures de mscratch
// ne sont pas visibles ; on trace donc seulement les écritures sur le port).
module tb;
  reg clk = 0;
  always #1 clk = !clk;
  wire spi_mosi, spi_clk, spi_csn, lightbulb;
  wire [7:0] led;
  system dut(.clk(clk), .spi_miso(spi_mosi), .led(led), .spi_clk(spi_clk),
             .spi_mosi(spi_mosi), .spi_csn(spi_csn), .lightbulb(lightbulb));
  integer cycles, n = 0, c = 0;
  initial begin
    if (!$value$plusargs("cycles=%d", cycles)) cycles = 2000000;
    repeat (cycles) @(posedge clk);
    $display("");
    $display("CYCLES %0d CHARS %0d", cycles, n);
    $finish;
  end
  always @(posedge clk) begin
    c <= c + 1;
    if (dut.en_obtain_rq_get && dut.mem_rq_iswrite && dut.mem_rq_addr == 32'h1001200c) begin
      $write("%c", dut.mem_rq_data[23:16]);
      n <= n + 1;
    end
  end
endmodule
