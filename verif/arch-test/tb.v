// Banc des tests d'architecture : même système que la démo ampoule (system.v + mkTop).
// Plusargs : +lo=<adresse mot> +hi=<adresse mot> +cycles=<N>. Après N cycles, imprime les mots
// [lo, hi) de la RAM, un par ligne, en hexadécimal sur 8 chiffres.
module tb;
  reg clk = 0;
  always #1 clk = !clk;
  wire spi_mosi, spi_clk, spi_csn, lightbulb;
  wire [7:0] led;
  system dut(.clk(clk), .spi_miso(spi_mosi), .led(led), .spi_clk(spi_clk),
             .spi_mosi(spi_mosi), .spi_csn(spi_csn), .lightbulb(lightbulb));
  integer lo, hi, cycles, i;
  initial begin
    if (!$value$plusargs("lo=%d", lo)) lo = 0;
    if (!$value$plusargs("hi=%d", hi)) hi = 0;
    if (!$value$plusargs("cycles=%d", cycles)) cycles = 200000;
    repeat (cycles) @(posedge clk);
    for (i = lo; i < hi; i = i + 1)
      $display("S %02x%02x%02x%02x", dut.ram.byte3[i], dut.ram.byte2[i], dut.ram.byte1[i], dut.ram.byte0[i]);
    $display("END");
    $finish;
  end
endmodule
