// J9 : banc de comparaison du cœur ASIC (scripts/asic-sim.sh). Même système que la démo (system.v + mkTop,
// RAM chargée avec l'image program0..3.hex) ; imprime chaque requête du processeur sur le bus (cycle, sens,
// adresse, masque, donnée écrite) et les caractères écrits sur le port de sortie 0x1001200c.
// Deux simulations, l'une avec le mkBramInst engendré par bsc, l'autre avec les macros SRAM sky130,
// doivent produire exactement la même suite de lignes. Plusargs : +cycles=<N>.
// Demi-période de 10 unités : le modèle OpenRAM des macros lit au front descendant et rend sa sortie
// après DELAY = 3 unités, puis indéfinie T_HOLD = 1 unité après le front montant suivant.
module tb;
  reg clk = 0;
  always #10 clk = !clk;
  wire spi_mosi, spi_clk, spi_csn, lightbulb;
  wire [7:0] led;
  system dut(.clk(clk), .spi_miso(spi_mosi), .led(led), .spi_clk(spi_clk),
             .spi_mosi(spi_mosi), .spi_csn(spi_csn), .lightbulb(lightbulb));
  integer cycles, n = 0, c = 0;
  initial begin
    if (!$value$plusargs("cycles=%d", cycles)) cycles = 2000000;
    repeat (cycles) @(posedge clk);
    $display("FIN cycles=%0d caracteres=%0d", cycles, n);
    $finish;
  end
  always @(posedge clk) begin
    c <= c + 1;
    if (dut.en_obtain_rq_get) begin
      if (dut.mem_rq_iswrite)
        $display("RQ %0d W %h %h %h", c, dut.mem_rq_addr, dut.mem_write_byte_enable, dut.mem_rq_data);
      else
        $display("RQ %0d R %h", c, dut.mem_rq_addr);
      if (dut.mem_rq_iswrite && dut.mem_rq_addr == 32'h1001200c) begin
        $display("CAR %0d %h", c, dut.mem_rq_data[23:16]);
        n <= n + 1;
      end
    end
  end
endmodule
