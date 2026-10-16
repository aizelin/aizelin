// Banc du test différentiel RV32I (voir gen.py). Même `system.v` que la démo ampoule.
// Attend le marqueur 0xC0FFE... à RESULT_BASE+120, puis imprime les deux zones de mémoire.
module tb;
  reg clk = 0;
  always #1 clk = !clk;
  wire spi_mosi, spi_clk, spi_csn, lightbulb;
  wire [7:0] led;
  system dut(.clk(clk), .spi_miso(spi_mosi), .led(led), .spi_clk(spi_clk),
             .spi_mosi(spi_mosi), .spi_csn(spi_csn), .lightbulb(lightbulb));
  integer i, cycles = 0, done = 0;
  always @(posedge clk) begin
    cycles <= cycles + 1;
    if (!done && dut.ram.byte3[6174] == 8'hc0 && dut.ram.byte2[6174] == 8'hff) begin
      done <= 1;
    end
  end
  // Trace des requêtes/réponses mémoire (option +trace), pour localiser une divergence.
  reg trace = 0;
  initial if ($test$plusargs("trace")) trace = 1;
  always @(posedge clk) if (trace) begin
    if (dut.en_obtain_rq_get)
      $display("T %0d RQ addr=%08x wr=%b be=%b data=%08x", cycles, dut.mem_rq_addr, dut.mem_rq_iswrite, dut.mem_write_byte_enable, dut.mem_rq_data);
    if (dut.ram_rs_en || dut.instant_rs_en)
      $display("T %0d RS ram=%b data=%08x", cycles, dut.ram_rs_en, dut.ram_rs_en ? dut.ram_read : dut.instant_rs);
  end
  initial begin
    wait (done || cycles > 400000);
    repeat (4) @(posedge clk);
    if (!done) $display("TIMEOUT");
    for (i = 3584; i < 4608; i = i + 1)
      $display("M %0d %02x%02x%02x%02x", i, dut.ram.byte3[i], dut.ram.byte2[i], dut.ram.byte1[i], dut.ram.byte0[i]);
    for (i = 5120; i < 5632; i = i + 1)
      $display("M %0d %02x%02x%02x%02x", i, dut.ram.byte3[i], dut.ram.byte2[i], dut.ram.byte1[i], dut.ram.byte0[i]);
    for (i = 6144; i < 6187; i = i + 1)
      $display("M %0d %02x%02x%02x%02x", i, dut.ram.byte3[i], dut.ram.byte2[i], dut.ram.byte1[i], dut.ram.byte0[i]);
    $display("CYCLES %0d", cycles);
    $finish;
  end
endmodule
