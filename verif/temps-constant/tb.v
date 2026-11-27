module tb;
  reg clk = 0;
  always #1 clk = !clk;
  wire spi_mosi, spi_clk, spi_csn, lightbulb;
  wire [7:0] led;
  system dut(.clk(clk), .spi_miso(spi_mosi), .led(led), .spi_clk(spi_clk),
             .spi_mosi(spi_mosi), .spi_csn(spi_csn), .lightbulb(lightbulb));
  integer cycles = 0;
  always @(posedge clk) begin
    cycles <= cycles + 1;
    if (dut.en_obtain_rq_get && dut.mem_rq_iswrite && dut.mem_rq_addr[31:4] == 28'h0000700)
      $display("MK %0d %0d", dut.mem_rq_addr[3:0], cycles);
  end
  initial begin wait (cycles > 60000); $display("END"); $finish; end
endmodule
