`timescale 1ns/1ps
module ramtb;
  reg clk = 0;
  always #1 clk = !clk;
  reg [14:0] addr = 0;
  reg we = 0, rq = 0;
  reg [3:0] be = 0;
  reg [31:0] wd = 0;
  wire rs_a, rs_b;
  wire [31:0] rd_a, rd_b;
  ram #(.LGSZW(13)) a(.clk(clk), .addr(addr), .write_enable(we), .write_byte_enable(be), .write(wd), .rq_en(rq), .rs_en(rs_a), .read(rd_a));
  ram_gate b(.clk(clk), .addr(addr), .write_enable(we), .write_byte_enable(be), .write(wd), .rq_en(rq), .rs_en(rs_b), .read(rd_b));
  integer i, errs = 0, reads = 0;
  reg [31:0] seed = 1;
  initial begin
    for (i = 0; i < 20000; i = i + 1) begin
      @(negedge clk);
      rq = $random(seed) % 3 != 0;
      we = $random(seed) % 3 == 0;
      be = $random(seed);
      wd = $random(seed);
      // mostly low addresses (initialised region), sometimes high
      addr = ($random(seed) % 4 == 0) ? $random(seed) : ($random(seed) & 15'h0fff);
      @(posedge clk); #0.5;
      if (rs_a !== rs_b) begin errs = errs + 1; if (errs < 10) $display("rs_en mismatch i=%0d", i); end
      else if (rs_a && ^rd_a !== 1'bx) begin
        reads = reads + 1;
        if (rd_a !== rd_b) begin errs = errs + 1; if (errs < 10) $display("read mismatch i=%0d a=%h b=%h addr=%h", i, rd_a, rd_b, addr); end
      end
    end
    $display("fin: errs=%0d reads=%0d", errs, reads);
    $finish;
  end
endmodule
