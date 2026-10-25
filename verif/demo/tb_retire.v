// Banc de la démo instrumenté pour T14 (progression du processeur) : même système que verif/demo/tb.v,
// plus la mesure, cycle par cycle, des retraits d'instruction du pipeline (règles de fin d'instruction du
// troisième étage : wbNm, wbNmZ, repLd, repLdZ, repSt — les instructions de mauvais chemin sortent par
// wrongEpoch et ne comptent pas).  Imprime à la fin :
//   CYCLES n CHARS k RETIRES r FIRST_RETIRE c0 MAXGAP g AT c DROPS d MAXCHARGAP gc
// FIRST_RETIRE : cycle du premier retrait (après le chargement du programme, pgmInit) ;
// MAXGAP : plus grand nombre de cycles consécutifs sans retrait après le premier, atteint au cycle AT ;
// DROPS : instructions de mauvais chemin écartées ; MAXCHARGAP : plus grand écart entre deux caractères.
// Plusargs : +cycles=<N>.
module tb;
  reg clk = 0;
  always #1 clk = !clk;
  wire spi_mosi, spi_clk, spi_csn, lightbulb;
  wire [7:0] led;
  system dut(.clk(clk), .spi_miso(spi_mosi), .led(led), .spi_clk(spi_clk),
             .spi_mosi(spi_mosi), .spi_csn(spi_csn), .lightbulb(lightbulb));
  integer cycles, n = 0, c = 0;
  integer retires = 0, gap = 0, maxgap = 0, maxgap_at = 0, first_retire = -1, drops = 0;
  integer lastchar_c = 0, maxchargap = 0;
  wire retire = dut.mkTop.WILL_FIRE_RL_proc_m13_wbNm | dut.mkTop.WILL_FIRE_RL_proc_m13_wbNmZ
              | dut.mkTop.WILL_FIRE_RL_proc_m13_repLd | dut.mkTop.WILL_FIRE_RL_proc_m13_repLdZ
              | dut.mkTop.WILL_FIRE_RL_proc_m13_repSt;
  initial begin
    if (!$value$plusargs("cycles=%d", cycles)) cycles = 2000000;
    repeat (cycles) @(posedge clk);
    $display("");
    $display("CYCLES %0d CHARS %0d RETIRES %0d FIRST_RETIRE %0d MAXGAP %0d AT %0d DROPS %0d MAXCHARGAP %0d",
             cycles, n, retires, first_retire, maxgap, maxgap_at, drops, maxchargap);
    $finish;
  end
  always @(posedge clk) begin
    c = c + 1;
    if (retire) begin
      retires = retires + 1;
      if (first_retire < 0) first_retire = c;
      gap = 0;
    end else if (first_retire >= 0) begin
      gap = gap + 1;
      if (gap > maxgap) begin maxgap = gap; maxgap_at = c; end
    end
    if (dut.mkTop.WILL_FIRE_RL_proc_m13_wrongEpoch) drops = drops + 1;
    if (dut.en_obtain_rq_get && dut.mem_rq_iswrite && dut.mem_rq_addr == 32'h1001200c) begin
      $write("%c", dut.mem_rq_data[23:16]);
      n = n + 1;
      if (c - lastchar_c > maxchargap) maxchargap = c - lastchar_c;
      lastchar_c = c;
    end
  end
endmodule
