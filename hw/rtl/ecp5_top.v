// Sommet pour la carte ECP5-5G Evaluation Board (J7) : l'horloge de 12 MHz que la puce FTDI fournit à la broche A10
// (cavalier JP2 fermé ; la carte n'a pas d'oscillateur de 25 MHz) est divisée par 8 (1,5 MHz) car le système ne tient
// que ≈ 5,8 MHz après placement-routage ; le système lui-même est `system` (bedrock2, processor/integration).
module top(
  input  wire       clk,        // 12 MHz de la puce FTDI (broche A10, JP2 fermé)
  input  wire       spi_miso,
  output wire [7:0] led,
  output wire       spi_clk, spi_mosi, spi_csn, lightbulb,
  output wire       uart_tx
);
  reg [2:0] div = 3'd0;
  always @(posedge clk) div <= div + 3'd1;
  system sys(.clk(div[2]), .spi_miso(spi_miso), .led(led), .spi_clk(spi_clk), .spi_mosi(spi_mosi),
             .spi_csn(spi_csn), .lightbulb(lightbulb), .uart_tx(uart_tx));
endmodule
