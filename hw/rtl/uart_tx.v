// Émetteur série 8N1 minimal pour la démo sur carte (J7) : une écriture d'octet lance une trame
// (bit de départ, 8 bits poids faible d'abord, bit d'arrêt) ; si une trame est en cours, l'octet est perdu.
// DIV = nombre de cycles d'horloge par bit.  Verilog écrit à la main, hors des théorèmes de Coq (écart T6) ;
// vérifié formellement par SymbiYosys (scripts/formal-system.sh, verif/formal/uart_props.v).
module uart_tx #(parameter integer DIV = 27) (
  input  wire       clk,
  input  wire       wr,
  input  wire [7:0] data,
  output reg        tx = 1'b1
);
  reg [9:0]  sh = 10'h3ff;
  reg [3:0]  n  = 4'd0;
  reg [15:0] c  = 16'd0;
  always @(posedge clk) begin
    if (n == 0) begin
      tx <= 1'b1;
      if (wr) begin sh <= {1'b1, data, 1'b0}; n <= 4'd10; c <= DIV - 1; end
    end else if (c == 0) begin
      tx <= sh[0]; sh <= {1'b1, sh[9:1]}; n <= n - 1; c <= DIV - 1;
    end else c <= c - 1;
  end
endmodule
