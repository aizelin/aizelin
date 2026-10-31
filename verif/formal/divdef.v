// Contrôle, à largeur réduite, de la définition de la division signée employée par verif/formal/m_props.v :
// « quotient des valeurs absolues affecté du produit des signes, reste des valeurs absolues affecté du signe du
// dividende » égale la division tronquée vers zéro et le reste du signe du dividende des opérateurs signés `/` et `%`
// de Verilog (ceux de l'ISA RISC-V), pour tout diviseur non nul. À 32 bits le solveur ne compare pas deux diviseurs
// de structures différentes ; la définition ne dépend pas de la largeur : elle est contrôlée exhaustivement à 8 et 12
// bits (tâches m_divdef8, m_divdef12 de verif/formal/m.sby). Le cas −2^(W−1) / −1 est exclu : dépassement, traité à
// part par l'ISA et par Kami.
module divdef #(parameter integer W = 8) (input wire [W-1:0] a, input wire [W-1:0] b);
`ifdef FORMAL
  wire [W-1:0] abs_a = a[W-1] ? -a : a, abs_b = b[W-1] ? -b : b;
  wire [W-1:0] q_abs = abs_a / abs_b, r_abs = abs_a % abs_b;
  wire [W-1:0] q_def = (a[W-1] ^ b[W-1]) ? -q_abs : q_abs;
  wire [W-1:0] r_def = a[W-1] ? -r_abs : r_abs;
  wire signed [W-1:0] q_v = $signed(a) / $signed(b);
  wire signed [W-1:0] r_v = $signed(a) % $signed(b);
  wire ovf = (a == {1'b1, {(W-1){1'b0}}}) && (&b);
  always @(*) if (b != 0 && !ovf) begin
    assert (q_def == q_v);
    assert (r_def == r_v);
  end
`endif
endmodule
