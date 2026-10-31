  // ---- Vérification formelle (T3, scripts/formal-m.sh) : l'extension M telle que compilée par bsc ≡ ISA ----
  // Référence écrite d'après le manuel RISC-V (chapitre M) : produit bas de 32 bits ; moitié haute du produit de 64 bits
  // des opérandes étendus (mod 2^64, c'est la moitié haute du produit signé, mixte ou non signé) ; division et reste
  // non signés ; division signée **tronquée vers zéro** et reste **du signe du dividende**, écrits par leur définition —
  // quotient des valeurs absolues, affecté du produit des signes ; reste des valeurs absolues, affecté du signe du
  // dividende (|−2^31| tient sur 32 bits non signés) — ; division par zéro et dépassement (−2^31 / −1) selon la table de
  // l'ISA. L'égalité de cette définition avec les opérateurs signés `/` et `%` de Verilog est contrôlée à part, à
  // largeur réduite (verif/formal/divdef.v, tâches m_divdef*). Le produit bas a son propre multiplieur de 32 bits : un
  // multiplieur de 64 bits partagé avec mulhu ne se compare pas au sien (le solveur n'en sort pas).
`ifdef FORMAL
`ifdef M_F3
  // une instruction à la fois (tâches m_f0 .. m_f7) : le solveur ne porte qu'un diviseur ou un multiplieur
  always @(*) assume (m_f3 == `M_F3);
`endif
  wire [31:0] f_a = m_x_4, f_b = m_x_5;
  wire [63:0] f_as = {{32{f_a[31]}}, f_a}, f_bs = {{32{f_b[31]}}, f_b};
  wire [63:0] f_au = {32'd0, f_a},         f_bu = {32'd0, f_b};
  wire [63:0] f_p_ss = f_as * f_bs, f_p_su = f_as * f_bu, f_p_uu = f_au * f_bu;
  wire [31:0] f_p_lo = f_a * f_b;
  wire [31:0] f_abs_a = f_a[31] ? -f_a : f_a, f_abs_b = f_b[31] ? -f_b : f_b;
  wire [31:0] f_q_abs = f_abs_a / f_abs_b, f_r_abs = f_abs_a % f_abs_b;
  wire [31:0] f_q_s = (f_a[31] ^ f_b[31]) ? -f_q_abs : f_q_abs;   // quotient tronqué vers zéro
  wire [31:0] f_r_s = f_a[31] ? -f_r_abs : f_r_abs;               // reste du signe du dividende
  wire [31:0] f_q_u = f_a / f_b;
  wire [31:0] f_r_u = f_a % f_b;
  wire f_bz  = (f_b == 32'd0);
  wire f_ovf = (f_a == 32'h80000000) && (f_b == 32'hFFFFFFFF);
  reg [31:0] f_ref;
  always @(*) begin
    case (m_f3)
      3'd0: f_ref = f_p_lo;                                         // mul
      3'd1: f_ref = f_p_ss[63:32];                                  // mulh
      3'd2: f_ref = f_p_su[63:32];                                  // mulhsu
      3'd3: f_ref = f_p_uu[63:32];                                  // mulhu
      3'd4: f_ref = f_bz ? 32'hFFFFFFFF : f_ovf ? 32'h80000000 : f_q_s;  // div
      3'd5: f_ref = f_bz ? 32'hFFFFFFFF : f_q_u;                    // divu
      3'd6: f_ref = f_bz ? f_a : f_ovf ? 32'd0 : f_r_s;             // rem
      default: f_ref = f_bz ? f_a : f_r_u;                          // remu
    endcase
    assert (m == f_ref);
  end
`endif
