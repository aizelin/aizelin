// Modèles de référence des blocs de l'ECP5, ÉCRITS ICI pour être comparés à ceux que les simulations du dépôt
// utilisent (DP16KD : cells_sim.v de Yosys complété par scripts/mk-dp16kd-sim.py ; MULT18X18D : eqy/mult18x18d-model.v).
// Écrits d'après la description publique des blocs (EBR et multiplieur 18x18 : notes techniques de Lattice sur la
// mémoire et les DSP de l'ECP5) et d'après ce que Yosys suppose en les instanciant (techlibs/ecp5/brams.txt,
// brams_map.v, dsp_map.v), avec une organisation différente de celle des modèles comparés :
//   - mémoire : 2 048 cellules de 9 bits, jamais un flot de bits ; un mot de largeur 1, 2 ou 4 occupe les 8 premiers
//     bits de cellules de 9 bits successives, un mot de 9 bits une cellule, un mot de 18 bits deux cellules ;
//   - produit : développement du produit signé en produit non signé moins les termes de signe, modulo 2^36.
// Ces modèles reposent sur les mêmes hypothèses de fabricant que les autres (docs/tcb.md, T4) : ils ne les lèvent pas.
// Ports vectoriels (les modèles comparés ont des ports scalaires).

module DP16KD_REF #(
  parameter integer DATA_WIDTH_A = 18, parameter integer DATA_WIDTH_B = 18,
  parameter RESETMODE = "SYNC",
  parameter WRITEMODE_A = "NORMAL", parameter WRITEMODE_B = "NORMAL",
  parameter CLKAMUX = "CLKA", parameter CLKBMUX = "CLKB",
  parameter [319:0] INITVAL_00 = 0, INITVAL_01 = 0, INITVAL_02 = 0, INITVAL_03 = 0, INITVAL_04 = 0, INITVAL_05 = 0, INITVAL_06 = 0, INITVAL_07 = 0,
  parameter [319:0] INITVAL_08 = 0, INITVAL_09 = 0, INITVAL_0A = 0, INITVAL_0B = 0, INITVAL_0C = 0, INITVAL_0D = 0, INITVAL_0E = 0, INITVAL_0F = 0,
  parameter [319:0] INITVAL_10 = 0, INITVAL_11 = 0, INITVAL_12 = 0, INITVAL_13 = 0, INITVAL_14 = 0, INITVAL_15 = 0, INITVAL_16 = 0, INITVAL_17 = 0,
  parameter [319:0] INITVAL_18 = 0, INITVAL_19 = 0, INITVAL_1A = 0, INITVAL_1B = 0, INITVAL_1C = 0, INITVAL_1D = 0, INITVAL_1E = 0, INITVAL_1F = 0,
  parameter [319:0] INITVAL_20 = 0, INITVAL_21 = 0, INITVAL_22 = 0, INITVAL_23 = 0, INITVAL_24 = 0, INITVAL_25 = 0, INITVAL_26 = 0, INITVAL_27 = 0,
  parameter [319:0] INITVAL_28 = 0, INITVAL_29 = 0, INITVAL_2A = 0, INITVAL_2B = 0, INITVAL_2C = 0, INITVAL_2D = 0, INITVAL_2E = 0, INITVAL_2F = 0,
  parameter [319:0] INITVAL_30 = 0, INITVAL_31 = 0, INITVAL_32 = 0, INITVAL_33 = 0, INITVAL_34 = 0, INITVAL_35 = 0, INITVAL_36 = 0, INITVAL_37 = 0,
  parameter [319:0] INITVAL_38 = 0, INITVAL_39 = 0, INITVAL_3A = 0, INITVAL_3B = 0, INITVAL_3C = 0, INITVAL_3D = 0, INITVAL_3E = 0, INITVAL_3F = 0
) (
  input CLKA, CEA, WEA, RSTA, input [13:0] ADA, input [17:0] DIA, output reg [17:0] DOA,
  input CLKB, CEB, WEB, RSTB, input [13:0] ADB, input [17:0] DIB, output reg [17:0] DOB
);
  reg [8:0] mem9 [0:2047];
  wire [20479:0] initv = {INITVAL_3F, INITVAL_3E, INITVAL_3D, INITVAL_3C, INITVAL_3B, INITVAL_3A, INITVAL_39, INITVAL_38,
                         INITVAL_37, INITVAL_36, INITVAL_35, INITVAL_34, INITVAL_33, INITVAL_32, INITVAL_31, INITVAL_30,
                         INITVAL_2F, INITVAL_2E, INITVAL_2D, INITVAL_2C, INITVAL_2B, INITVAL_2A, INITVAL_29, INITVAL_28,
                         INITVAL_27, INITVAL_26, INITVAL_25, INITVAL_24, INITVAL_23, INITVAL_22, INITVAL_21, INITVAL_20,
                         INITVAL_1F, INITVAL_1E, INITVAL_1D, INITVAL_1C, INITVAL_1B, INITVAL_1A, INITVAL_19, INITVAL_18,
                         INITVAL_17, INITVAL_16, INITVAL_15, INITVAL_14, INITVAL_13, INITVAL_12, INITVAL_11, INITVAL_10,
                         INITVAL_0F, INITVAL_0E, INITVAL_0D, INITVAL_0C, INITVAL_0B, INITVAL_0A, INITVAL_09, INITVAL_08,
                         INITVAL_07, INITVAL_06, INITVAL_05, INITVAL_04, INITVAL_03, INITVAL_02, INITVAL_01, INITVAL_00};
  integer g;
  initial begin
    // INITVAL_xx range 16 groupes de 18 bits, un groupe tous les 20 bits ; le groupe n (n = 16 xx + i) est formé des
    // cellules 2n (bits 8:0) et 2n+1 (bits 17:9)
    for (g = 0; g < 1024; g = g + 1) begin
      mem9[2*g]   = initv[(g / 16) * 320 + (g % 16) * 20 +: 9];
      mem9[2*g+1] = initv[(g / 16) * 320 + (g % 16) * 20 + 9 +: 9];
    end
    DOA = 18'd0;
    DOB = 18'd0;
  end

  // lecture d'un mot : largeur w, adresse de mot a
  function [17:0] rd;
    input integer w; input integer a;
    integer k, s;
    begin
      rd = 18'd0;
      if (w == 18) rd = {mem9[2*a+1], mem9[2*a]};
      else if (w == 9) rd = {9'd0, mem9[a]};
      else for (k = 0; k < w; k = k + 1) begin
        s = a * w + k;                       // rang du bit dans le flot de données
        rd[k] = mem9[s / 8][s % 8];          // cellule s/8, bit s%8 : le 9e bit de chaque cellule est inutilisé
      end
    end
  endfunction
  // écriture : be[0] pour les 9 bits bas, be[1] pour les 9 bits hauts (largeur 18) ; ailleurs be[0] seul
  task wr;
    input integer w; input integer a; input [17:0] d; input [1:0] be;
    integer k, s;
    begin
      if (w == 18) begin
        if (be[0]) mem9[2*a]   = d[8:0];
        if (be[1]) mem9[2*a+1] = d[17:9];
      end else if (w == 9) mem9[a] = d[8:0];
      else for (k = 0; k < w; k = k + 1) begin
        s = a * w + k;
        mem9[s / 8][s % 8] = d[k];
      end
    end
  endtask
  function integer wordaddr;
    input integer w; input [13:0] ad;
    begin
      case (w) 1: wordaddr = ad; 2: wordaddr = ad >> 1; 4: wordaddr = ad >> 2; 9: wordaddr = ad >> 3; default: wordaddr = ad >> 4; endcase
    end
  endfunction

  wire clka = (CLKAMUX == "INV") ? ~CLKA : CLKA;
  wire clkb = (CLKBMUX == "INV") ? ~CLKB : CLKB;
  reg [17:0] oldw, neww;
  // RESETMODE SYNC : la remise à zéro agit au front, sans attendre CE, et interdit l'écriture du même cycle (ce que
  // suppose Yosys, brams.txt « rdsrst zero ungated block_wr ») ; ASYNC : la sortie est nulle tant que RST vaut 1.
  task port_a;
    begin
      if (RESETMODE == "SYNC" && RSTA) DOA <= 18'd0;
      else if (CEA) begin
        oldw = rd(DATA_WIDTH_A, wordaddr(DATA_WIDTH_A, ADA));
        if (WEA) begin
          wr(DATA_WIDTH_A, wordaddr(DATA_WIDTH_A, ADA), DIA, DATA_WIDTH_A == 18 ? {ADA[1], ADA[0]} : 2'b01);
          neww = rd(DATA_WIDTH_A, wordaddr(DATA_WIDTH_A, ADA));
          if (WRITEMODE_A == "WRITETHROUGH") DOA <= neww;
          else if (WRITEMODE_A == "READBEFOREWRITE") DOA <= oldw;
        end else DOA <= oldw;
      end
    end
  endtask
  task port_b;
    begin
      if (RESETMODE == "SYNC" && RSTB) DOB <= 18'd0;
      else if (CEB) begin
        oldw = rd(DATA_WIDTH_B, wordaddr(DATA_WIDTH_B, ADB));
        if (WEB) begin
          wr(DATA_WIDTH_B, wordaddr(DATA_WIDTH_B, ADB), DIB, DATA_WIDTH_B == 18 ? {ADB[1], ADB[0]} : 2'b01);
          neww = rd(DATA_WIDTH_B, wordaddr(DATA_WIDTH_B, ADB));
          if (WRITEMODE_B == "WRITETHROUGH") DOB <= neww;
          else if (WRITEMODE_B == "READBEFOREWRITE") DOB <= oldw;
        end else DOB <= oldw;
      end
    end
  endtask
  // chaque port est traité atomiquement à son front ; les accès simultanés se font à des mots distincts
  always @(posedge clka) port_a;
  always @(posedge clkb) port_b;
  always @(*) begin
    if (RESETMODE == "ASYNC" && RSTA) DOA = 18'd0;
    if (RESETMODE == "ASYNC" && RSTB) DOB = 18'd0;
  end
endmodule

// Multiplieur 18x18 en configuration combinatoire (aucun registre interne, C = 0, SOURCEA = SOURCEB = 0).
module MULT18X18D_REF(input [17:0] A, input [17:0] B, input SIGNEDA, input SIGNEDB, output [35:0] P);
  // valeur de chaque opérande comme entier non signé de 36 bits, puis correction : un opérande signé de bit de poids
  // fort 1 vaut sa valeur non signée moins 2^18 ; le produit modulo 2^36 en découle
  wire [35:0] ua = {18'd0, A};
  wire [35:0] ub = {18'd0, B};
  wire [35:0] corr_a = (SIGNEDA & A[17]) ? (ub << 18) : 36'd0;     // 2^18 * ub
  wire [35:0] corr_b = (SIGNEDB & B[17]) ? (ua << 18) : 36'd0;     // 2^18 * ua
  assign P = ua * ub - corr_a - corr_b;      // le terme 2^36 des deux signes est nul modulo 2^36
endmodule
