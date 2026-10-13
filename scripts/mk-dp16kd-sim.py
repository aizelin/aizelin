#!/usr/bin/env python3
"""Fabrique une copie de cells_sim.v de Yosys où la primitive DP16KD a un comportement.

Constat (2026-10-13) : dans Yosys 0.33, `module DP16KD` de techlibs/ecp5/cells_sim.v ne contient
que des paramètres et des ports, aucun `assign` ni `always` : ses sorties ne sont jamais pilotées.
Toute simulation d'une netlist qui contient des blocs RAM (mappage par défaut) rend donc des `x`.

Ce script insère un modèle comportemental dans le module existant (on garde l'en-tête de Yosys :
ports et paramètres identiques). Le modèle couvre ce que les netlists de ce dépôt utilisent :
- REGMODE NOREG ; CS décodés à « 0b000 » avec CS = 0 ; RESETMODE SYNC ou ASYNC ; GSR ignoré ;
- largeurs 1, 2, 4, 9, 18 par port ; WRITEMODE NORMAL, WRITETHROUGH, READBEFOREWRITE ;
- en largeur 18, ADx[1:0] sont les autorisations d'écriture des octets de 9 bits (convention du
  mappage de Yosys, techlibs/ecp5/brams_map.v) ;
- pas de collision entre les deux ports sur la même adresse (non modélisée, signalée).

HYPOTHÈSES NON VÉRIFIÉES CONTRE LE SILICIUM (à garder dans docs/tcb.md) :
1. la mémoire physique est un flot de 18 432 bits ; INITVAL_xx[i*20 +: 18] est le groupe de 18
   bits n° 16*xx+i (convention du mappage de Yosys, init_slice). Un mot de largeur W à l'adresse
   a occupe les bits [a*W, a*W+W) du flot de données ; en largeur < 9, ce flot ne remplit que 8
   bits sur chaque groupe de 9 (le 9e est ignoré), en largeur 9 et 18 il est direct. Ce
   dernier point est déduit des INITVAL produits par Yosys (motif 0x1feff), pas d'un document
   de Lattice ;
2. le comportement d'écriture/lecture suit la description publique de Lattice (TN1264) telle que
   je la lis, sans modèle propriétaire pour la confronter.
Ce modèle valide donc le câblage choisi par Yosys (adresses, autorisations, modes), pas le silicium.

Usage : mk-dp16kd-sim.py <cells_sim.v de Yosys> <sortie.v>
"""
import re
import sys

src, dst = sys.argv[1], sys.argv[2]
text = open(src, encoding="utf-8").read()

m = re.search(r"^module DP16KD\(.*?^endmodule", text, re.S | re.M)
if not m:
    sys.exit("module DP16KD introuvable")
mod = m.group(0)

init_loop = []
for xx in range(64):
    init_loop.append(f"    for (k = 0; k < 16*18; k = k + 1) mem[{xx * 288} + k] = INITVAL_{xx:02X}[(k/18)*20 + (k%18)];")

beh = r"""
  // ---- comportement (ajouté par scripts/mk-dp16kd-sim.py ; voir l'en-tête du script) ----
  reg mem [0:18431];
  reg [17:0] doa_r = 18'd0, dob_r = 18'd0;
  assign {DOA17,DOA16,DOA15,DOA14,DOA13,DOA12,DOA11,DOA10,DOA9,DOA8,DOA7,DOA6,DOA5,DOA4,DOA3,DOA2,DOA1,DOA0} = doa_r;
  assign {DOB17,DOB16,DOB15,DOB14,DOB13,DOB12,DOB11,DOB10,DOB9,DOB8,DOB7,DOB6,DOB5,DOB4,DOB3,DOB2,DOB1,DOB0} = dob_r;
  integer k;
  initial begin
""" + "\n".join(init_loop) + r"""
    if (REGMODE_A != "NOREG" || REGMODE_B != "NOREG") $display("DP16KD sim: REGMODE non modelise");
    if (CSDECODE_A != "0b000" || CSDECODE_B != "0b000") $display("DP16KD sim: CSDECODE non modelise");
  end

  wire [13:0] ada = {ADA13,ADA12,ADA11,ADA10,ADA9,ADA8,ADA7,ADA6,ADA5,ADA4,ADA3,ADA2,ADA1,ADA0};
  wire [13:0] adb = {ADB13,ADB12,ADB11,ADB10,ADB9,ADB8,ADB7,ADB6,ADB5,ADB4,ADB3,ADB2,ADB1,ADB0};
  wire [17:0] dia = {DIA17,DIA16,DIA15,DIA14,DIA13,DIA12,DIA11,DIA10,DIA9,DIA8,DIA7,DIA6,DIA5,DIA4,DIA3,DIA2,DIA1,DIA0};
  wire [17:0] dib = {DIB17,DIB16,DIB15,DIB14,DIB13,DIB12,DIB11,DIB10,DIB9,DIB8,DIB7,DIB6,DIB5,DIB4,DIB3,DIB2,DIB1,DIB0};
  wire clka = (CLKAMUX == "INV") ? !CLKA : CLKA;
  wire clkb = (CLKBMUX == "INV") ? !CLKB : CLKB;
  wire sela = ({CSA2,CSA1,CSA0} == 3'b000);
  wire selb = ({CSB2,CSB1,CSB0} == 3'b000);

  // adresse logique (en mots de largeur w) et décalage de bit dans le flot linéaire
  function integer woff;
    input integer w; input [13:0] ad;
    integer a;
    begin
      case (w)
        1:  a = ad[13:0];
        2:  a = ad[13:1];
        4:  a = ad[13:2];
        9:  a = ad[13:3];
        default: a = ad[13:4];
      endcase
      woff = a * w;
    end
  endfunction

  // position physique du bit s du flot de données : en largeur < 9, les octets de 8 bits de
  // données occupent chacun un groupe de 9 (le 9e bit, « parité », est inutilisé) ;
  // en largeur 9 et 18, flot direct.
  function integer phys;
    input integer w; input integer s;
    begin
      if (w < 9) phys = (s / 8) * 9 + (s % 8);
      else phys = s;
    end
  endfunction

  function [17:0] rdword;
    input integer w; input integer off;
    integer b;
    begin
      rdword = 18'd0;
      for (b = 0; b < w; b = b + 1) rdword[b] = mem[phys(w, off + b)];
    end
  endfunction

  // port A
  integer offa, ba;
  reg [17:0] olda, newa;
  always @(posedge RSTA) if (RESETMODE == "ASYNC") doa_r <= 18'd0;
  always @(posedge clka) begin
    if (RSTA && (RESETMODE == "ASYNC" || (CEA && sela))) doa_r <= 18'd0;
    else if (CEA && sela) begin
      offa = woff(DATA_WIDTH_A, ada);
      olda = rdword(DATA_WIDTH_A, offa);
      newa = olda;
      if (WEA) begin
        if (DATA_WIDTH_A == 18) begin
          for (ba = 0; ba < 9; ba = ba + 1) begin
            if (ADA0) begin newa[ba] = dia[ba]; mem[phys(DATA_WIDTH_A, offa + ba)] = dia[ba]; end
            if (ADA1) begin newa[ba+9] = dia[ba+9]; mem[phys(DATA_WIDTH_A, offa + ba + 9)] = dia[ba+9]; end
          end
        end else begin
          for (ba = 0; ba < DATA_WIDTH_A; ba = ba + 1) begin newa[ba] = dia[ba]; mem[phys(DATA_WIDTH_A, offa + ba)] = dia[ba]; end
        end
        if (WRITEMODE_A == "WRITETHROUGH") doa_r <= newa;
        else if (WRITEMODE_A == "READBEFOREWRITE") doa_r <= olda;
        // NORMAL : la sortie ne change pas pendant une écriture
      end else doa_r <= olda;
    end
  end

  // port B
  integer offb, bb;
  reg [17:0] oldb, newb;
  always @(posedge RSTB) if (RESETMODE == "ASYNC") dob_r <= 18'd0;
  always @(posedge clkb) begin
    if (RSTB && (RESETMODE == "ASYNC" || (CEB && selb))) dob_r <= 18'd0;
    else if (CEB && selb) begin
      offb = woff(DATA_WIDTH_B, adb);
      oldb = rdword(DATA_WIDTH_B, offb);
      newb = oldb;
      if (WEB) begin
        if (DATA_WIDTH_B == 18) begin
          for (bb = 0; bb < 9; bb = bb + 1) begin
            if (ADB0) begin newb[bb] = dib[bb]; mem[phys(DATA_WIDTH_B, offb + bb)] = dib[bb]; end
            if (ADB1) begin newb[bb+9] = dib[bb+9]; mem[phys(DATA_WIDTH_B, offb + bb + 9)] = dib[bb+9]; end
          end
        end else begin
          for (bb = 0; bb < DATA_WIDTH_B; bb = bb + 1) begin newb[bb] = dib[bb]; mem[phys(DATA_WIDTH_B, offb + bb)] = dib[bb]; end
        end
        if (WRITEMODE_B == "WRITETHROUGH") dob_r <= newb;
        else if (WRITEMODE_B == "READBEFOREWRITE") dob_r <= oldb;
      end else dob_r <= oldb;
    end
  end
"""

new_mod = mod[: mod.rindex("endmodule")] + beh + "endmodule"
open(dst, "w", encoding="utf-8", newline="\n").write(text.replace(mod, new_mod))
print("ok ->", dst)
