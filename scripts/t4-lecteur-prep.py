#!/usr/bin/env python3
"""T4, lecture du Verilog : prépare les sources du processeur pour deux lecteurs indépendants (Yosys et Icarus
Verilog), qui reçoivent exactement les mêmes fichiers (scripts/t4-lecteur.sh).

Trois retouches, faites ici parce qu'Icarus ne sait pas synthétiser ces constructions :
  1. les régions « // synopsys translate_off … translate_on » sont retirées (code de simulation : contrôles avec
     $display ; Yosys les ignore de lui-même) ;
  2. le module RegFile (la seule mémoire du processeur, bibliothèque de bsc) est remplacé par un module sans
     mémoire dont trois registres captent l'écriture et dont les sorties dépendent de ces registres et des
     adresses de lecture : tout le câblage autour du module reste comparé ;
  3. chaque « assign w = a OP b ; » avec OP parmi * / % devient une instance d'un module AZ_OP dont deux
     registres captent les opérandes et dont la sortie est un troisième registre : le câblage des opérandes et
     l'usage du résultat restent comparés, pas le sens de l'opérateur.
Ce qui n'est donc PAS relu par le second lecteur : le corps de RegFile.v, le sens de ces opérateurs (huit lignes
de mkTop.v), et tout fichier non donné ici (system.v, ecp5_top.v).

Usage : t4-lecteur-prep.py <dossier de sortie> <fichier.v>...
"""
import os
import re
import sys

out = sys.argv[1]
os.makedirs(out, exist_ok=True)
nops = 0
for p in sys.argv[2:]:
    t = open(p, encoding="utf-8", errors="replace").read()
    n = len(re.findall(r"//\s*synopsys\s+translate_off", t))
    t = re.sub(r"//\s*synopsys\s+translate_off.*?//\s*synopsys\s+translate_on[^\n]*", "", t, flags=re.S)
    t = re.sub(r"//\s*synopsys\s+translate_off.*?(?=\bendmodule\b)", "", t, flags=re.S)
    widths = {}
    for m in re.finditer(r"\b(?:wire|reg|input|output)\s*(?:\[\s*(\d+)\s*:\s*0\s*\])?\s*([^;]+);", t):
        w = int(m.group(1)) + 1 if m.group(1) else 1
        for name in m.group(2).split(","):
            name = name.strip()
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_$]*", name):
                widths.setdefault(name, w)

    def op(m):
        global nops
        y, a, o, b = m.group(1), m.group(2), m.group(3), m.group(4)
        for x in (y, a, b):
            if x not in widths:
                sys.exit("largeur inconnue : %s" % x)
        nops += 1
        return ("AZ_OP #(.AW(%d), .BW(%d), .YW(%d)) az_op_%d (.CLK(CLK), .A(%s), .B(%s), .Y(%s)); // %s"
                % (widths[a], widths[b], widths[y], nops, a, b, y, {"*": "mul", "/": "div", "%": "mod"}[o]))
    t = re.sub(r"\bassign\s+([A-Za-z_][\w$]*)\s*=\s*([A-Za-z_][\w$]*)\s*([*/%])\s*([A-Za-z_][\w$]*)\s*;", op, t)
    if re.search(r"[^/*]\s[*/%]\s[^/*]", re.sub(r"//[^\n]*", "", t)):
        left = [l for l in re.sub(r"//[^\n]*", "", t).split("\n") if re.search(r"\s[*/%]\s", l)]
        if left:
            sys.exit("%s : opérateur arithmétique restant : %s" % (p, left[0].strip()[:80]))
    open(os.path.join(out, os.path.basename(p)), "w", encoding="utf-8").write(t)
    print("%s : %d région(s) de simulation retirée(s)" % (os.path.basename(p), n))
print("opérateurs * / %% remplacés par des instances : %d" % nops)
open(os.path.join(out, "az_stubs.v"), "w").write('''// Modules de substitution pour comparer deux lecteurs de Verilog (scripts/t4-lecteur-prep.py).
module RegFile(CLK, ADDR_IN, D_IN, WE, ADDR_1, D_OUT_1, ADDR_2, D_OUT_2, ADDR_3, D_OUT_3, ADDR_4, D_OUT_4, ADDR_5, D_OUT_5);
   parameter addr_width = 1;
   parameter data_width = 1;
   parameter lo = 0;
   parameter hi = 1;
   input CLK;
   input [addr_width - 1 : 0] ADDR_IN;
   input [data_width - 1 : 0] D_IN;
   input WE;
   input [addr_width - 1 : 0] ADDR_1, ADDR_2, ADDR_3, ADDR_4, ADDR_5;
   output [data_width - 1 : 0] D_OUT_1, D_OUT_2, D_OUT_3, D_OUT_4, D_OUT_5;
   reg [data_width - 1 : 0] stub_d;
   reg [addr_width - 1 : 0] stub_a;
   reg stub_we;
   always @(posedge CLK) begin
      stub_d <= D_IN;
      stub_a <= ADDR_IN;
      stub_we <= WE;
   end
   wire [data_width - 1 : 0] m = stub_d ^ {data_width{stub_we}} ^ stub_a;
   assign D_OUT_1 = m ^ ADDR_1;
   assign D_OUT_2 = m ^ {ADDR_2, 1'b0};
   assign D_OUT_3 = m ^ {ADDR_3, 2'b0};
   assign D_OUT_4 = m ^ {ADDR_4, 3'b0};
   assign D_OUT_5 = m ^ {ADDR_5, 4'b0};
endmodule

module AZ_OP(CLK, A, B, Y);
   parameter AW = 1;
   parameter BW = 1;
   parameter YW = 1;
   input CLK;
   input [AW - 1 : 0] A;
   input [BW - 1 : 0] B;
   output [YW - 1 : 0] Y;
   reg [AW - 1 : 0] stub_a;
   reg [BW - 1 : 0] stub_b;
   reg [YW - 1 : 0] stub_y;
   always @(posedge CLK) begin
      stub_a <= A;
      stub_b <= B;
      stub_y <= stub_y ^ stub_a ^ stub_b;
   end
   assign Y = stub_y;
endmodule
''')
