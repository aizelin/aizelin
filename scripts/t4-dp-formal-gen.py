#!/usr/bin/env python3
"""T4, DP16KD : fabrique de quoi PROUVER (SymbiYosys, induction) que le modèle de simulation du dépôt égale le modèle de
référence de verif/t4/ref_blocs.v, pour toute suite d'entrées et toute adresse, dans les modes de la netlist.

Usage : t4-dp-formal-gen.py <modes.json> <cells_beh.v> <ref_blocs.v> <dossier de sortie>
Écrit dans le dossier : fm.v (modèle du dépôt, copie instrumentée), fr.v (référence, copie instrumentée), dpf_<n>.v (miter),
dpf_<n>.sby, liste.txt.

Les copies ne changent aucune ligne de comportement ; elles ajoutent seulement
  - des sorties de sonde : FP_BIT (le bit physique FP_P de la mémoire) et FP_GSA/FP_GSB (pour chaque bit de DOA/DOB,
    l'indice du bit physique dont il vient : registre fantôme, jamais lu par le comportement) ;
  - des temporaires distincts par port dans la référence (oldw/neww devenaient partagés entre deux processus) ;
et retirent les deux blocs de remise à zéro asynchrone (RSTA = RSTB = 0 dans la netlist : ils ne s'exécutent jamais, et
deux processus pilotant DOA/DOB sont refusés par Yosys). Les modes où RST n'est pas constant 0 ne sont pas traités ici.

Raisonnement de la preuve (le fantôme ne peut pas tricher : la conclusion « DOA = DOA de la référence » ne dépend pas de
sa valeur) : pour toute constante libre ps, on affirme
  (1) bit physique ps de la mémoire du modèle = bit ps de la mémoire de la référence ;
  (2) pour chaque bit k des sorties, si son fantôme vaut ps (ou « aucun »), la sortie du modèle égale celle de la référence ;
  (3) les fantômes des deux modèles sont égaux.
Comme ps parcourt tous les indices, (2) donne l'égalité de toutes les sorties à tout instant.
"""
import json
import os
import random
import re
import sys

modes_f, beh_f, ref_f, out = sys.argv[1:5]
os.makedirs(out, exist_ok=True)
modes = json.load(open(modes_f))["DP16KD"]
rnd = random.Random(20261113)
NONE = "15'h7fff"


def sub1(text, old, new, what):
    n = text.count(old)
    if n != 1:
        sys.exit("motif %s : %d occurrence(s) (1 attendue) : %r" % (what, n, old[:80]))
    return text.replace(old, new)


# ---------------- modèle du dépôt ----------------
t = open(beh_f, encoding="utf-8").read()
m = re.search(r"^module DP16KD\(.*?^endmodule", t, re.S | re.M)
mod = m.group(0)
mod = sub1(mod, "\n);", ",\n  input [14:0] FP_P, output FP_BIT, output [269:0] FP_GSA, output [269:0] FP_GSB\n);", "en-tête")
mod = sub1(mod, "  reg [17:0] doa_r = 18'd0, dob_r = 18'd0;",
           "  reg [17:0] doa_r = 18'd0, dob_r = 18'd0;\n"
           "  reg [269:0] gsa = {18{%s}}, gsb = {18{%s}}; reg [269:0] gnA, gnB; integer gkA, gkB;\n"
           "  assign FP_BIT = mem[FP_P]; assign FP_GSA = gsa; assign FP_GSB = gsb;" % (NONE, NONE), "déclarations")
mod = sub1(mod, '  always @(posedge RSTA) if (RESETMODE == "ASYNC") doa_r <= 18\'d0;\n', "", "async A")
mod = sub1(mod, '  always @(posedge RSTB) if (RESETMODE == "ASYNC") dob_r <= 18\'d0;\n', "", "async B")
for p, lo, hi in (("A", "a", "A"), ("B", "b", "B")):
    r = "doa_r" if p == "A" else "dob_r"
    g = "gsa" if p == "A" else "gsb"
    s = "sela" if p == "A" else "selb"
    o, n, off, w = ("olda", "newa", "offa", "DATA_WIDTH_A") if p == "A" else ("oldb", "newb", "offb", "DATA_WIDTH_B")
    mod = sub1(mod, "    if (RST%s && (RESETMODE == \"ASYNC\" || (CE%s && %s))) %s <= 18'd0;" % (p, p, s, r),
               "    if (RST%s && (RESETMODE == \"ASYNC\" || (CE%s && %s))) begin %s <= 18'd0; %s <= {18{%s}}; end" % (p, p, s, r, g, NONE), "reset " + p)
    mod = sub1(mod, "      %s = rdword(%s, %s);" % (o, w, off),
               "      %s = rdword(%s, %s);\n      for (gk%s = 0; gk%s < 18; gk%s = gk%s + 1) gn%s[gk%s*15 +: 15] = (gk%s < %s) ? phys(%s, %s + gk%s) : %s;"
               % (o, w, off, p, p, p, p, p, p, p, w, w, off, p, NONE), "lecture " + p)
    mod = sub1(mod, '        if (WRITEMODE_%s == "WRITETHROUGH") %s <= %s;' % (p, r, n),
               '        if (WRITEMODE_%s == "WRITETHROUGH") begin %s <= %s; %s <= gn%s; end' % (p, r, n, g, p), "wt " + p)
    mod = sub1(mod, '        else if (WRITEMODE_%s == "READBEFOREWRITE") %s <= %s;' % (p, r, o),
               '        else if (WRITEMODE_%s == "READBEFOREWRITE") begin %s <= %s; %s <= gn%s; end' % (p, r, o, g, p), "rbw " + p)
    mod = sub1(mod, "      end else %s <= %s;" % (r, o), "      end else begin %s <= %s; %s <= gn%s; end" % (r, o, g, p), "lecture seule " + p)
open(os.path.join(out, "fm.v"), "w", encoding="utf-8").write(mod + "\n")

# ---------------- référence ----------------
t = open(ref_f, encoding="utf-8").read()
m = re.search(r"^module DP16KD_REF.*?^endmodule", t, re.S | re.M)
ref = m.group(0)
ref = sub1(ref, "output reg [17:0] DOB\n);", "output reg [17:0] DOB,\n  input [14:0] FP_P, output FP_BIT, output [269:0] FP_GSA, output [269:0] FP_GSB\n);", "en-tête ref")
ref = sub1(ref, "  reg [8:0] mem9 [0:2047];",
           "  reg [8:0] mem9 [0:2047];\n"
           "  reg [269:0] gsa = {18{%s}}, gsb = {18{%s}}; reg [269:0] gnA, gnB; integer gkA, gkB;\n"
           "  wire [8:0] fpcell = mem9[FP_P / 9];\n"
           "  assign FP_BIT = fpcell[FP_P %% 9]; assign FP_GSA = gsa; assign FP_GSB = gsb;\n"
           "  function [14:0] gphys;\n    input integer w; input integer a; input integer k;\n    integer s;\n    begin\n"
           "      if (w == 18) gphys = 18 * a + k;\n      else if (w == 9) gphys = 9 * a + k;\n"
           "      else begin s = a * w + k; gphys = 9 * (s / 8) + (s %% 8); end\n    end\n  endfunction" % (NONE, NONE), "déclarations ref")
# Yosys 0.33 refuse l'écriture d'un bit d'un mot de mémoire (« mem9[i][j] = x » donne un $shl invalide quand la mémoire
# reste une mémoire) : en largeur < 9 le mot tient dans une seule cellule (8 divise la largeur et le mot est aligné), il
# est écrit en une lecture-modification-écriture de la cellule.
ref = sub1(ref, "    input integer w; input integer a; input [17:0] d; input [1:0] be;\n    integer k, s;",
           "    input integer w; input integer a; input [17:0] d; input [1:0] be;\n    integer k, s;\n    reg [8:0] tmpc;", "tmpc")
ref = sub1(ref, "      else for (k = 0; k < w; k = k + 1) begin\n        s = a * w + k;\n        mem9[s / 8][s % 8] = d[k];\n      end",
           "      else begin\n        tmpc = mem9[(a * w) / 8];\n        for (k = 0; k < w; k = k + 1) tmpc[(a * w) % 8 + k] = d[k];\n        mem9[(a * w) / 8] = tmpc;\n      end", "écriture")
ref = sub1(ref, "  reg [17:0] oldw, neww;","  reg [17:0] oldwA, newwA, oldwB, newwB;", "temporaires")
ref = sub1(ref, '  always @(*) begin\n    if (RESETMODE == "ASYNC" && RSTA) DOA = 18\'d0;\n    if (RESETMODE == "ASYNC" && RSTB) DOB = 18\'d0;\n  end\n', "", "async ref")
for p in "AB":
    task = re.search(r"  task port_%s;.*?  endtask" % p.lower(), ref, re.S).group(0)
    t2 = task.replace("oldw", "oldw" + p).replace("neww", "neww" + p)
    r, g, w, ad = "DO" + p, "gs" + p.lower(), "DATA_WIDTH_" + p, "AD" + p
    t2 = sub1(t2, "if (RESETMODE == \"SYNC\" && RST%s) %s <= 18'd0;" % (p, r),
              "if (RESETMODE == \"SYNC\" && RST%s) begin %s <= 18'd0; %s <= {18{%s}}; end" % (p, r, g, NONE), "sync reset " + p)
    t2 = sub1(t2, "        oldw%s = rd(%s, wordaddr(%s, %s));" % (p, w, w, ad),
              "        oldw%s = rd(%s, wordaddr(%s, %s));\n        for (gk%s = 0; gk%s < 18; gk%s = gk%s + 1) gn%s[gk%s*15 +: 15] = (gk%s < %s) ? gphys(%s, wordaddr(%s, %s), gk%s) : %s;"
              % (p, w, w, ad, p, p, p, p, p, p, p, w, w, w, ad, p, NONE), "lecture ref " + p)
    # Yosys remplace toute mémoire relue après une écriture bloquante du même processus par une liste de registres
    # (18 432 bascules : hors de portée) ; la relecture du mot écrit devient sa valeur calculée : octets autorisés de
    # la donnée en largeur 18 (le reste garde l'ancien contenu), donnée tronquée à la largeur sinon (la lecture
    # rend 0 au-delà de la largeur). La copie est comparée à l'original par simulation (scripts/t4-dp-formal.sh).
    t2 = sub1(t2, "          neww%s = rd(%s, wordaddr(%s, %s));" % (p, w, w, ad),
              "          neww%s = (%s == 18) ? {(%s[1] ? DI%s[17:9] : oldw%s[17:9]), (%s[0] ? DI%s[8:0] : oldw%s[8:0])} : (DI%s & ((%s == 9) ? 18'h001ff : (%s == 4) ? 18'h0000f : (%s == 2) ? 18'h00003 : 18'h00001));"
              % (p, w, ad, p, p, ad, p, p, p, w, w, w), "relecture ref " + p)
    t2 = sub1(t2, '          if (WRITEMODE_%s == "WRITETHROUGH") %s <= neww%s;' % (p, r, p),
              '          if (WRITEMODE_%s == "WRITETHROUGH") begin %s <= neww%s; %s <= gn%s; end' % (p, r, p, g, p), "wt ref " + p)
    t2 = sub1(t2, '          else if (WRITEMODE_%s == "READBEFOREWRITE") %s <= oldw%s;' % (p, r, p),
              '          else if (WRITEMODE_%s == "READBEFOREWRITE") begin %s <= oldw%s; %s <= gn%s; end' % (p, r, p, g, p), "rbw ref " + p)
    t2 = sub1(t2, "        end else %s <= oldw%s;" % (r, p), "        end else begin %s <= oldw%s; %s <= gn%s; end" % (r, p, g, p), "lecture seule ref " + p)
    ref = ref.replace(task, t2)
open(os.path.join(out, "fr.v"), "w", encoding="utf-8").write(ref + "\n")

# ---------------- miters ----------------
SH = {1: 0, 2: 1, 4: 2, 9: 3, 18: 4}
names = []
for i, md in enumerate(modes):
    par, pins = md["par"], md["pins"]
    if pins["RSTA"] != "0" or pins["RSTB"] != "0":
        sys.exit("RST non constant 0 : mode non traité")
    wa, wb = par["DATA_WIDTH_A"], par["DATA_WIDTH_B"]
    ena, enb = pins["CEA"] != "0", pins["CEB"] != "0"
    if ena and enb and wa != wb:
        sys.exit("deux ports actifs de largeurs différentes : non traité")
    inits = {"INITVAL_%02X" % k: "320'h%080x" % rnd.getrandbits(320) for k in range(64)}
    pm = {"DATA_WIDTH_A": wa, "DATA_WIDTH_B": wb, "RESETMODE": '"%s"' % par["RESETMODE"],
          "WRITEMODE_A": '"%s"' % par["WRITEMODE_A"], "WRITEMODE_B": '"%s"' % par["WRITEMODE_B"],
          "CLKAMUX": '"%s"' % par["CLKAMUX"], "CLKBMUX": '"%s"' % par["CLKBMUX"]}
    pm_m = dict(pm, REGMODE_A='"NOREG"', REGMODE_B='"NOREG"', CSDECODE_A='"0b000"', CSDECODE_B='"0b000"', GSR='"DISABLED"')
    pm_m.update(inits)
    pm_r = dict(pm)
    pm_r.update(inits)
    fmt = lambda d: ",\n    ".join(".%s(%s)" % kv for kv in d.items())

    def drive(pin, expr):
        c = pins[pin]
        return "1'b0" if c == "0" else "1'b1" if c == "1" else expr

    conn = lambda pre, n, sig: ",\n    ".join(".%s%d(%s[%d])" % (pre, k, sig, k) for k in range(n))
    sh = SH[wb]
    coll = ("  // les deux ports ne touchent jamais le même mot dans un même cycle (hypothèse documentée du modèle)\n"
            "  always @(*) assume (!(ceAe && ceBe) || ((adAe >> %d) != (adBe >> %d)));\n" % (sh, sh)) if ena and enb else ""
    v = f"""// miter engendré par scripts/t4-dp-formal-gen.py ; mode {i} (A : largeur {wa}, B : largeur {wb})
`default_nettype none
module dpf(input wire clk, input wire ceA, weA, ceB, weB, input wire [13:0] adA, adB, input wire [17:0] diA, diB);
  wire ceAe = {drive("CEA", "ceA")}, weAe = {drive("WEA", "weA")}, ceBe = {drive("CEB", "ceB")}, weBe = {drive("WEB", "weB")};
  wire [13:0] adAe = {{adA[13:2], {drive("ADA1", "adA[1]")}, {drive("ADA0", "adA[0]")}}};
  wire [13:0] adBe = {{adB[13:2], {drive("ADB1", "adB[1]")}, {drive("ADB0", "adB[0]")}}};
  (* anyconst *) reg [14:0] ps;
  always @(*) assume (ps < 15'd18432 || ps == 15'h7fff);
  wire [17:0] doaM, dobM, doaR, dobR;
  wire bitM, bitR;
  wire [269:0] gaM, gbM, gaR, gbR;
  DP16KD #(
    {fmt(pm_m)}
  ) m (
    .CLKA(clk), .CEA(ceAe), .OCEA(1'b1), .WEA(weAe), .RSTA(1'b0), .CSA2(1'b0), .CSA1(1'b0), .CSA0(1'b0),
    {conn("ADA", 14, "adAe")},
    {conn("DIA", 18, "diA")},
    {conn("DOA", 18, "doaM")},
    .CLKB(clk), .CEB(ceBe), .OCEB(1'b1), .WEB(weBe), .RSTB(1'b0), .CSB2(1'b0), .CSB1(1'b0), .CSB0(1'b0),
    {conn("ADB", 14, "adBe")},
    {conn("DIB", 18, "diB")},
    {conn("DOB", 18, "dobM")},
    .FP_P(ps), .FP_BIT(bitM), .FP_GSA(gaM), .FP_GSB(gbM)
  );
  DP16KD_REF #(
    {fmt(pm_r)}
  ) r (
    .CLKA(clk), .CEA(ceAe), .WEA(weAe), .RSTA(1'b0), .ADA(adAe), .DIA(diA), .DOA(doaR),
    .CLKB(clk), .CEB(ceBe), .WEB(weBe), .RSTB(1'b0), .ADB(adBe), .DIB(diB), .DOB(dobR),
    .FP_P(ps), .FP_BIT(bitR), .FP_GSA(gaR), .FP_GSB(gbR)
  );
{coll}  integer k;
  reg ok = 1;
  always @(*) begin
    ok = 1;
    if (gaM !== gaR || gbM !== gbR) ok = 0;
    if (ps < 15'd18432 && bitM !== bitR) ok = 0;
    for (k = 0; k < 18; k = k + 1) begin
      if (gaM[k*15 +: 15] == ps && doaM[k] !== doaR[k]) ok = 0;
      if (gbM[k*15 +: 15] == ps && dobM[k] !== dobR[k]) ok = 0;
    end
    assert (ok);
  end
endmodule
"""
    open(os.path.join(out, "dpf_%d.v" % i), "w", encoding="utf-8").write(v)
    open(os.path.join(out, "dpf_%d.sby" % i), "w", encoding="utf-8").write(f"""[options]
mode prove
multiclock off
depth 3

[engines]
smtbmc yices

[script]
read -formal -sv fm.v fr.v dpf_{i}.v
prep -top dpf

[files]
fm.v
fr.v
dpf_{i}.v
""")
    names.append(str(i))
open(os.path.join(out, "liste.txt"), "w").write("\n".join(names) + "\n")
print("modes :", len(names))
