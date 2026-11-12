#!/usr/bin/env python3
"""T4, blocs de l'ECP5 : fabrique les bancs qui comparent le modèle de simulation du dépôt (DP16KD de cells_sim.v complété
par scripts/mk-dp16kd-sim.py, MULT18X18D de eqy/mult18x18d-model.v) au modèle de référence écrit ici (verif/t4/ref_blocs.v).

Un banc par mode : les paramètres et la nature (0, 1, signal) de chaque broche de commande viennent de
scripts/t4-blocs-modes.py (modes de la netlist) ; en plus, un balayage de tous les modes que le modèle prétend couvrir
(largeurs 1, 2, 4, 9, 18 ; trois modes d'écriture ; remise à zéro synchrone et asynchrone ; horloge inversée) avec
remise à zéro constante à 0. Chaque banc pilote les deux modèles avec les mêmes entrées (contenu initial aléatoire
compris), compare les sorties à chaque cycle puis relit toute la mémoire.

Usage : t4-blocs-gen.py <modes.json> <dossier de sortie> [cycles]
Écrit <dossier>/tb_<nom>.v (module tb_<nom>) et <dossier>/liste.txt (un nom par ligne, préfixe dp_ ou mul_).
"""
import json
import os
import random
import sys

modes = json.load(open(sys.argv[1]))
out = sys.argv[2]
cycles = int(sys.argv[3]) if len(sys.argv) > 3 else 200000
os.makedirs(out, exist_ok=True)
rnd = random.Random(20261112)
SH = {1: 0, 2: 1, 4: 2, 9: 3, 18: 4}


def conn(prefix, ports, sig):
    """liste de connexions scalaires d'un port vectoriel"""
    return ",\n    ".join(".%s%d(%s[%d])" % (prefix, i, sig, i) for i in range(ports))


def dp_tb(name, par, pins):
    wa, wb = par["DATA_WIDTH_A"], par["DATA_WIDTH_B"]
    inits = {"INITVAL_%02X" % i: "320'h%080x" % rnd.getrandbits(320) for i in range(64)}
    pm = {"DATA_WIDTH_A": wa, "DATA_WIDTH_B": wb, "RESETMODE": '"%s"' % par["RESETMODE"],
          "WRITEMODE_A": '"%s"' % par["WRITEMODE_A"], "WRITEMODE_B": '"%s"' % par["WRITEMODE_B"],
          "CLKAMUX": '"%s"' % par["CLKAMUX"], "CLKBMUX": '"%s"' % par["CLKBMUX"]}
    pm_m = dict(pm, REGMODE_A='"NOREG"', REGMODE_B='"NOREG"', CSDECODE_A='"0b000"', CSDECODE_B='"0b000"', GSR='"DISABLED"')
    pm_m.update(inits)
    pm_r = dict(pm)
    pm_r.update(inits)
    fmt = lambda d: ",\n    ".join(".%s(%s)" % kv for kv in d.items())
    cls = lambda p: pins[p]
    ctl = {"CEA": "ceA", "WEA": "weA", "RSTA": "rstA", "CEB": "ceB", "WEB": "weB", "RSTB": "rstB"}
    # nature des broches (0, 1, signal s)
    def drive(pin, sigexpr):
        c = cls(pin)
        return "1'b0" if c == "0" else "1'b1" if c == "1" else sigexpr
    both = cls("CEA") != "0" and cls("CEB") != "0" and wa == wb
    scanp = "A" if cls("CEA") != "0" else "B"
    w = wa if scanp == "A" else wb
    depth = 1 << (14 - SH[w])
    mA = (1 << wa) - 1
    mB = (1 << wb) - 1
    sh = SH[wb]
    ev = "posedge" if par["CLKAMUX"] == "INV" else "negedge"   # on pilote à l'autre front que celui des blocs
    t = f"""// banc engendré par scripts/t4-blocs-gen.py ; mode {name}
`timescale 1ns/1ps
module tb_{name};
  reg clk = 0; always #1 clk = ~clk;
  reg ceA, weA, rstA, ceB, weB, rstB;
  reg [13:0] adA, adB;
  reg [17:0] diA, diB;
  wire [17:0] doaM, dobM, doaR, dobR;
  DP16KD #(
    {fmt(pm_m)}
  ) m (
    .CLKA(clk), .CEA(ceA), .OCEA(1'b1), .WEA(weA), .RSTA(rstA), .CSA2(1'b0), .CSA1(1'b0), .CSA0(1'b0),
    {conn("ADA", 14, "adA")},
    {conn("DIA", 18, "diA")},
    {conn("DOA", 18, "doaM")},
    .CLKB(clk), .CEB(ceB), .OCEB(1'b1), .WEB(weB), .RSTB(rstB), .CSB2(1'b0), .CSB1(1'b0), .CSB0(1'b0),
    {conn("ADB", 14, "adB")},
    {conn("DIB", 18, "diB")},
    {conn("DOB", 18, "dobM")}
  );
  DP16KD_REF #(
    {fmt(pm_r)}
  ) r (
    .CLKA(clk), .CEA(ceA), .WEA(weA), .RSTA(rstA), .ADA(adA), .DIA(diA), .DOA(doaR),
    .CLKB(clk), .CEB(ceB), .WEB(weB), .RSTB(rstB), .ADB(adB), .DIB(diB), .DOB(dobR)
  );
  integer n, errs = 0, a, nw = 0, nr = 0;
  reg phase2;
  function [13:0] newad; input [31:0] x; input integer sel;
    begin
      newad = (x[16]) ? (x[13:0] & 14'h003f) : x[13:0];
    end
  endfunction
  task check; input integer cyc;
    begin
      if ((doaM & 18'h{mA:x}) !== (doaR & 18'h{mA:x}) || (dobM & 18'h{mB:x}) !== (dobR & 18'h{mB:x})) begin
        errs = errs + 1;
        if (errs <= 5) $display("ECART {name} cycle %0d : A %h/%h B %h/%h (modele du depot / reference)", cyc, doaM, doaR, dobM, dobR);
      end
    end
  endtask
  initial begin
    ceA = 0; weA = 0; rstA = 0; ceB = 0; weB = 0; rstB = 0; adA = 0; adB = 0; diA = 0; diB = 0;
    for (n = 0; n < {cycles}; n = n + 1) begin
      @({ev} clk);
      check(n);
      phase2 = (n >= {cycles // 2});
      ceA = {drive("CEA", "($urandom % 5 != 0)")};
      weA = {drive("WEA", "($urandom % 2)")};
      rstA = {drive("RSTA", "($urandom % 8 == 0)")};
      ceB = {drive("CEB", "($urandom % 5 != 0)")};
      weB = {drive("WEB", "($urandom % 2)")};
      rstB = {drive("RSTB", "($urandom % 8 == 0)")};
      adA = newad($urandom, 0);
      adB = newad($urandom, 1);
      if ({int(both)}) begin
        if (!phase2) begin adA[13] = 0; adB[13] = 1; end            // moitiés disjointes
        else if ((adA >> {sh}) == (adB >> {sh})) adB = adB ^ (14'd1 << {sh});   // mêmes mots interdits (collision)
      end
      adA[0] = {drive("ADA0", "adA[0]")}; adA[1] = {drive("ADA1", "adA[1]")};
      adB[0] = {drive("ADB0", "adB[0]")}; adB[1] = {drive("ADB1", "adB[1]")};
      diA = $urandom; diB = $urandom;
      if (weA && ceA) nw = nw + 1;
    end
    // relecture de toute la mémoire par le port {scanp}
    for (a = 0; a < {depth}; a = a + 1) begin
      @({ev} clk);
      check(-1);
      ceA = {1 if scanp == "A" else 0}; ceB = {1 if scanp == "B" else 0}; weA = 0; weB = 0; rstA = 0; rstB = 0;
      adA = a << {SH[wa]}; adB = a << {SH[wb]};
      if ("{scanp}" == "A") adB = 0; else adA = 0;
    end
    @({ev} clk); check(-1); @({ev} clk); check(-1);
    $display("{name} : %0d cycles, %0d ecritures, relecture de {depth} mots, %0d ecarts", {cycles}, nw, errs);
    if (errs == 0) $display("PASS"); else $display("FAIL");
    $finish;
  end
endmodule
"""
    return t


def mul_tb(name, sa, sb):
    a = lambda s: ",\n    ".join(".%s%d(%s[%d])" % (s[0], i, s[1], i) for i in range(18))
    pins = ",\n    ".join(["%s" % a(("A", "a")), "%s" % a(("B", "b")),
                           ",\n    ".join(".C%d(1'b0)" % i for i in range(18)),
                           ".SIGNEDA(%d'b%d), .SIGNEDB(%d'b%d), .SOURCEA(1'b0), .SOURCEB(1'b0)" % (1, sa, 1, sb),
                           ",\n    ".join(".P%d(pm[%d])" % (i, i) for i in range(36))])
    return f"""// banc engendré par scripts/t4-blocs-gen.py ; multiplieur {name}
module tb_{name};
  reg [17:0] a, b;
  wire [35:0] pm, pr;
  MULT18X18D m(
    {pins}
  );
  MULT18X18D_REF r(.A(a), .B(b), .SIGNEDA(1'b{sa}), .SIGNEDB(1'b{sb}), .P(pr));
  integer n, errs = 0;
  reg [17:0] corner [0:11];
  initial begin
    corner[0] = 18'h00000; corner[1] = 18'h00001; corner[2] = 18'h3ffff; corner[3] = 18'h20000; corner[4] = 18'h1ffff;
    corner[5] = 18'h2aaaa; corner[6] = 18'h15555; corner[7] = 18'h3fffe; corner[8] = 18'h20001; corner[9] = 18'h00002;
    corner[10] = 18'h10000; corner[11] = 18'h30000;
    for (n = 0; n < 144 + {cycles}; n = n + 1) begin
      if (n < 144) begin a = corner[n / 12]; b = corner[n % 12]; end
      else begin a = $urandom; b = $urandom; end
      #1;
      if (pm !== pr) begin
        errs = errs + 1;
        if (errs <= 5) $display("ECART {name} : %h * %h = %h / %h (modele du depot / reference)", a, b, pm, pr);
      end
    end
    $display("{name} : %0d produits, %0d ecarts", 144 + {cycles}, errs);
    if (errs == 0) $display("PASS"); else $display("FAIL");
    $finish;
  end
endmodule
"""


names = []
# 1. modes de la netlist
for i, d in enumerate(modes["DP16KD"]):
    nm = "dp_netlist%d" % i
    open(os.path.join(out, "tb_%s.v" % nm), "w").write(dp_tb(nm, d["par"], d["pins"]))
    names.append(nm)
for i, d in enumerate(modes["MULT18X18D"]):
    nm = "mul_netlist%d" % i
    sa = 1 if d["pins"]["SIGNEDA"] == "1" else 0
    sb = 1 if d["pins"]["SIGNEDB"] == "1" else 0
    open(os.path.join(out, "tb_%s.v" % nm), "w").write(mul_tb(nm, sa, sb))
    names.append(nm)
# 2. balayage du domaine couvert (remise à zéro constante à 0 : la remise à zéro synchrone n'est pas utilisée)
for w in (1, 2, 4, 9, 18):
    for wm in ("NORMAL", "WRITETHROUGH", "READBEFOREWRITE"):
        for rm in ("SYNC", "ASYNC"):
            inv = rm == "SYNC"
            par = {"DATA_WIDTH_A": w, "DATA_WIDTH_B": w, "RESETMODE": rm, "WRITEMODE_A": wm, "WRITEMODE_B": wm,
                   "CLKAMUX": "INV" if inv else "CLKA", "CLKBMUX": "INV" if inv else "CLKB"}
            pins = {p: "s" for p in ("CEA", "CEB", "WEA", "WEB", "ADA0", "ADA1", "ADB0", "ADB1")}
            pins.update({"RSTA": "0", "RSTB": "0"})
            nm = "dp_sweep_w%d_%s_%s" % (w, wm[:5].lower(), rm.lower())
            open(os.path.join(out, "tb_%s.v" % nm), "w").write(dp_tb(nm, par, pins))
            names.append(nm)
# 3. information (hors usage, ne fait pas échouer le script) : remise à zéro synchrone pilotée par un signal
par = {"DATA_WIDTH_A": 18, "DATA_WIDTH_B": 18, "RESETMODE": "SYNC", "WRITEMODE_A": "NORMAL", "WRITEMODE_B": "NORMAL",
       "CLKAMUX": "CLKA", "CLKBMUX": "CLKB"}
pins = {p: "s" for p in ("CEA", "CEB", "WEA", "WEB", "ADA0", "ADA1", "ADB0", "ADB1", "RSTA", "RSTB")}
open(os.path.join(out, "tb_info_dp_rstsync.v"), "w").write(dp_tb("info_dp_rstsync", par, pins))
names.append("info_dp_rstsync")
for sa in (0, 1):
    for sb in (0, 1):
        nm = "mul_sweep_s%d%d" % (sa, sb)
        open(os.path.join(out, "tb_%s.v" % nm), "w").write(mul_tb(nm, sa, sb))
        names.append(nm)
open(os.path.join(out, "liste.txt"), "w").write("\n".join(names) + "\n")
print("%d bancs engendrés dans %s" % (len(names), out))
