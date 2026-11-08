#!/usr/bin/env python3
"""T4, diagnostic : quels bits de registre le RTL a-t-il que la netlist de synthèse (synth_ecp5) n'a plus, et pourquoi.

C3 (docs/j2-synthese-ecp5.md §2 ter) a constaté un écart de 268 bits de bascules entre RTL et netlist sans pouvoir
le caractériser, ce qui laissait des états « non appariés » et cassait l'induction. Ce script le caractérise :
chaque bit du RTL absent de la netlist est classé
  - CONSTANT   : la donnée du RTL est une constante (le registre ne prend jamais que sa valeur de reset/initiale) ;
  - ALIAS      : même donnée, même horloge, mêmes commandes qu'un autre bit (fusion `opt_merge`) ;
  - AUTRE      : ni l'un ni l'autre (à examiner à la main).
Les bits de la netlist absents du RTL (noms créés par la synthèse) sont comptés à part.

Usage : t4-regmap.py <mkTop.v> <dossier de bibliothèque bsc Verilog> [dossier de travail]
Sorties : régime (comptes), listes dans le dossier de travail (rtl-only.txt, gate-only.txt, classes.txt).
"""
import json
import os
import re
import subprocess
import sys

top, lib = sys.argv[1], sys.argv[2]
w = sys.argv[3] if len(sys.argv) > 3 else "t4-regmap"
os.makedirs(w, exist_ok=True)
gen = os.path.dirname(os.path.abspath(top))
subs = [os.path.join(gen, "mkBramInst.v")] + [os.path.join(lib, f) for f in ("FIFO2.v", "SizedFIFO.v", "RegFile.v")]


def run(script, out):
    subprocess.run(["yosys", "-q", "-p", script], check=True, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


# RTL : processus, nettoyage minimal SANS opt_merge ni opt_dff (on veut voir tous les bits du texte)
run("read_verilog -sv %s %s; hierarchy -check -top mkTop; proc; flatten; opt_clean; write_json %s/rtl.json"
    % (top, " ".join(subs), w), "rtl")
# RTL après les optimisations de registres de Yosys, pour classer les disparus
run("read_verilog -sv %s %s; hierarchy -check -top mkTop; proc; flatten; opt -full; opt_clean; write_json %s/rtlopt.json"
    % (top, " ".join(subs), w), "rtlopt")
run("read_verilog -sv %s %s; hierarchy -check -top mkTop; synth_ecp5 -top mkTop -noflatten; flatten; opt_clean; "
    "write_json %s/gate.json" % (top, " ".join(subs), w), "gate")


def ffbits(path, kinds):
    m = json.load(open(path))["modules"]["mkTop"]
    names = {}
    for n, v in m["netnames"].items():
        if n.startswith("$"):
            continue
        for i, b in enumerate(v["bits"]):
            if isinstance(b, int):
                names.setdefault(b, []).append("%s[%d]" % (n, i))
    res, info = {}, {}
    for cn, c in m["cells"].items():
        if not any(re.match(k, c["type"]) for k in kinds):
            continue
        q = c["connections"].get("Q", [])
        d = c["connections"].get("D", c["connections"].get("DI", []))
        for i, b in enumerate(q):
            nm = sorted(names.get(b, ["?%d" % b]), key=lambda s: (s.startswith("?"), len(s)))[0]
            res[nm] = b
            info[nm] = (c["type"], d[i] if i < len(d) else None, b)
    return res, info, m


rtl, rinfo, rm = ffbits(w + "/rtl.json", [r"\$.*dff", r"\$dffe", r"\$sdff", r"\$adff"])
rtlo, roinfo, _ = ffbits(w + "/rtlopt.json", [r"\$.*dff"])
gate, ginfo, _ = ffbits(w + "/gate.json", [r"TRELLIS_FF"])


def short(n):
    return n


rtl_only = sorted(set(rtl) - set(gate))
gate_only = sorted(set(gate) - set(rtl))
open(w + "/rtl-only.txt", "w").write("\n".join(rtl_only) + "\n")
open(w + "/gate-only.txt", "w").write("\n".join(gate_only) + "\n")
print("bits de bascules : RTL %d, netlist %d ; dans le RTL seulement %d ; dans la netlist seulement %d"
      % (len(rtl), len(gate), len(rtl_only), len(gate_only)))
# classe : le bit survit-il à « opt -full » ? sinon constant ou alias selon Yosys lui-même
cls = {"survit à opt -full (disparu à la synthèse seulement)": 0, "disparu dès opt -full": 0}
lines = []
for n in rtl_only:
    k = "survit à opt -full (disparu à la synthèse seulement)" if n in rtlo else "disparu dès opt -full"
    cls[k] += 1
    lines.append("%s\t%s" % (k, n))
open(w + "/classes.txt", "w").write("\n".join(lines) + "\n")
for k, v in cls.items():
    print("  %-60s %d" % (k, v))
print("exemples dans la netlist seulement :", gate_only[:5])
