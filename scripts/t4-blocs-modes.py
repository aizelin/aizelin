#!/usr/bin/env python3
"""T4, blocs de l'ECP5 : liste les modes de DP16KD et de MULT18X18D réellement utilisés par une netlist de Yosys
(`synth_ecp5 -json`) et vérifie qu'ils tiennent dans le domaine que couvre la comparaison des modèles
(scripts/t4-blocs.sh : mêmes entrées dans le modèle de simulation et dans le modèle de référence écrit ici).

Un « mode » est le jeu des paramètres de l'instance et, pour chaque broche de commande ou d'adresse de poids faible,
sa nature : constante 0, constante 1, ou signal. Les broches de données et d'adresse hautes sont toujours des signaux
ou des constantes sans effet sur le mode.

Sortie : tableau lisible, et fichier JSON (argument 2) lu par scripts/t4-blocs.sh pour fabriquer les bancs.
Code de sortie 1 si un mode sort du domaine couvert.

Usage : t4-blocs-modes.py <netlist.json> [modes.json]
"""
import json
import os
import re
import shutil
import sys
from collections import Counter

# domaine couvert par la comparaison (les modes hors domaine font échouer le script)
DP_OK = {"REGMODE_A": {"NOREG"}, "REGMODE_B": {"NOREG"}, "CSDECODE_A": {"0b000"}, "CSDECODE_B": {"0b000"},
         "RESETMODE": {"SYNC", "ASYNC"}, "WRITEMODE_A": {"NORMAL", "WRITETHROUGH", "READBEFOREWRITE"},
         "WRITEMODE_B": {"NORMAL", "WRITETHROUGH", "READBEFOREWRITE"},
         "DATA_WIDTH_A": {1, 2, 4, 9, 18}, "DATA_WIDTH_B": {1, 2, 4, 9, 18},
         "CLKAMUX": {"CLKA", "INV"}, "CLKBMUX": {"CLKB", "INV"}}
MUL_OK = {"REG_INPUTA_CLK": {"NONE"}, "REG_INPUTB_CLK": {"NONE"}, "REG_PIPELINE_CLK": {"NONE"}, "REG_OUTPUT_CLK": {"NONE"},
          "SOURCEB_MODE": {"B_SHIFT", "B_PORT"},
          "MULT_BYPASS": {"DISABLED"}, "RESETMODE": {"SYNC", "ASYNC"}}


def val(v):
    """paramètre de netlist Yosys : chaîne de bits ('0101...') ou texte"""
    if isinstance(v, str) and v and set(v) <= {"0", "1"} and len(v) in (32,) :
        return int(v, 2)
    return v


def kind(bits):
    """nature d'une broche : 0, 1, x, s (signal), - (non connectée)"""
    out = []
    for b in bits:
        out.append("0" if b == "0" else "1" if b == "1" else "x" if b == "x" else "-" if b == "?" else "s")
    return "".join(out)


def defaults(datdir, module):
    """valeurs par défaut des paramètres textuels d'un bloc (techlibs/ecp5/cells_bb.v de Yosys) : une instance qui ne les
    écrit pas les prend"""
    t = open(os.path.join(datdir, "ecp5", "cells_bb.v")).read()
    m = re.search(r"module %s\b.*?endmodule" % module, t, re.S)
    return dict(re.findall(r'parameter\s*(?:\[[^\]]*\])?\s*(\w+)\s*=\s*"([^"]*)"\s*;', m.group(0)))


def main():
    m = json.load(open(sys.argv[1]))["modules"]
    top = m[next(k for k, v in m.items() if v.get("attributes", {}).get("top") in ("00000000000000000000000000000001", 1)
                  or k == "top")]
    datdir = os.environ.get("YOSYS_DATDIR") or os.path.join(os.path.dirname(os.path.realpath(shutil.which("yosys"))),
                                                           "..", "share", "yosys")
    DEF = defaults(datdir, "MULT18X18D")
    modes = {"DP16KD": Counter(), "MULT18X18D": Counter()}
    detail = {"DP16KD": {}, "MULT18X18D": {}}
    bad = []
    for cn, c in top["cells"].items():
        t = c["type"]
        if t not in modes:
            continue
        par = {k: val(v) for k, v in c["parameters"].items() if not k.startswith("INITVAL")}
        con = c["connections"]
        if t == "MULT18X18D":
            par = {**DEF, **par}
        if t == "DP16KD":
            pins = {}
            for p in ("CEA", "CEB", "OCEA", "OCEB", "WEA", "WEB", "RSTA", "RSTB", "CSA0", "CSA1", "CSA2", "CSB0", "CSB1", "CSB2",
                      "ADA0", "ADA1", "ADB0", "ADB1"):
                pins[p] = kind(con.get(p, ["?"]))
            for k, ok in DP_OK.items():
                if par.get(k) not in ok:
                    bad.append((cn, k, par.get(k)))
            for k in par:
                if k not in DP_OK and k not in ("GSR", "ASYNC_RESET_RELEASE"):
                    bad.append((cn, "paramètre inattendu " + k, par[k]))
            key = json.dumps({"par": par, "pins": pins}, sort_keys=True)
        else:
            pins = {p: kind(con.get(p, ["?"])) for p in ("SIGNEDA", "SIGNEDB", "SOURCEA", "SOURCEB", "CE0", "CE1", "CE2", "CE3",
                                                         "RST0", "RST1", "RST2", "RST3", "CLK0", "CLK1", "CLK2", "CLK3")}
            pins["C"] = kind(sum((con.get("C%d" % i, ["?"]) for i in range(18)), []))
            for k, ok in MUL_OK.items():
                if par.get(k) not in ok:
                    bad.append((cn, k, par.get(k)))
            # la sortie utilisée : P0..P35 (SIGNEDP, ROA, SROA... sont-ils lus ?)
            pins["sorties lues"] = " ".join(sorted(p for p in con if p[:2] in ("RO", "SR") or p == "SIGNEDP"
                                                   if any(isinstance(b, int) for b in con[p]))) or "P seul"
            # broches que le modèle suppose (eqy/mult18x18d-model.v et la référence : produit de A et B seul)
            for p in ("SOURCEA", "SOURCEB"):
                if pins[p] != "0":
                    bad.append((cn, "broche " + p + " (attendue : constante 0)", pins[p]))
            if pins["C"] != "0" * 18:
                bad.append((cn, "broches C (attendues : 18 constantes 0)", pins["C"]))
            if pins["sorties lues"] != "P seul":
                bad.append((cn, "sorties lues (attendu : P seul)", pins["sorties lues"]))
            key = json.dumps({"par": par, "pins": pins}, sort_keys=True)
        modes[t][key] += 1
        detail[t][key] = {"par": par, "pins": pins}
    res = {}
    for t in modes:
        print("== %s : %d bloc(s), %d mode(s) distinct(s)" % (t, sum(modes[t].values()), len(modes[t])))
        res[t] = []
        for key, n in modes[t].most_common():
            d = detail[t][key]
            print("  %3d x  paramètres %s" % (n, json.dumps(d["par"], sort_keys=True)))
            print("          broches    %s" % json.dumps(d["pins"], sort_keys=True))
            res[t].append({"n": n, **d})
    if len(sys.argv) > 2:
        json.dump(res, open(sys.argv[2], "w"), indent=1, sort_keys=True)
    if bad:
        for b in bad[:10]:
            print("HORS DOMAINE : %s %s = %s" % b)
        sys.exit(1)
    print("tous les modes sont dans le domaine couvert")


main()
