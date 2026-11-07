#!/usr/bin/env python3
"""Deux corrections du TRELLIS_COMB de la netlist de nextpnr pour le modèle de Yosys 0.33.

1. IS_Z1 = 1 pour les cellules qui utilisent FXA/FXB (multiplexeur L6MUX21 de la LUT d'indice 1) : le modèle choisit entre PFUMX
   (IS_Z1 = 0 : OFX = mux(F1, F, M)) et L6MUX21 (IS_Z1 = 1 : OFX = mux(FXA, FXB, M)) d'après ce paramètre ; nextpnr ne l'écrit pas
   (0 occurrence) alors que 6 355 cellules ont FXA et FXB connectés.
2. Les entrées A, B, C, D non connectées valent 1 dans le silicium : nextpnr déconnecte les entrées de LUT constantes et réécrit
   INITVAL comme si elles valaient 1 (preuve, relevée par la session « Projet et T3 » : les CCU2C de Yosys à INIT0 = 96aa avec
   C0 = 0, D0 = 1 deviennent 66aa dans la netlist routée, ceux à C0 = D0 = 1 restent 96aa ; 66aa = 96aa pris pour C = D = 1).
   Ces entrées sont donc liées explicitement à 1.

Usage : fix_z1.py routed_clean.v routed_z1.v
"""
import re
import sys

src, dst = sys.argv[1:3]
text = open(src, encoding="utf-8").read()
stats = {"z1": 0, "ties": 0}
NL = chr(10)


def fix(m):
    params, name, ports = m.group("params"), m.group("name"), m.group("ports")
    miss = [p for p in "ABCD" if not re.search(r"[.]" + p + r"[(]", ports)]
    stats["ties"] += len(miss)
    if miss:
        ports = ports.rstrip() + "".join("," + NL + "    ." + p + "(1'b1)" for p in miss) + NL + "  "
    z1 = re.search(r"[.]FXA[(]", ports) is not None
    if not miss and not z1:
        return m.group(0)
    if z1:
        stats["z1"] += 1
        plist = "" if params is None else params.rstrip() + "," + NL + "    "
        head = "TRELLIS_COMB #(" + plist + ".IS_Z1(1'b1)" + NL + "  )"
    else:
        head = "TRELLIS_COMB" + ("" if params is None else " #(" + params + ")")
    return head + " " + name + " (" + ports + ");"


pat = re.compile(r"TRELLIS_COMB(?:\s+#\((?P<params>.*?)\))?\s+(?P<name>\S+)\s+\((?P<ports>.*?)\);", re.S)
text2 = pat.sub(fix, text)
open(dst, "w", encoding="utf-8").write(text2)
print("TRELLIS_COMB avec IS_Z1 :", stats["z1"], "; entrées A..D non connectées liées à 1 :", stats["ties"])
