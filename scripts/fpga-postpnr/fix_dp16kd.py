#!/usr/bin/env python3
"""Rend explicites, dans la netlist placée-routée, les valeurs des broches de commande des blocs RAM DP16KD.

Dans la netlist de nextpnr, une broche de commande constante n'est pas connectée ; sa valeur est portée par le paramètre
<BROCHE>MUX de l'instance :
  - "0"  -> la broche vaut 0 ; "1" -> la broche vaut 1 ;
  - "INV" -> la broche vaut l'inverse de ce qui l'alimente (non connectée : l'entrée non pilotée du silicium vaut 1, d'où 0) ;
  - le nom de la broche (valeur par défaut) -> la broche vaut ce qui l'alimente (non connectée : 1).
Le modèle de simulation de Yosys ne lit pas ces paramètres (sauf CLKAMUX/CLKBMUX) et lit les broches telles quelles : une broche non
connectée y vaut 0 (CEA/OCEA désactivées : le port A ne lit ni n'écrit).  Ce script ajoute les connexions explicites.
Hypothèse non vérifiée contre le silicium : une entrée non pilotée vaut 1 (convention de Project Trellis/nextpnr pour ces broches).

Usage : fix_dp16kd.py routed.v routed_fix.v
"""
import re
import sys
from collections import Counter

src, dst = sys.argv[1:3]
text = open(src, encoding="utf-8").read()

PINS = (["CEA", "CEB", "OCEA", "OCEB", "WEA", "WEB", "RSTA", "RSTB"]
        + [f"CS{p}{i}" for p in "AB" for i in range(3)]
        + [f"AD{p}{i}" for p in "AB" for i in range(14)]
        + [f"DI{p}{i}" for p in "AB" for i in range(18)])
stats = Counter()
pat = re.compile(r"(DP16KD #\()(.*?)(\)\s+\S+\s+\()(.*?)(\);)", re.S)


def fix(m):
    head, params, mid, ports, tail = m.groups()
    mux = dict(re.findall(r"\.(\w+MUX)\(\"(\w+)\"\)", params))
    conn = {}
    order = []
    for pin, net in re.findall(r"\.(\w+)\(([^()]*)\)", ports):
        conn[pin] = net.strip()
        order.append(pin)
    new = dict(conn)
    for pin in PINS:
        kind = mux.get(pin + "MUX", pin)
        net = conn.get(pin)
        if kind == "0":
            val = "1'b0"
        elif kind == "1":
            val = "1'b1"
        elif kind == "INV":
            val = "1'b0" if net is None else f"~({net} )"
        else:
            val = "1'b1" if net is None else None
        if val is not None:
            if net is None or True:
                new[pin] = val
                stats[(pin if pin[:2] in ("CE", "OC", "WE", "RS", "CS") else pin[:2], kind, "connectée" if net else "libre")] += 1
    out = []
    for pin in order:
        out.append(f"    .{pin}({new[pin]} )" if pin in new and new[pin] != conn[pin] else f"    .{pin}({conn[pin]} )")
    for pin in PINS:
        if pin not in conn and pin in new:
            out.append(f"    .{pin}({new[pin]} )")
    return head + params + mid + "\n" + ",\n".join(out) + "\n  " + tail


text2, n = pat.subn(fix, text)
open(dst, "w", encoding="utf-8").write(text2)
print(f"DP16KD traités : {n}")
for k, v in sorted(stats.items()):
    print(k, v)
