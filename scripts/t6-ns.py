#!/usr/bin/env python3
"""T6 : fonction d'état suivant du module mkG compilé par bsc depuis le Bluespec imprimé par Kami.

Usage : t6-ns.py mkG.v mkG_ns.v

Le Verilog de bsc a une forme régulière : des registres `reg X`, des fils `X$D_IN` et `X$EN`, et un unique bloc
`always@(posedge CLK)` (remise à zéro synchrone, puis `if (X$EN) X <= X$D_IN`). On en tire le module `mkG_ns`
(logique combinatoire identique, mot pour mot) :
  - chaque registre X devient l'entrée `s_X` (état courant) ; sa valeur suivante `X$EN ? X$D_IN : X` sort en `n_X` ;
  - sa valeur de remise à zéro sort en `i_X` ;
  - le reste du fichier (méthodes, gardes, sorties) est inchangé : c'est la sortie de bsc.
Le miter (verif/formal/t6_link_props.v) enchaîne plusieurs copies de `mkG_ns` pour décrire un cycle du matériel
comme une suite de pas de Kami.
"""
import re
import sys

src, dst = sys.argv[1], sys.argv[2]
v = open(src, encoding="utf-8").read()
cut = v.index("  always@(posedge CLK)")
body, tail = v[:cut], v[cut:]

# registres et valeurs de remise à zéro, d'après le bloc de reset
reset_blk = tail[: tail.index("else")]
resets = re.findall(r"(\w+) <= `BSV_ASSIGNMENT_DELAY (\d+)'d(\d+);", reset_blk)
assert resets, "bloc de reset introuvable"
regs = {}
for name, w, val in resets:
    m = re.search(r"^  reg (\[(\d+) : 0\] )?%s;$" % re.escape(name), body, re.M)
    assert m, name
    assert (int(m.group(2)) + 1 if m.group(2) else 1) == int(w), (name, w)
    regs[name] = (int(w), int(val), m)

# vérifie que chaque registre a ses fils $D_IN et $EN, et que le bloc d'écriture n'a pas d'autre forme
for name in regs:
    assert re.search(r"if \(%s\$EN\)" % re.escape(name), tail), name
    assert ("%s$D_IN" % name) in body and ("%s$EN" % name) in body, name

for name, (w, val, m) in regs.items():
    dec = "[%d:0] " % (w - 1) if w > 1 else ""
    body = body.replace(m.group(0), "  wire %s%s = s_%s;" % (dec, name, name))

ports = []
decls = []
assigns = []
for name, (w, val, m) in regs.items():
    dec = "[%d:0] " % (w - 1) if w > 1 else ""
    ports += ["s_" + name, "n_" + name, "i_" + name]
    decls += ["  input %ss_%s;" % (dec, name), "  output %sn_%s;" % (dec, name), "  output %si_%s;" % (dec, name)]
    assigns += ["  assign n_%s = %s$EN ? %s$D_IN : %s;" % (name, name, name, name),
                "  assign i_%s = %d'd%d;" % (name, w, val)]

hdr = re.search(r"^module mkG\((.*?)\);", body, re.S | re.M)
assert hdr
body = body.replace(hdr.group(0), "module mkG_ns(%s,\n  %s);\n%s" % (hdr.group(1), ", ".join(ports), "\n".join(decls)), 1)
out = "`default_nettype none\n" + body + "\n" + "\n".join(assigns) + "\nendmodule\n"
open(dst, "w", encoding="utf-8", newline="\n").write(out)
print("%s : %d registres d'état, %d octets" % (dst, len(regs), len(out)))
