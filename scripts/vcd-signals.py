#!/usr/bin/env python3
"""Affiche, pas par pas, la valeur de signaux nommés d'une trace VCD (SymbiYosys).

Usage : vcd-signals.py trace.vcd nom [nom ...]     (nom : fin du nom hiérarchique, ex. t6_g2)
"""
import re
import sys

vcd = open(sys.argv[1], encoding="utf-8", errors="replace").read().splitlines()
want = sys.argv[2:]
ids = {}      # code -> nom
scope = []
for ln in vcd:
    if ln.startswith("$scope"):
        scope.append(ln.split()[2])
    elif ln.startswith("$upscope"):
        scope.pop()
    elif ln.startswith("$var"):
        p = ln.split()
        full = ".".join(scope + [p[4]])
        for w in want:
            if p[4] == w and (len(scope) == 1 or True):
                ids.setdefault(p[3], []).append((w, full))
vals = {}
steps = []
cur = {}
t = None
for ln in vcd:
    if ln.startswith("#"):
        if t is not None:
            steps.append((t, dict(cur)))
        t = int(ln[1:])
    elif ln and ln[0] in "01xz" and ln[1:] in ids:
        for w, f in ids[ln[1:]]:
            cur[w] = ln[0]
    elif ln.startswith("b"):
        v, code = ln[1:].split()
        if code in ids:
            for w, f in ids[code]:
                cur[w] = v
if t is not None:
    steps.append((t, dict(cur)))
for i, (t, d) in enumerate(steps):
    print("pas %d : " % i + "  ".join("%s=%s" % (w, (hex(int(d[w], 2)) if re.fullmatch(r"[01]+", d.get(w, "x")) and len(d[w]) > 1 else d.get(w, "?"))) for w in want))
