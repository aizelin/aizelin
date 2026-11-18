#!/usr/bin/env python3
"""Ordre de compilation de la boucle de scripts/t8-validate.sh, déduit des imports
(Require [Import|Export] ... / From t8 Require ..., noms qualifiés t8.X compris).
  t8-order.py          vérifie : sort 1 si une dépendance est compilée après son importateur
  t8-order.py --fix    réécrit la liste dans t8-validate.sh (tri topologique stable)
"""
import os, re, sys

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
path = os.path.join(root, "scripts", "t8-validate.sh")
bridge = os.path.join(root, "proofs", "compcert-bridge")
lines = open(path, encoding="utf-8").read().split("\n")
idx = next(i for i, l in enumerate(lines) if l.lstrip().startswith("for f in T8ProdInv"))
m = re.search(r"for f in (.*?); do", lines[idx])
names = m.group(1).split()
IMP = re.compile(r"(?:Require\s+(?:Import|Export)?|From\s+t8\s+Require\s+(?:Import|Export)?)\s+((?:[^.]|\.(?=\S))*?)\.(?=\s|$)")
deps = {}
for n in names:
    f = os.path.join(bridge, n + ".v")
    if not os.path.exists(f):
        print("absent:", n); sys.exit(1)
    t = open(f, encoding="utf-8").read()
    deps[n] = {w.replace("t8.", "") for mm in IMP.finditer(t) for w in mm.group(1).split()} & set(names) - {n}
bad = [(n, w) for i, n in enumerate(names) for w in deps[n] if names.index(w) > i]
if "--fix" in sys.argv:
    out, done = [], set()
    def visit(n):
        if n in done: return
        done.add(n)
        for w in sorted(deps[n], key=names.index): visit(w)
        out.append(n)
    for n in names: visit(n)
    lines[idx] = lines[idx].replace(m.group(1), " ".join(out))
    open(path, "w", encoding="utf-8", newline="\n").write("\n".join(lines))
    print(len(out), "fichiers, ordre réécrit")
else:
    for n, w in bad: print("ORDRE", n, "avant", w)
    print(len(names), "fichiers,", len(bad), "violations")
    sys.exit(1 if bad else 0)
