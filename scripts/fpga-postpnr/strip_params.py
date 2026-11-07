#!/usr/bin/env python3
"""Retire des instances de routed.v les paramètres que le modèle de cells_sim.v ne déclare pas, et les compte.

Usage : strip_params.py routed.v routed_clean.v modèle1.v [modèle2.v ...]
Sortie standard : (type, paramètre, valeur) -> nombre d'occurrences retirées.
"""
import re
import sys
from collections import Counter

src, dst = sys.argv[1:3]
cells_files = sys.argv[3:]
decl = {}
cur = None
def _lines():
    for f in cells_files:
        yield from open(f, encoding="utf-8")
for line in _lines():
    m = re.match(r"\s*module\s+(\w+)", line)
    if m:
        cur = m.group(1)
        decl.setdefault(cur, set())
        continue
    m = re.match(r"\s*parameter\s+(?:\[[^\]]*\]\s*)?(?:\w+\s+)?(\w+)\s*=", line)
    if m and cur:
        decl[cur].add(m.group(1))
    if re.match(r"\s*endmodule", line):
        cur = None

decl['TRELLIS_IO'] = {'DIR'}   # modèle remplacé par io_model.v (TRELLIS_IO_IN / TRELLIS_IO_OUT)
removed = Counter()
out = []
inst = None   # type de l'instance en cours si on est dans sa liste de paramètres
for line in open(src, encoding="utf-8"):
    m = re.match(r"\s*(\w+)\s+#\($", line)
    if m and m.group(1) in decl:
        inst = m.group(1)
        out.append(line)
        continue
    if inst is not None:
        m = re.match(r"\s*\.(\w+)\((.*?)\),?\s*$", line)
        if m:
            name, val = m.group(1), m.group(2)
            if name not in decl[inst]:
                removed[(inst, name, val)] += 1
                continue
        if re.match(r"\s*\)\s+\S+\s+\($", line):
            inst = None
    out.append(line)

# virgule finale : une liste de paramètres ne doit pas finir par une virgule ni garder une virgule orpheline
text = "".join(out)
text = re.sub(r",(\s*\)\s+\S+\s+\()", r"\1", text)
open(dst, "w", encoding="utf-8").write(text)
for (t, n, v), c in sorted(removed.items()):
    print(f"{t}.{n}({v}) : {c}")
