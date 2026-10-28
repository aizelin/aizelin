#!/usr/bin/env python3
"""Aizelin Lab : confronte une trace de programme nu (instructions retirées par le Verilog, scripts/lab-prog.sh) au
modèle officiel Sail exécutant le même ELF, instruction par instruction (docs/spec-sail.md).

Usage : scripts/sail-lab.py TRACE ELF SAIL CONFIG
  TRACE : trace du Lab d'un programme nu (avec l'étiquette « fin », boucle de fin) ; ELF : le programme lié à 0
  (scripts/lab-prog.sh le laisse dans OUT/<nom>/prog.elf) ; SAIL : sail_riscv_sim ; CONFIG : configuration du cœur
  (scripts/sail-config.py).  Sortie 0 si aucune divergence.

Sail s'arrête à l'arrivée sur « fin » ; les retraits de la trace sont pris jusqu'au premier retrait à cette adresse.
Les deux suites sont alignées une instruction par pas (une instruction qui lève un trap compte comme un pas, dans les
deux) ; on compare à chaque pas l'adresse de l'instruction, et le banc de registres complet après le pas (pour la
trace, la valeur écrite lue dans le banc de registres du Verilog).  Les caractères émis sont des rangements de
registres : ils sont couverts par les registres et par les adresses.
"""
import re
import subprocess
import sys

trace, elf, sail, cfg = sys.argv[1:5]
fin, R = None, []
for ln in open(trace, encoding="utf-8"):
    if ln.startswith("# label ") and ln.split()[3] == "fin":
        fin = int(ln.split()[2], 16)
    elif ln.startswith("R "):
        f = ln.split()
        R.append({"pc": int(f[3], 16), "inst": int(f[4], 16), "rd": None if f[5] == "-" else int(f[5]),
                  "val": None if f[5] == "-" else int(f[6], 16)})
if fin is None:
    sys.exit("pas d'étiquette « fin » dans %s" % trace)
end = next((k for k, r in enumerate(R) if r["pc"] == fin), None)
if end is None:
    sys.exit("la trace n'atteint pas « fin » (0x%x) : allonger la simulation" % fin)
R = R[:end]

out = subprocess.run([sail, "--config", cfg, "--stop-at-pc", hex(fin), "--inst-limit", str(len(R) + 10000),
                      "--trace-instr", "--trace-reg", "--trace-exception", elf], capture_output=True, text=True).stdout
S = []
for line in out.splitlines():
    m = re.match(r"\[\d+\] \[(\w)\]: 0x([0-9A-Fa-f]+) \(0x([0-9A-Fa-f]+)\) (.*)", line)
    if m:
        S.append({"pc": int(m.group(2), 16), "inst": int(m.group(3), 16), "asm": m.group(4).strip(), "w": {}, "extra": []})
        continue
    m = re.match(r"x(\d+) <- 0x([0-9A-Fa-f]+)", line)
    if m and S:
        S[-1]["w"][int(m.group(1))] = int(m.group(2), 16)
    elif S and line.strip():
        S[-1]["extra"].append(line.strip())

sregs, hregs, traps = [0] * 32, [0] * 32, 0
for k in range(min(len(S), len(R))):
    for i, v in S[k]["w"].items():
        if i:
            sregs[i] = v
    if R[k]["rd"]:
        hregs[R[k]["rd"]] = R[k]["val"]
    traps += any("exc" in x or "trap" in x.lower() for x in S[k]["extra"])
    if S[k]["pc"] != R[k]["pc"] or sregs != hregs:
        print("première divergence au pas %d : Sail pc %08x %s, Verilog pc %08x inst %08x ; registres différents "
              "(Sail, Verilog) : %s" % (k, S[k]["pc"], S[k]["asm"], R[k]["pc"], R[k]["inst"],
                                        {i: (hex(sregs[i]), hex(hregs[i])) for i in range(32) if sregs[i] != hregs[i]}))
        for x in S[k]["extra"]:
            print("  Sail : " + x)
        sys.exit(1)
if len(S) != len(R):
    print("longueurs différentes : Sail %d pas, Verilog %d retraits avant « fin »" % (len(S), len(R)))
    sys.exit(1)
print("%s : %d instructions identiques à Sail (adresses et bancs de registres), dont %d traps" %
      (trace.split("/")[-1], len(R), traps))
# SAIL_STAMP=1 (scripts/lab-serve.py) : ligne d'en-tête « # sail … » proposée, affichée par Aizelin Lab
import os
if os.environ.get("SAIL_STAMP") == "1":
    print("STAMP Trace confrontée au modèle officiel Sail (sail-riscv, scripts/sail-lab.py) : %s instructions "
          "identiques jusqu'à la boucle de fin (adresses et bancs de registres)%s, aucun écart." %
          (format(len(R), ",").replace(",", " "), ", dont %d traps" % traps if traps else ""))
