#!/usr/bin/env python3
"""Aizelin Lab : configuration réelle du FPGA, pour les niveaux « FPGA », « tuile » et « LUT » de la vue 3D.

Usage : lab-fpga.py SYSTEM.config SORTIE.js [NOTE]

Lit la configuration texte que nextpnr-ecp5 écrit avant ecppack (--textcfg, scripts/fpga-demo.sh ou
scripts/pnr-ecp5.sh) : une section « .tile RrCc:TYPE » par tuile utilisée.  Pour chaque tuile logique (PLC2) :
les quatre tranches A à D, leur mode (LOGIC : deux LUT4 ; CCU2 : additionneur à retenue ; DPRAM, RAMW : mémoire),
les tables de vérité de leurs deux LUT4 (mots SLICEx.K0.INIT et K1.INIT, 16 bits) et leurs bascules utilisées
(SLICEx.REG0, REG1).  Blocs RAM (EBRn.MODE DP16KD) et multiplieurs (MULT18_n) par tuile.

Écrit SORTIE.js : « const FPGA_DATA = {...} », lu par lab/vue3d.js.  Les tuiles logiques sont codées
« r,c,modes,inits,ff » : modes = une lettre par tranche (L logique, C retenue, D mémoire double port, W écriture
de RAM, - inutilisée), inits = 8 tables de 4 chiffres hexadécimaux (A.K0 A.K1 B.K0 … D.K1, 0000 si absente),
ff = masque des 8 bascules (bit 2 i + j pour la tranche i, REGj).
"""
import json
import re
import sys

src, out = sys.argv[1], sys.argv[2]
note = sys.argv[3] if len(sys.argv) > 3 else ""
device, tiles, cur = "", [], None
for ln in open(src, encoding="utf-8", errors="replace"):
    ln = ln.rstrip("\n")
    if ln.startswith(".device "):
        device = ln.split()[1]
    elif ln.startswith(".tile ") or ln.startswith(".tile_group "):
        names = ln.split()[1:]
        cur = {"names": names, "lines": []}
        tiles.append(cur)
    elif cur is not None and ln and not ln.startswith("arc:"):
        cur["lines"].append(ln)

rows = cols = 0
plc, ebr, dsp = [], [], []
MODE = {"LOGIC": "L", "CCU2": "C", "DPRAM": "D", "RAMW": "W"}
for t in tiles:
    for name in t["names"]:
        m = re.match(r"(?:\w+_)?R(\d+)C(\d+):(\w+)", name)
        if m:
            rows, cols = max(rows, int(m.group(1)) + 1), max(cols, int(m.group(2)) + 1)
    m = re.match(r"R(\d+)C(\d+):PLC2$", t["names"][0])
    body = t["lines"]
    if m and body:
        r, c = int(m.group(1)), int(m.group(2))
        modes, inits, ff = ["-"] * 4, ["0000"] * 8, 0
        for ln in body:
            f = ln.split()
            mm = re.match(r"SLICE([A-D])\.(\S+)", f[1]) if len(f) > 1 else None
            if not mm:
                continue
            i, key = "ABCD".index(mm.group(1)), mm.group(2)
            if key == "MODE":
                modes[i] = MODE.get(f[2], "?")
            elif key in ("K0.INIT", "K1.INIT") and f[0] == "word:":
                inits[2 * i + int(key[1])] = "%04x" % int(f[2], 2)
            elif key.startswith("REG") and key.endswith(".SD"):
                ff |= 1 << (2 * i + int(key[3]))
        if any(x != "-" for x in modes) or ff:
            plc.append("%d,%d,%s,%s,%x" % (r, c, "".join(modes), "".join(inits), ff))
    joined = " ".join(body)
    for name in t["names"]:
        m = re.match(r"(?:\w+_)?R(\d+)C(\d+):", name)
        if not m:
            continue
        r, c = int(m.group(1)), int(m.group(2))
        if re.search(r"EBR\d\.MODE DP16KD", joined) and "EBR" in name:
            ebr.append([r, c])
            break
        if re.search(r"MULT18_\d+\.", joined) and "DSP" in name:
            dsp.append([r, c])
            break
data = {"device": device, "rows": rows, "cols": cols, "note": note, "plc": plc, "ebr": ebr, "dsp": dsp}
with open(out, "w", encoding="utf-8", newline="\n") as f:
    f.write("// Engendré par scripts/lab-fpga.py depuis la configuration de nextpnr-ecp5 ; ne pas modifier à la main.\n")
    f.write("const FPGA_DATA = " + json.dumps(data, ensure_ascii=False, separators=(",", ":")) + ";\n")
nl = sum(1 for p in plc for i in range(8) if p.split(",")[3][4 * i:4 * i + 4] != "0000")
nf = sum(bin(int(p.split(",")[4], 16)).count("1") for p in plc)
print("%s : grille %d × %d, %d tuiles logiques utilisées, %d LUT non nulles, %d bascules, %d blocs RAM, %d tuiles de multiplieurs"
      % (device, rows, cols, len(plc), nl, nf, len(ebr), len(dsp)))
