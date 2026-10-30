#!/usr/bin/env python3
"""Aizelin Lab, programmes nus : image et en-tête de trace d'un programme de verif/lab/prog.

Usage : lab-prog.py SOURCE.s PROG.bin PROG.nm DOSSIER

Écrit dans DOSSIER program0..3.hex (RAM de 32 Kio, un octet par ligne, quatre voies, comme scripts/mk-image.py) et
head.txt, les lignes d'en-tête que scripts/lab-trace.py recopie dans la trace (variable LAB_HEAD) :
  # programme <nom>|<description>     (lignes « #@ programme » de la source)
  # attendu <sortie>                   (« #@ attendu » : octets attendus sur le port, échappements \\n, \\xNN)
  # source <chemin de la source>
  # banc <options>                     (« #@ banc » : options du banc de simulation, +mtimecmp=<hex>)
  # region <début> <fin> <classe> <mode> <nom>|<détail>   (disposition mémoire, lue par lab/lab.js)
  # label <adresse> <nom>              (symboles du code, pour le désassemblage)
Les bornes viennent des symboles _etext, _data et _end de verif/lab/prog/link.ld.
"""
import os
import sys

RAM_BYTES = 1 << 15


def main():
    src, binf, nmf, out = sys.argv[1:5]
    name = os.path.splitext(os.path.basename(src))[0]
    data = open(binf, "rb").read()
    assert len(data) <= RAM_BYTES, "programme trop grand pour la RAM"
    ram = data + bytes(RAM_BYTES - len(data))
    for k in range(4):
        with open(os.path.join(out, "program%d.hex" % k), "w") as f:
            f.write("".join("%02x\n" % ram[4 * i + k] for i in range(RAM_BYTES // 4)))
    syms, labels = {}, []
    for ln in open(nmf):
        f = ln.split()
        if len(f) != 3:
            continue
        a, t, s = int(f[0], 16), f[1], f[2]
        syms[s] = a
        if t in "tT" and not s.startswith(".L") and (s == "_start" or not s.startswith("_")):
            labels.append((a, s))
    meta = {}
    for ln in open(src, encoding="utf-8"):
        if ln.startswith("#@ "):
            key, _, rest = ln[3:].rstrip("\n").partition(" ")
            meta[key] = rest
    head = ["# programme " + meta["programme"]]
    if "attendu" in meta:
        head.append("# attendu " + meta["attendu"])
    head.append("# source verif/lab/prog/%s.s" % name)
    if "banc" in meta:
        head.append("# banc " + meta["banc"])
    etext, dstart, dend = syms["_etext"], syms["_data"], syms["_end"]
    # « #@ region-u <début> <fin> <nom>|<détail> » : code exécuté en mode U entre deux étiquettes, déclaré avant la
    # région du programme (lab.js prend la première région qui contient l'adresse) ; le reste du code n'a alors plus
    # de mode fixe (les routines de lib.s tournent dans les deux modes)
    if "region-u" in meta:
        a, b, what = meta["region-u"].split(" ", 2)
        head.append("# region %x %x prog U %s" % (syms[a], syms[b], what))
        head.append("# region 0 %x prog - programme|code de %s.s : mode machine depuis l'adresse 0, sans noyau ; mode U "
                    "pour %s et les routines qu'il appelle" % (etext, name, a))
    else:
        head.append("# region 0 %x prog M programme|code de %s.s, exécuté en mode machine depuis l'adresse 0, sans noyau" % (etext, name))
    if dend > dstart:
        head.append("# region %x %x pdata - données|données du programme (.data)" % (dstart, dend))
    head.append("# region 7000 8000 pdata - pile|pile du programme (sp = 0x8000 au départ)")
    for a, s in sorted(labels):
        head.append("# label %x %s" % (a, s))
    with open(os.path.join(out, "head.txt"), "w", encoding="utf-8", newline="\n") as f:
        f.write("\n".join(head) + "\n")


if __name__ == "__main__":
    main()
