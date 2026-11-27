#!/usr/bin/env python3
"""Délai fil du timer -> première instruction du gestionnaire, par classe de l'instruction en cours.

irq-latence.py SANS.TRACE RESULTATS.txt HISTOGRAMME.txt
SANS.TRACE : exécution sans interruption (mêmes instants jusqu'au fil) ; RESULTATS.txt : une ligne « N cycle_entrée »
par exécution (cycle du retrait du premier mot du gestionnaire qui est l'interruption, ou « - »)."""
import collections
import sys

sans, res, out = sys.argv[1:4]
words, lab, R = {}, {}, []
for ln in open(sans, encoding="utf-8"):
    f = ln.split()
    if ln.startswith("# label "):
        lab[f[3]] = int(f[2], 16)
    elif ln.startswith("I "):
        words[int(f[1], 16)] = int(f[2], 16)
    elif ln.startswith("R "):
        R.append((int(f[1]), int(f[3], 16), int(f[4], 16)))
cyc = [r[0] for r in R]
g = lab["gestion"]


def classe(w):
    op, f3, f7 = w & 0x7F, (w >> 12) & 7, w >> 25
    if op == 0x33 and f7 == 1:
        return "mul" if f3 < 4 else "div"
    if op == 0x73 and f3 == 0:
        return "trap(ecall)"
    return {0x03: "chargement", 0x23: "rangement", 0x63: "branchement", 0x6F: "saut", 0x67: "saut", 0x33: "ALU",
            0x13: "ALU", 0x37: "ALU", 0x17: "ALU", 0x73: "CSR"}.get(op, "autre")


import bisect
hist = collections.defaultdict(collections.Counter)
dist = collections.defaultdict(collections.Counter)
gidx = [i for i, r in enumerate(R) if r[1] == g]
for ln in open(res, encoding="utf-8"):
    f = ln.split()
    if len(f) < 2 or f[1] == "-":
        continue
    n, e = int(f[0]), int(f[1])
    k = bisect.bisect_left(cyc, n)        # premier retrait au cycle >= N : l'instruction en cours à l'instant du fil
    pc, w = R[k][1], R[k][2]
    if pc >= g:
        c = "dans le gestionnaire de trap"
    elif k + 1 < len(R) and R[k + 1][1] == g:
        c = "trap(faute ou ecall)"
    else:
        c = classe(w)
    hist[c][e - n] += 1
    if pc < g:
        j = bisect.bisect_right(gidx, k)
        d = gidx[j] - k if j < len(gidx) else 99
        dist["trap à +%d instruction(s)" % d if d <= 6 else "aucun trap dans les 6 suivantes"][e - n] += 1


def quant(cnt, q):
    tot, acc = sum(cnt.values()), 0
    for d in sorted(cnt):
        acc += cnt[d]
        if acc >= q * tot:
            return d


with open(out, "w", encoding="utf-8") as o:
    o.write("# délai (cycles) entre le fil du timer (cycle N) et le retrait du premier mot du gestionnaire\n")
    o.write("# classe : instruction qui arrive au retrait à l'instant N dans l'exécution sans interruption\n")
    o.write("# classe  exécutions  min  médiane  p90  p99  max\n")
    allc = collections.Counter()
    for c in sorted(hist):
        h = hist[c]
        allc.update(h)
        o.write("%-30s %4d  %3d  %3d  %3d  %3d  %3d\n" % (c, sum(h.values()), min(h), quant(h, .5), quant(h, .9),
                                                          quant(h, .99), max(h)))
    o.write("%-30s %4d  %3d  %3d  %3d  %3d  %3d\n" % ("TOUTES", sum(allc.values()), min(allc), quant(allc, .5),
                                                      quant(allc, .9), quant(allc, .99), max(allc)))
    o.write("# hors gestionnaire, par distance au prochain trap (+d : le d-ième retrait depuis l'instruction en cours est\n")
    o.write("# la première instruction d'un gestionnaire de trap ; +1 : l'instruction en cours est elle-même le trap)\n")
    for c in sorted(dist):
        h = dist[c]
        o.write("%-34s %4d  %3d  %3d  %3d  %3d  %3d\n" % (c, sum(h.values()), min(h), quant(h, .5), quant(h, .9),
                                                          quant(h, .99), max(h)))
    o.write("# histogramme brut : classe délai nombre\n")
    for c in sorted(hist):
        for d in sorted(hist[c]):
            o.write("%s\t%d\t%d\n" % (c, d, hist[c][d]))
print(open(out, encoding="utf-8").read().split("# histogramme brut")[0])
