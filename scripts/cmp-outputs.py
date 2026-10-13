#!/usr/bin/env python3
"""Compare deux journaux de sorties du banc (lignes « OUT t=… led=… clk=… mosi=… csn=… lb=… »).

Le banc de la démo ampoule injecte volontairement une valeur indéfinie (1'bx) dans le registre à
décalage SPI : entre deux octets, MOSI est « indéfini ». Une simulation à 2 états et une netlist
synthétisée le résolvent chacune à leur façon (0 ou 1). La comparaison est donc faite sur :
  - toutes les transitions de LED, d'horloge SPI, de chip-select et d'ampoule (instants compris) ;
  - la valeur de MOSI uniquement aux fronts montants de l'horloge SPI (le seul moment où le
    périphérique l'échantillonne).
Usage : cmp-outputs.py <référence.log> <candidat.log>      Code 0 si équivalents.
"""
import re
import sys

PAT = re.compile(r"OUT t=(\d+) led=(\w+) clk=(\d) mosi=(\w) csn=(\d) lb=(\d)")


def load(path):
    events = []
    for line in open(path, encoding="utf-8", errors="replace"):
        m = PAT.match(line)
        if m:
            t, led, clk, mosi, csn, lb = m.groups()
            events.append((int(t), led, clk, mosi, csn, lb))
    return events


def view(events):
    """(transitions hors MOSI, MOSI aux fronts montants de l'horloge SPI)."""
    trans, sampled = [], []
    prev = None
    for t, led, clk, mosi, csn, lb in events:
        cur = (led, clk, csn, lb)
        if cur != prev:
            trans.append((t,) + cur)
            if prev is not None and prev[1] == "0" and clk == "1":
                sampled.append((t, mosi))
        prev = cur
    return trans, sampled


ref, cand = load(sys.argv[1]), load(sys.argv[2])
rt, rs = view(ref)
ct, cs = view(cand)
ok = True
print("transitions (LED/horloge/CS/ampoule) : réf=%d, candidat=%d" % (len(rt), len(ct)))
print("MOSI aux fronts d'horloge SPI        : réf=%d, candidat=%d" % (len(rs), len(cs)))
if rt != ct:
    ok = False
    for a, b in zip(rt, ct):
        if a != b:
            print("premier écart de transition :", a, "!=", b)
            break
    else:
        print("longueurs différentes")
if rs != cs:
    ok = False
    print("écart sur MOSI échantillonné")
print("ÉQUIVALENTS" if ok else "DIFFÉRENTS")
sys.exit(0 if ok else 1)
