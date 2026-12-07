#!/usr/bin/env python3
"""T6 : le Bluespec imprimé de `sysMem` ne dépend de la taille de la mémoire que par trois constantes.

Usage : t6-param.py <dossier de SysMem_8.bsv SysMem_9.bsv SysMem_10.bsv SysMem_15.bsv SysMem_16.bsv>

Compare les quatre impressions (mémoire de 2^8, 2^9, 2^10 et 2^15 octets) après avoir remplacé : la taille du vecteur
mémoire, son initialisation à zéro, et la borne de la fenêtre RAM (`x < 2^lg`). Si le reste est identique mot pour
mot, la construction du modèle ne dépend pas de la taille, et le miter de `scripts/formal-t6.sh` (256, 512 et 1 024 octets)
porte sur la même logique que la taille déployée (32 Kio), que `bsc` ne compile pas en un temps raisonnable.
"""
import os
import re
import sys

d = sys.argv[1]


def norm(lg):
    s = open(os.path.join(d, "SysMem_%d.bsv" % lg), encoding="utf-8").read()
    s, n1 = re.subn(r"Vector#\(%d, Bit#\(8\)\)" % (1 << lg), "Vector#(@N@, Bit#(8))", s)
    s, n2 = re.subn(r"vec\((?:\s*8'h0,?)+\s*\)", "vec(@ZEROS@)", s)
    s, n3 = re.subn(r"\(32'h%x\)" % (1 << lg), "(32'h@WIN@)", s)
    assert (n1, n2, n3) == (1, 1, 1), (lg, n1, n2, n3)
    return s


ref = norm(8)
ok = True
for lg in (9, 10, 15, 16):
    if norm(lg) != ref:
        print("ERREUR : SysMem_%d.bsv diffère de SysMem_8.bsv au-delà des constantes de taille" % lg)
        ok = False
if ok:
    print("SysMem_8, 9, 10, 15 et 16 : identiques aux constantes de taille près (vecteur, zéros, fenêtre)")
sys.exit(0 if ok else 1)
