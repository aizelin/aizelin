#!/usr/bin/env python3
"""Contre-épreuve de scripts/sail-proof.sh : fausse la sortie Rocq du modèle Sail, le cas ADD de execute_RTYPE
calcule une soustraction.  Usage : sail-mutant.py rv32d.v (réécrit le fichier)."""
import sys

p = sys.argv[1]
s = open(p).read()
i = s.index("Definition execute_RTYPE ")
j = s.index("| ADD =>", i)
k = s.index("add_vec", j)
s = s[:k] + "sub_vec" + s[k + len("add_vec"):]
open(p, "w").write(s)
