#!/usr/bin/env python3
"""Retouches de la sortie Rocq de Sail 0.20.3 (modèle sail-riscv 0.16) : voir docs/spec-sail-preuve-cadrage.md.
Usage : sail-rocq-fix.py rv32d.v   (réécrit le fichier)."""
import re, sys

p = sys.argv[1]
s = open(p).read()

# 1. autocast sans argument implicite résolu (quatre fonctions utilitaires sans rapport avec l'exécution)
for f in ("lowest_index_of", "highest_index_of"):
    s = s.replace(f + " ((autocast (T := mword)  x))", f + " (x)")

# 2. let global dépendant de la configuration : monadique dans la sortie V2, mal typé avec unwrap_value
pat = re.compile(r"Definition trig_reset_val : Trigger :=\nunwrap_value\n.*?\n#\[export\] Hint Unfold trig_reset_val : sail\.\n", re.S)
assert pat.search(s), "trig_reset_val introuvable"
s = pat.sub("Parameter trig_reset_val : Trigger.\n", s)

# 3. fin du modèle : on s'arrête avant run_hart_active (pas complet, déclencheurs), que cette sortie ne type pas
key = "\nDefinition run_hart_active"
i = s.index(key) + 1
s = s[:i]
open(p, "w").write(s)
