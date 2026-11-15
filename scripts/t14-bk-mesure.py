#!/usr/bin/env python3
"""T14 : mesure (non preuve) du nombre d'instructions retirées par un cycle du noyau (trap -> retour au mode U) sur une
trace d'Aizelin Lab.  Un cycle du noyau est une suite maximale d'instructions retirées dont le pc est sous 0x2000
(code du noyau, stubs, routines PMP) ; le premier (démarrage, boot.s) est écarté.
Usage : python3 scripts/t14-bk-mesure.py [lab/traces/demo.trace]"""
import sys
path = sys.argv[1] if len(sys.argv) > 1 else 'lab/traces/demo.trace'
pcs = [int(l.split()[3], 16) for l in open(path, encoding='utf8') if l.startswith('R ')]
runs, cur, started = [], 0, False
for pc in pcs:
    if pc < 0x2000:
        cur += 1
    else:
        if cur and started:
            runs.append(cur)
        if cur:
            started = True
        cur = 0
print('cycles du noyau : %d, valeurs : %s, maximum : %d' % (len(runs), sorted(set(runs)), max(runs)))
