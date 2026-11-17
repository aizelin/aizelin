#!/usr/bin/env python3
"""Contrôle : la preuve d'un théorème n'ajoute aucun axiome à ceux que son énoncé mentionne.

Usage :
  sail-check-stmt-assump.py gen NOM1 NOM2 ... > Stmt.v     (NOMi = SailFull_X.full_X, nom qualifié du théorème)
  sail-check-stmt-assump.py check Stmt.log NOM1 NOM2 ...   (lit la sortie de Rocq sur Stmt.v)

Pour chaque théorème T, [gen] écrit [Definition stmt_i : Prop := <type de T>] puis les deux [Print Assumptions] (énoncé, preuve).
[check] vérifie que les axiomes de la preuve sont inclus dans ceux de l'énoncé.  Un théorème dont l'énoncé mentionne des
fonctions non interprétées du modèle les liste donc dans les deux ; ce contrôle montre que la preuve n'en ajoute pas
(elle ne dépend d'aucune propriété de ces fonctions, qui n'en ont aucune).
"""
import re
import sys


def gen(names):
    out = []
    mods = sorted({n.rsplit('.', 1)[0] for n in names})
    out.append('Require Import ' + ' '.join('Aizelin.Sail.' + m for m in mods) + '.')
    for i, n in enumerate(names):
        out.append('Definition stmt_%d : Prop := ltac:(let T := type of @%s in exact T).' % (i, n))
    for i, n in enumerate(names):
        out.append('Goal True. idtac "BEGIN %d S". Abort.' % i)
        out.append('Print Assumptions stmt_%d.' % i)
        out.append('Goal True. idtac "BEGIN %d P". Abort.' % i)
        out.append('Print Assumptions %s.' % n)
    print('\n'.join(out))


def axioms(block):
    if 'Closed under the global context' in block:
        return set()
    return set(re.findall(r'^([A-Za-z_][A-Za-z0-9_.]*) *:', block, re.M)) - {'Axioms'}


def check(log, names):
    text = open(log, encoding='utf-8').read()
    parts = re.split(r'BEGIN (\d+) ([SP])\n', text)
    blocks = {}
    for k in range(1, len(parts), 3):
        blocks[(int(parts[k]), parts[k + 1])] = parts[k + 2]
    bad = 0
    n_with = 0
    for i, n in enumerate(names):
        S = axioms(blocks[(i, 'S')])
        P = axioms(blocks[(i, 'P')])
        if S:
            n_with += 1
        extra = P - S
        if extra:
            bad += 1
            print('ERREUR : la preuve de %s ajoute des axiomes à son énoncé : %s' % (n, sorted(extra)))
    if bad:
        sys.exit(1)
    print('OK : la preuve de chacun des %d théorèmes n\'ajoute aucun axiome à son énoncé (%d énoncés mentionnent des fonctions du modèle)'
          % (len(names), n_with))


if __name__ == '__main__':
    if sys.argv[1] == 'gen':
        gen(sys.argv[2:])
    else:
        check(sys.argv[2], sys.argv[3:])
