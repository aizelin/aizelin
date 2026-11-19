#!/usr/bin/env python3
"""Liste exacte des théorèmes de tête de proofs/sail : nom, fichier, axiomes, énoncé.

Les noms sont ceux que scripts/sail-proof.sh soumet à [Print Assumptions] : le bloc « invariants » (invariants, traps, CSR, accès mémoire, jonction du décodage),
le bloc des accès mémoire (« AssumpEM »), celui des traductions mémoire (« AssumpTrans ») et, pour chaque instruction, le décodage et le décodage enchaîné
(SailDec_<N>.dec_<N>, SailFull_<N>.full_<N>).
Usage :
  sail-liste-theoremes.py gen DIR      écrit DIR/noms.txt, DIR/A.v (Print Assumptions) et DIR/C.v (Check)
  sail-liste-theoremes.py tsv NOMS ASSUMP_LOG CHECK_LOG TSV ENONCES
Le TSV a pour colonnes : nom, fichier, nombre d'axiomes, axiomes (séparés par des virgules) ; ENONCES est le journal de [Check] (énoncés complets, donc toutes les hypothèses).
"""
import os, re, subprocess, sys

root = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
src = open(os.path.join(root, 'scripts/sail-proof.sh'), encoding='utf-8').read()


def cmd(*a):
    return subprocess.run(['python3', os.path.join(root, 'scripts', a[0])] + list(a[1:]), capture_output=True, text=True, check=True).stdout.split()


def groupes():
    g = []
    # 1. bloc « invariants »
    a = src.index('{ echo "Require Import Aizelin.Sail.SailFrame')
    b = src.index('done; } > "$WORK/AssumpInv.v"', a)
    t = src[a:b]
    req = re.search(r'echo "(Require Import [^"]*)"', t).group(1)
    i = t.index('for t in ') + len('for t in ')
    liste = t[i:].replace('\\\n', ' ')
    liste = re.sub(r'\$\(python3 "\$root/scripts/([A-Za-z0-9_.-]+)" --names\)', lambda m: ' '.join(cmd(m.group(1), '--names')), liste)
    g.append((req, liste.split('; do')[0].split()))
    # 2. lignes echo « Require Import ... Print Assumptions ... » (AssumpEM, AssumpTrans, ...)
    for m in re.finditer(r'^echo "(Require Import [^"]*?\.)( Print Assumptions [^"]*)"', src, re.M):
        g.append((m.group(1), re.findall(r'Print Assumptions ([A-Za-z0-9_.\']+)\.', m.group(2))))
    # 3. décodage et décodage enchaîné de chaque instruction
    for n in cmd('sail-gen-decode.py'):
        g.append(('Require Import Aizelin.Sail.SailDec_%s Aizelin.Sail.SailFull_%s.' % (n, n), ['SailDec_%s.dec_%s' % (n, n), 'SailFull_%s.full_%s' % (n, n)]))
    for n in cmd('sail-gen-decode.py', '--mem'):
        g.append(('Require Import Aizelin.Sail.SailDec_%s.' % n, ['SailDec_%s.dec_%s' % (n, n)]))
    return g


def fichiers():
    d = os.path.join(root, 'proofs/sail')
    tab = {}
    pat = re.compile(r'^\s*(?:Theorem|Lemma|Corollary|Proposition|Definition)\s+([A-Za-z0-9_\']+)', re.M)
    for f in sorted(os.listdir(d)):
        if f.endswith('.v'):
            for m in pat.finditer(open(os.path.join(d, f), encoding='utf-8').read()):
                tab.setdefault(m.group(1), []).append(f)
    return tab


if len(sys.argv) < 2:
    sys.stderr.write(__doc__); sys.exit(2)
if sys.argv[1] == 'gen':
    D = sys.argv[2]; os.makedirs(D, exist_ok=True)
    g = groupes()
    A = []; C = ['Set Printing Width 170.']; N = []
    for req, ns in g:
        A.append(req); C.append(req)
        for n in ns:
            A.append('Print Assumptions %s.' % n); C.append('Check %s.' % n); N.append(n)
    open(os.path.join(D, 'A.v'), 'w').write('\n'.join(A) + '\n')
    open(os.path.join(D, 'C.v'), 'w').write('\n'.join(C) + '\n')
    open(os.path.join(D, 'noms.txt'), 'w').write('\n'.join(N) + '\n')
    mods = set()
    for req, _ in g:
        mods.update(x[len('Aizelin.Sail.'):].rstrip('.') for x in req.split() if x.startswith('Aizelin.Sail.'))
    open(os.path.join(D, 'modules.txt'), 'w').write(' '.join(sorted(mods)) + '\n')
    print(len(N), 'noms,', len(mods), 'modules')
elif sys.argv[1] == 'tsv':
    fn, alog, clog, tsv, enon = sys.argv[2:7]
    ns = open(fn).read().split()
    log = open(alog, encoding='utf-8').read()
    blocs = re.split(r'(?m)^(?=Closed under the global context|Axioms:)', log)
    blocs = [b for b in blocs if b.startswith('Closed') or b.startswith('Axioms:')]
    assert len(blocs) == len(ns), (len(blocs), len(ns))
    ft = fichiers()
    out = ['nom\tfichier\tnb_axiomes\taxiomes']
    for n, b in zip(ns, blocs):
        ax = [x for x in re.findall(r'(?m)^([A-Za-z_][A-Za-z0-9_.]*) *:', b.split('\n', 1)[1]) if x != 'GARDE'] if b.startswith('Axioms:') else []
        short = n.split('.')[-1]
        f = ','.join(ft.get(short, ['?']))
        out.append('%s\t%s\t%d\t%s' % (n, f, len(ax), ','.join(sorted(set(ax)))))
    open(tsv, 'w', encoding='utf-8').write('\n'.join(out) + '\n')
    open(enon, 'w', encoding='utf-8').write(open(clog, encoding='utf-8').read())
    print(len(ns), 'théorèmes')
