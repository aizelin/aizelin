#!/usr/bin/env python3
"""Préconstruction parallèle des modules de proofs/sail pour scripts/sail-proof.sh (JOBS > 1) : ordonnanceur par dépendances (rocq dep), un
journal par module dans $WORK, plafond de mémoire résidente par module (garde scripts/rocq-guard.py : SIGKILL, pas de ulimit -v, qui fait abandonner OCaml avec vidage) (ULIMS : SailInvMsCsr n'en a plus besoin), pas de vidage mémoire.
Usage : sail-pbuild.py JOBS ULIM_KO   (variables root, WORK, BED comme dans sail-proof.sh)."""
import os, re, subprocess, sys, time, threading
from concurrent.futures import ThreadPoolExecutor

H = os.path.expanduser('~')
ROOT = os.environ.get('root') or os.getcwd()
WORK = os.environ['WORK']
BED = os.environ['BED']
NW = int(sys.argv[1])
ULIM = sys.argv[2]
ADOPT = set(sys.argv[3].split(',')) if len(sys.argv) > 3 and sys.argv[3] else set()
lib = WORK + '/lib'; mdl = WORK + '/model'
base = ['-Q', BED + '/deps/coqutil/src/coqutil', 'coqutil', '-Q', BED + '/deps/riscv-coq/src/riscv', 'riscv',
        '-Q', BED + '/deps/kami/Kami', 'Kami', '-Q', BED + '/processor/src/processor', 'processor',
        '-R', lib + '/stdpp', 'stdpp', '-R', lib + '/SailStdpp', 'SailStdpp']
flags = base + ['-R', mdl, 'Riscv', '-R', ROOT + '/proofs/sail', 'Aizelin.Sail']
os.chdir(ROOT)
src = open('scripts/sail-proof.sh', encoding='utf-8').read()
i = src.index('echo "== preuves proofs/sail"')
body = src[i:]
mods = []
GEN = subprocess.run(['python3', 'scripts/sail-gen-decode.py'], capture_output=True, text=True).stdout.split()
GENM = subprocess.run(['python3', 'scripts/sail-gen-decode.py', '--mem'], capture_output=True, text=True).stdout.split()
for n in GEN:
    mods += ['SailDec_' + n, 'SailFull_' + n]
for n in GENM:
    mods.append('SailDec_' + n)
ULIMS = {}
for m in re.finditer(r'for f in ([A-Za-z0-9_ ]+); do\n\s*echo "   \$f"\n\s*compile "\$f"', body):
    mods += m.group(1).split()
for m in re.finditer(r'^compile "([A-Za-z0-9_]+)"', body, re.M):
    mods.append(m.group(1))
seen = set(); targets = []
for x in mods:
    if x not in seen and os.path.exists('proofs/sail/%s.v' % x):
        seen.add(x); targets.append(x)
print('cibles', len(targets), 'adoptés', sorted(ADOPT), flush=True)
r = subprocess.run(['rocq', 'dep'] + flags + ['proofs/sail/%s.v' % x for x in targets], capture_output=True, text=True)
txt = r.stdout.replace('\\\n', ' ')
dep = {}
for l in txt.splitlines():
    if ':' in l:
        t, d = l.split(':', 1)
        t = os.path.basename(t.split()[0])
        if t.endswith('.vo'):
            dep[t[:-3]] = [os.path.basename(x)[:-3] for x in d.split() if x.endswith('.vo') and os.path.basename(x)[:-3] in seen and os.path.basename(x)[:-3] != t[:-3]]
lock = threading.Lock(); done = set(); failed = []; started = set(); rebuilt = set()
cv = threading.Condition(lock)

def mt(x, e):
    p = 'proofs/sail/%s.%s' % (x, e)
    return os.path.getmtime(p) if os.path.exists(p) else 0

def uptodate(x):
    return mt(x, 'vo') > mt(x, 'v') and os.path.exists('%s/%s.log' % (WORK, x)) and not any(d in rebuilt or mt(d, 'vo') > mt(x, 'vo') for d in dep.get(x, []))

def build(x):
    if x in ADOPT:
        print('== (adopté)', x, time.strftime('%T'), flush=True)
        while subprocess.run(['pgrep', '-f', 'proofs/sail/%s.v' % x], capture_output=True).returncode == 0:
            time.sleep(5)
        ok = mt(x, 'vo') > mt(x, 'v')
        with cv:
            if ok:
                done.add(x); rebuilt.add(x)
            else:
                failed.append(x); print('ECHEC (adopté)', x, flush=True)
            cv.notify_all()
        return 0
    if uptodate(x):
        with cv:
            done.add(x); cv.notify_all()
        return 0
    print('==', x, time.strftime('%T'), flush=True)
    cmd = 'ulimit -c 0; exec python3 %s/scripts/rocq-guard.py %s rocq c ' % (os.environ['root'], ULIMS.get(x, ULIM)) + ' '.join("'%s'" % a for a in flags) + " 'proofs/sail/%s.v' > '%s/%s.log' 2>&1" % (x, WORK, x)
    rc = subprocess.run(['bash', '-c', cmd]).returncode
    with cv:
        if rc != 0:
            failed.append(x); print('ECHEC', x, flush=True)
        else:
            done.add(x); rebuilt.add(x)
        cv.notify_all()
    return rc

ex = ThreadPoolExecutor(NW + len(ADOPT))
with cv:
    while True:
        if failed: break
        ready = [x for x in targets if x not in done and x not in started and all(d in done for d in dep.get(x, []))]
        for x in ready:
            started.add(x); ex.submit(build, x)
        if len(done) == len(targets): break
        cv.wait(3)
ex.shutdown(wait=True)
if failed:
    print('ECHEC', failed); sys.exit(1)
print('PBUILD OK', len(done), flush=True)
