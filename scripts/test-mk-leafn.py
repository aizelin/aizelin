#!/usr/bin/env python3
"""Vérifie que scripts/mk-leafn.py engendre exactement proofs/kernel/KSafeN.v (sans compilation Rocq).
Le générateur tourne dans un répertoire temporaire : le fichier versionné n'est pas modifié.
Usage : python3 scripts/test-mk-leafn.py [générateur]"""
import difflib
import pathlib
import shutil
import subprocess
import sys
import tempfile

root = pathlib.Path(__file__).resolve().parent.parent
gen = pathlib.Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else root / 'scripts' / 'mk-leafn.py'
target = pathlib.Path('proofs', 'kernel', 'KSafeN.v')

with tempfile.TemporaryDirectory() as tmp:
    out = pathlib.Path(tmp)
    (out / target).parent.mkdir(parents=True)
    for name in ('KRTEmbedQ.v', 'KChain9.v', 'KCycleN.v'):
        shutil.copy(root / target.parent / name, out / target.parent / name)
    subprocess.run([sys.executable, str(gen)], cwd=tmp, check=True)
    got = (out / target).read_text(encoding='utf8')

want = (root / target).read_text(encoding='utf8')
if got != want:
    sys.stdout.reconfigure(encoding='utf8')
    sys.stdout.writelines(difflib.unified_diff(want.splitlines(True), got.splitlines(True),
                                               'KSafeN.v', 'engendré'))
    sys.exit('ECHEC : %s ne reproduit pas %s' % (gen.name, target.as_posix()))
print('OK : %s reproduit %s' % (gen.name, target.as_posix()))
