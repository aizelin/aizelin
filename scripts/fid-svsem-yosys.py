#!/usr/bin/env python3
"""T3, palier 19 : recoupe la spécification SystemVerilog de proofs/fid/FidSVText.v sur Yosys.

Pour une référence fid_<règle>.v, lit les vecteurs et les sorties calculés par la spécification extraite
(svsem_run.exe), fait évaluer les mêmes entrées par Yosys (read_verilog -formal -sv, comme les miters, puis eval) et
compare chaque sortie bit à bit.  Usage : fid-svsem-yosys.py <svsem_run.exe> <fichier.v> <vecteurs> <graine>
Code de sortie 0 si toutes les sorties concordent, 1 sinon."""
import re
import subprocess
import sys
import tempfile
import os


def main():
    exe, vfile, nvec, seed = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
    out = subprocess.run([exe, vfile, nvec, seed], capture_output=True, text=True, check=False).stdout
    if 'PARSE_FAIL' in out:
        print(f'{vfile}: la spécification ne relit pas le texte')
        return 1
    vecs = []
    for line in out.splitlines():
        p = line.split()
        if not p:
            continue
        if p[0] == 'VEC':
            vecs.append({'in': [], 'out': [], 'fail': False})
        elif p[0] == 'IN':
            vecs[-1]['in'].append((p[1], int(p[2]), p[3]))
        elif p[0] == 'OUT':
            vecs[-1]['out'].append((p[1], int(p[2], 16)))
        elif p[0] == 'EVAL_FAIL':
            vecs[-1]['fail'] = True
    if any(v['fail'] for v in vecs):
        print(f'{vfile}: la spécification n\'évalue pas le module (EVAL_FAIL)')
        return 1
    top = re.search(r'^module\s+(\w+)', open(vfile, encoding='utf-8').read(), re.M).group(1)
    lines = [f'read_verilog -formal -sv {vfile}', f'hierarchy -top {top}', 'proc', 'flatten']
    for v in vecs:
        sets = ' '.join(f"-set {nm} {w}'h{h}" for nm, w, h in v['in'])
        shows = ' '.join(f'-show {nm}' for nm, _ in v['out'])
        lines.append(f'eval {sets} {shows}')
    with tempfile.NamedTemporaryFile('w', suffix='.ys', delete=False) as f:
        f.write('\n'.join(lines) + '\n')
        ys = f.name
    try:
        log = subprocess.run(['yosys', '-s', ys], capture_output=True, text=True, check=False).stdout
    finally:
        os.unlink(ys)
    res = re.findall(r"^Eval result: \\(\S+) = (\d+)'([01xz]+)\.$", log, re.M)
    want = [(nm, val) for v in vecs for nm, val in v['out']]
    if len(res) != len(want):
        print(f'{vfile}: {len(res)} résultats Yosys pour {len(want)} sorties attendues')
        tail = '\n'.join(log.splitlines()[-15:])
        print(tail)
        return 1
    bad = 0
    for (nm, val), (ynm, w, bits) in zip(want, res):
        if ynm != nm or 'x' in bits or 'z' in bits or int(bits, 2) != val:
            bad += 1
            if bad <= 5:
                print(f'{vfile}: écart sur {nm} : spécification {val:#x}, Yosys {w}\'{bits}')
    print(f'{os.path.basename(vfile)}: {len(vecs)} vecteurs, {len(want)} sorties comparées, {bad} écart(s)')
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
