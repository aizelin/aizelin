#!/usr/bin/env python3
"""Registre de mutants de vacuity-guard.

Chaque mutant remplace une ligne marquée `(* MUT:nom *)` de proofs/kernel/Smoke.v par une variante fausse ;
seul Smoke.v est recompilé (contre les .vo déjà construits). Un mutant est « rejeté » quand la compilation échoue.
Sortie : un tableau, code de sortie 1 si un mutant survit ou si la base (sans mutation) ne compile pas.

Usage : scripts/vacuity-mutants.py [--kb DIR] [--b2 DIR] [--wsl] [nom ...]
  --kb   dossier des .vo des modules kernel (défaut ~/kernel-build, sortie de kernel-build.sh ; copié, jamais modifié)
  --b2   racine des dépendances bedrock2 (défaut <dépôt>/deps/bedrock2)
  --wsl  relance le script sous WSL (Ubuntu-24.04) si on est sous Windows
"""
import os, re, shutil, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
SMOKE = os.path.join(HERE, '..', 'proofs', 'kernel', 'Smoke.v')

# nom -> (texte attendu dans la ligne marquée, remplacement, ce que le mutant simule)
MUTANTS = {
    'image-mot-boot':        ('268436115', '268436116',
                              "mot de l'image à l'adresse 0 (boot.s) changé d'un bit"),
    'image-mot-tremplin':    ('wat 0x270', 'wat 0x274',
                              "contrôle du tremplin décalé d'une instruction (adresse 0x270)"),
    'image-ecall-prologue':  ('wat 0x2074', 'wat 0x2078',
                              'site du trap du premier envoi (0x2074, H_prol_irqoff) déplacé'),
    'reset-mie':             ('h_mie h_reset = 0', 'h_mie h_reset = 1',
                              'reset avec MIE = 1 (faux : interruptions armées dès le reset)'),
    'xaddrs-taille':         ('kamiXAddrs 12', 'kamiXAddrs 11',
                              "mémoire exécutable de Kami réduite (12 -> 11) : l'image ne tient plus"),
}


def opam_env():
    # le switch opam (rocq) ; sans lui, rocq n'est pas dans le PATH d'un shell non interactif
    sw = os.environ.get('OPAM_SWITCH', 'riscv-verified')
    r = subprocess.run(['opam', 'env', '--switch=' + sw, '--sexp'], capture_output=True, text=True)
    env = dict(os.environ)
    for k, v in re.findall(r'\(\"?([A-Za-z_]+)\"? \"([^\"]*)\"\)', r.stdout):
        env[k] = v
    return env


def run(cmd, **kw):
    return subprocess.run(cmd, capture_output=True, text=True, env=opam_env(), **kw)


def compile_smoke(src_text, kb, b2, work):
    d = tempfile.mkdtemp(prefix='vg-', dir=work)
    try:
        # copie privée des .vo : le dossier source n'est jamais touché
        for f in os.listdir(kb):
            if f.endswith(('.vo', '.vos', '.vok', '.glob')) or f.endswith('.v'):
                os.symlink(os.path.join(kb, f), os.path.join(d, f))
        open(os.path.join(d, 'Smoke.v'), 'w').write(src_text)
        q = lambda a, b: ['-Q', a, b]
        flags = (q(b2 + '/deps/coqutil/src/coqutil', 'coqutil') + q(b2 + '/deps/riscv-coq/src/riscv', 'riscv')
                 + q(b2 + '/bedrock2/src/bedrock2', 'bedrock2') + q(b2 + '/compiler/src/compiler', 'compiler')
                 + q(b2 + '/LiveVerif/src/LiveVerif', 'LiveVerif') + q(b2 + '/processor/src/processor', 'processor')
                 + q(b2 + '/deps/kami/Kami', 'Kami') + ['-Q', '.', ''])
        t = time.time()
        r = run(['rocq', 'c'] + flags + ['Smoke.v'], cwd=d)
        tail = (r.stderr + r.stdout).strip().splitlines()
        err = next((l for l in tail if l.startswith('Error')), tail[-1] if tail else '')
        return r.returncode == 0, time.time() - t, err[:90]
    finally:
        shutil.rmtree(d, ignore_errors=True)


def main():
    args = sys.argv[1:]
    home = os.path.expanduser('~')
    kb = os.environ.get('VG_KB', home + '/kernel-build')
    b2 = os.environ.get('VG_B2', os.path.join(HERE, '..', 'deps', 'bedrock2'))
    while args and args[0] in ('--kb', '--b2'):
        if args[0] == '--kb': kb = args[1]
        else: b2 = args[1]
        args = args[2:]
    wanted = args or list(MUTANTS)
    base = open(SMOKE, encoding='utf-8').read()
    work = tempfile.mkdtemp(prefix='vg-work-')
    rows, bad = [], 0
    ok, dt, err = compile_smoke(base, kb, b2, work)
    rows.append(('(base)', 'compile', ok, dt, '' if ok else err))
    if not ok:
        bad += 1
    for name in wanted:
        old, new, _ = MUTANTS[name]
        lines = base.split('\n')
        idx = [i for i, l in enumerate(lines) if '(* MUT:%s *)' % name in l]
        if len(idx) != 1 or old not in lines[idx[0]]:
            rows.append((name, 'marqueur', False, 0, 'marqueur absent ou texte introuvable'))
            bad += 1
            continue
        lines[idx[0]] = lines[idx[0]].replace(old, new, 1)
        ok, dt, err = compile_smoke('\n'.join(lines), kb, b2, work)
        rejected = not ok
        rows.append((name, 'rejeté' if rejected else 'SURVIT', rejected, dt, err))
        if not rejected:
            bad += 1
    shutil.rmtree(work, ignore_errors=True)
    print('%-20s %-9s %6s  %s' % ('mutant', 'verdict', 'durée', 'première erreur'))
    for n, v, ok, dt, e in rows:
        print('%-20s %-9s %5.0fs  %s' % (n, v if n != '(base)' else ('OK' if ok else 'ECHEC'), dt, e))
    nm = len(wanted)
    rej = sum(1 for r in rows[1:] if r[2])
    print('%d/%d mutants rejetés' % (rej, nm))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
