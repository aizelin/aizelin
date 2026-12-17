#!/usr/bin/env python3
# Options -Q de Rocq d'un profil de env/rocq-paths.toml, sur une ligne (pour `eval rocq c $flags`).
# Usage : python3 -I scripts/rocq-paths.py PROFIL [-c env/rocq-paths.toml] [-D variable=valeur ...]
# Même format et même sortie que `rocq_ledger.py env PROFIL` (outil autonome outils/rocq-ledger) ;
# ce lecteur réduit reste dans le dépôt pour qu'un clone seul compile sans l'outil.
import os, re, shlex, sys, tomllib

def expand(s, v):
    def sub(m):
        k = m.group(1)
        if k in v: return v[k]
        if k in os.environ: return os.environ[k]
        sys.exit("rocq-paths : variable ${%s} non définie" % k)
    prev = None
    while prev != s:
        prev, s = s, re.sub(r"\$\{([A-Za-z_][A-Za-z0-9_]*)\}", sub, s)
    return os.path.expanduser(s) if s.startswith("~") else s

def main(argv):
    here = os.path.dirname(os.path.abspath(__file__))
    cfg_path, defs, prof = os.path.join(here, "..", "env", "rocq-paths.toml"), {}, None
    it = iter(argv)
    for a in it:
        if a == "-c": cfg_path = next(it)
        elif a == "-D": k, _, val = next(it).partition("="); defs[k] = val
        elif prof is None: prof = a
        else: sys.exit("rocq-paths : argument en trop : " + a)
    if prof is None: sys.exit(__doc__ or "usage : rocq-paths.py PROFIL [-c F] [-D k=v]")
    with open(cfg_path, "rb") as f: cfg = tomllib.load(f)
    profs = cfg.get("profile", {})
    def collect(n, seen):
        if n not in profs: sys.exit("rocq-paths : profil inconnu %r (connus : %s)" % (n, ", ".join(sorted(profs))))
        if n in seen: sys.exit("rocq-paths : extends cyclique en %r" % n)
        p = profs[n]
        qs, args, pv = collect(p["extends"], seen | {n}) if "extends" in p else ([], [], {})
        qs = qs + [(e["dir"], e.get("logical", "")) if isinstance(e, dict) else (e[0], e[1] if len(e) > 1 else "")
                   for e in p.get("paths", [])]
        pv = dict(pv); pv.update({k: str(x) for k, x in p.get("vars", {}).items()})
        return qs, args + list(p.get("args", [])), pv
    qs, args, pv = collect(prof, set())
    v = {k: str(x) for k, x in cfg.get("vars", {}).items()}
    v.update(pv); v.update(defs)
    for k in list(v): v[k] = expand(v[k], v)
    out = []
    for d, l in qs:
        out += ["-Q", shlex.quote(expand(d, v)), shlex.quote(l) if l else "''"]
    print(" ".join(out + [shlex.quote(expand(x, v)) for x in args]))

if __name__ == "__main__":
    main(sys.argv[1:])
