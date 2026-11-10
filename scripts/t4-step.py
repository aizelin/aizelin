#!/usr/bin/env python3
"""T4 : compare deux instantanés successifs de la synthèse (scripts/t4-miter.py + ABC cec), en cherchant, pour les
valeurs indifférentes (x) du premier, une valeur qui convient.

Un multiplexeur du circuit de départ dont une entrée de données est x peut rendre n'importe quoi quand il la
choisit. Par défaut on prend l'autre entrée. Si un point de comparaison échoue, les multiplexeurs à entrée x de son
cône sont laissés libres (<dossier>/xsel.txt) : scripts/t4-miter.py demande alors que, pour toute valeur des
entrées, il existe une valeur de ces x qui rende égaux tous les points qui en dépendent. C'est licite : le second
circuit n'a qu'à être l'un des comportements permis par le premier.

Usage : t4-step.py <gold.json> <gate.json> <dossier> [--timeout S]     (code 0 si équivalents)
"""
import itertools
import os
import re
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
gold, gate, d = sys.argv[1:4]
tmo = int(sys.argv[sys.argv.index("--timeout") + 1]) if "--timeout" in sys.argv else 3600
PASS = [x for x in sys.argv[4:] if x == "--mul-lemma"]
os.makedirs(d, exist_ok=True)
xsel_path = os.path.join(d, "xsel.txt")


def prep(extra=()):
    r = subprocess.run([sys.executable, "-I", os.path.join(here, "t4-miter.py"), gold, gate, d] + PASS + list(extra),
                       capture_output=True, text=True)
    return r.returncode, r.stdout


def cec():
    r = subprocess.run(["yosys-abc", "-c", "cec %s/miter.aig %s/zero.aig" % (d, d)], capture_output=True, text=True,
                       timeout=tmo)
    o = r.stdout + r.stderr
    if "Networks are equivalent" in o:
        return True, []
    if "NOT EQUIVALENT" not in o:
        print(o[-600:])
        sys.exit("ABC n'a pas conclu")
    return False, [int(x) for x in re.findall(r"po0*(\d+)", o.split("Verification failed")[-1].split("\n")[0])]


def read_xsel():
    try:
        return dict(l.rstrip("\n").rsplit(" ", 1) for l in open(xsel_path) if l.strip())
    except FileNotFoundError:
        return {}


def write_xsel(x):
    with open(xsel_path, "w") as f:
        for k, v in sorted(x.items()):
            f.write("%s %s\n" % (k, v))


if os.path.exists(xsel_path):
    os.remove(xsel_path)
for rnd in range(40):
    rc, out = prep()
    if rnd == 0:
        print(out, end="")
    if rc:
        if rnd:
            print(out, end="")
        sys.exit("contrôles structurels en échec")
    ok, failing = cec()
    if ok:
        x = read_xsel()
        print("ABC : équivalents (%d points) ; valeurs indifférentes du départ laissées libres : %d"
              % (sum(1 for _ in open(os.path.join(d, "po.txt"))), len(x)))
        sys.exit(0)
    names = open(os.path.join(d, "po.txt")).read().split("\n")
    name = names[failing[0]]
    print("écart sur « %s » : recherche d'une valeur pour les x de son cône" % name)
    if not name.startswith("ff "):
        sys.exit("ÉCART (pas une bascule) : " + name)
    rc, cone = prep(["--cone", name])
    cone = [c for c in cone.split("\n") if c]
    base = read_xsel()
    if not cone:
        sys.exit("ÉCART : %s (aucun multiplexeur à entrée x dans le cône)" % name)
    new = [c for c in cone if base.get(c) != "f"]
    if not new:
        sys.exit("ÉCART : %s (les x de son cône sont déjà libres)" % name)
    for c in new:
        base[c] = "f"
    if sum(1 for v in base.values() if v == "f") > 8:
        sys.exit("ÉCART : %s (trop de valeurs indifférentes à libérer)" % name)
    write_xsel(base)
    print("   %d multiplexeur(s) à entrée x laissé(s) libre(s)" % len(new))
sys.exit("trop de tours")
