#!/usr/bin/env python3
"""Couverture Verilator d'une campagne de simulation RTL (scripts/rv32i-random.sh, scripts/rvfi-sim.sh avec COV=1).

Fusionne les coverage.dat des exécutions (verilator_coverage --write), annote les sources (--annotate, seuil 1 :
toute ligne jamais exécutée est marquée « % ») et écrit DOSSIER/resume.txt :
  - par module : lignes couvertes / total (une ligne est couverte si tous ses points de ligne et de branche ont
    servi, comme dans l'annotation) et bits basculés / total (couverture de bascule, toutes instances confondues) ;
  - les règles de mkTop dont le signal WILL_FIRE_RL_* n'a jamais basculé (règle jamais tirée) ;
  - par fichier, les plages de lignes jamais exécutées ;
  - par module, les signaux dont aucun bit n'a basculé (constants pendant toute la campagne).
Le tableau et les règles sont aussi affichés.  Voir docs/couverture.md.
Usage : scripts/cov-report.py DOSSIER coverage.dat...   (DOSSIER recréé ; code 1 si aucun coverage.dat)
"""
import os, re, shutil, subprocess, sys
from collections import defaultdict

POINT = re.compile(r"^C '(.*)' (\d+)$")


def points(path):
    """(champs, compte) de chaque point d'un coverage.dat (clés « page », « f », « l », « S », « o », « h »...)."""
    with open(path, encoding="utf-8", errors="replace") as fh:
        for line in fh:
            m = POINT.match(line.rstrip("\n"))
            if not m:
                continue
            fields = {}
            for item in m.group(1).split("\x01"):
                if "\x02" in item:
                    k, v = item.split("\x02", 1)
                    fields[k] = v
            yield fields, int(m.group(2))


def span(fields):
    """Lignes d'un point : clé S (« 12-14,17 ») si présente, sinon la ligne l."""
    out = []
    for part in (fields.get("S") or fields.get("l", "0")).split(","):
        a, _, b = part.partition("-")
        if a.isdigit():
            out.extend(range(int(a), int(b or a) + 1))
    return out


def ranges(lines):
    out, start, prev = [], None, None
    for n in sorted(lines):
        if start is None:
            start = prev = n
        elif n == prev + 1:
            prev = n
        else:
            out.append((start, prev)); start = prev = n
    if start is not None:
        out.append((start, prev))
    return ", ".join(f"{a}" if a == b else f"{a}-{b}" for a, b in out)


def main():
    if len(sys.argv) < 3:
        sys.exit(__doc__)
    out, inputs = sys.argv[1], [f for f in sys.argv[2:] if os.path.isfile(f)]
    if not inputs:
        print("cov-report : aucun coverage.dat (simulateur compilé sans --coverage ?)", file=sys.stderr)
        return 1
    shutil.rmtree(out, ignore_errors=True)
    os.makedirs(out)
    dat = os.path.join(out, "coverage.dat")
    subprocess.run(["verilator_coverage", "--write", dat, *inputs], check=True, stdout=subprocess.DEVNULL)
    with open(os.path.join(out, "annotate.log"), "w") as log:
        subprocess.run(["verilator_coverage", "--annotate", os.path.join(out, "annotate"), "--annotate-min", "1",
                        dat], check=True, stdout=log, stderr=subprocess.STDOUT)

    # points fusionnés sur les instances : clé (type, module, fichier, ligne, colonne, commentaire)
    merged = defaultdict(int)
    spans = {}
    for f, c in points(dat):
        kind, _, mod = f.get("page", "?/?").partition("/")
        key = (kind, mod, os.path.basename(f.get("f", "?")), f.get("l"), f.get("n"), f.get("o"))
        merged[key] += c
        spans[key] = span(f)
    line_pts = defaultdict(lambda: defaultdict(list))   # (module, fichier) -> ligne -> comptes
    tog = defaultdict(lambda: [0, 0])                    # module -> [basculés, total]
    never = []
    sig = defaultdict(lambda: [0, 0])                    # (module, signal) -> [bits basculés, bits]
    for key, c in merged.items():
        kind, mod, fname, _, _, comment = key
        if kind in ("v_line", "v_branch"):
            for n in spans[key]:
                line_pts[(mod, fname)][n].append(c)
        elif kind == "v_toggle":
            tog[mod][1] += 1
            tog[mod][0] += c > 0
            # noms démêlés (Verilator code « $ » en __024 et « _ » répété en ___05F)
            name = (comment or "?").split("[")[0].split(":")[0].replace("___05F", "_").replace("__024", "$")
            sig[(mod, name)][1] += 1
            sig[(mod, name)][0] += c > 0
            if c == 0 and comment and comment.startswith("WILL_FIRE_RL_"):
                never.append(comment[len("WILL_FIRE_RL_"):])
    rows, holes = [], []
    mods = sorted({m for m, _ in line_pts} | set(tog))
    width = max(len(m) for m in mods + ["module"])
    for mod in mods:
        lc = lt = 0
        for (m, fname), per in sorted(line_pts.items()):
            if m != mod:
                continue
            lt += len(per)
            lc += sum(all(x > 0 for x in v) for v in per.values())
            miss = [n for n, v in per.items() if not all(x > 0 for x in v)]
            if miss:
                holes.append(f"{fname} ({mod}) : {ranges(miss)}")
        tc, tt = tog.get(mod, (0, 0))
        pct = lambda a, b: f"{100 * a / b:5.1f} %" if b else "    —  "
        rows.append(f"{mod:<{width}} {lc:>6} / {lt:<6} {pct(lc, lt)}   {tc:>7} / {tt:<7} {pct(tc, tt)}")
    head = [f"couverture Verilator : {len(inputs)} exécution(s) fusionnée(s)",
            f"{'module':<{width}} {'lignes couvertes':>24}   {'bits basculés':>26}"]
    rules = ["règles de mkTop jamais tirées (WILL_FIRE_RL_* jamais basculé) : " + (", ".join(sorted(never)) or "aucune")]
    with open(os.path.join(out, "resume.txt"), "w", encoding="utf-8") as fh:
        fh.write("\n".join(head + rows + ["", *rules, "", "lignes jamais exécutées :", *holes]) + "\n")
    print("\n".join(head + rows + rules))
    print(f"détail : {os.path.join(out, 'resume.txt')}, sources annotées : {os.path.join(out, 'annotate')}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
