#!/usr/bin/env python3
"""PDK : les TEMPS du .lib (délai de propagation et pente de sortie) contre une simulation SPICE (ngspice + modèles
BSIM4 du PDK) des cellules combinatoires les plus utilisées d'une netlist.

Complète `pdk-cell-check.py` (qui ne vérifie que la FONCTION logique). Ce que ce script compare :
  .lib  : tables cell_rise / cell_fall / rise_transition / fall_transition (pente d'entrée x charge), lues dans la
          bibliothèque Liberty du coin, interpolées bilinéairement (comme le fait un outil de STA) aux points choisis ;
  SPICE : la cellule du fichier sky130_fd_sc_hd.spice (réseau de transistors, SANS parasites de dessin) avec les
          modèles BSIM4 du coin `tt` de sky130.lib.spice, à 25 C, 1,8 V ; l'entrée est une rampe linéaire dont la
          pente 20-80 % vaut la pente demandée (même définition que le .lib : seuils de délai 50 %, de pente 20/80 %),
          la sortie est chargée par une capacité.
Les autres entrées sont fixées à tous les états qui sensibilisent l'arc (la sortie change avec l'entrée) ; si le
groupe `timing` du .lib porte une condition `when`, seuls les états qui la satisfont sont simulés. Sans `when`, le
.lib donne une valeur unique pour tous ces états : elle doit tomber dans l'enveloppe [min, max] des états simulés
(écart mesuré à la borne la plus proche).

Usage : pdk-timing-check.py --spice <sky130_fd_sc_hd.spice | dossier de <cellule>.spice> --lib <tt.lib>
            --models <sky130.lib.spice> --corner tt --ngspice <bin> [--ngspice-lib <LD_LIBRARY_PATH>]
            --cells <netlist.v> [--top 10] [--only a,b] [--work DIR] [--jobs 3] [--max-states 4]
            [--tol-rel 0.25] [--tol-abs 0.010] [--mutant FACTEUR] [--plan-lib <autre.lib>] [--reuse]
  --spice   : le SPICE de schéma de la bibliothèque (sans parasites), ou un dossier de <cellule>.spice extraits du
              dessin par `pdk-timing-pex.sh` (capacités ET résistances) : c'est la référence du verdict ;
  --top     : nombre de cellules combinatoires (par nombre d'instances dans la netlist) simulées ;
  --max-states : au plus ce nombre d'états des autres entrées, régulièrement répartis, par arc sans `when` ;
  --tol-rel : tolérance relative sur |lib - spice| / spice ; --tol-abs : plancher absolu en ns (une valeur est
              acceptée si l'écart est <= max(tol-rel * spice, tol-abs)) ;
  --mutant  : contre-épreuve : le .lib de chaque cellule est faussé (toutes les valeurs x FACTEUR) et doit être
              refusé (au moins un point hors tolérance) ; code de sortie 0 seulement si toutes le sont ;
  --plan-lib : .lib qui fixe cellules, états et points (défaut : --lib) ; passer un autre coin à --lib et le coin
              tt à --plan-lib teste ce coin aux mêmes expériences (contre-épreuve « mauvais coin ») ;
  --reuse   : ne pas relancer ngspice si le deck est identique à celui déjà simulé dans --work.
Code de sortie 0 seulement si tous les points sont dans la tolérance.
"""
import argparse
import concurrent.futures as cf
import itertools
import os
import re
import statistics
import subprocess
import sys

VDD = 1.8
TEMP = 25


# --- Liberty : analyseur générique de groupes -----------------------------------------------------------------
TOK = re.compile(r'"((?:[^"\\]|\\.)*)"|([^\s(){};:,"]+)|([(){};:,])')


def lex(text):
    text = re.sub(r"/\*.*?\*/", " ", text, flags=re.S)
    text = re.sub(r"\\\s*\n", " ", text)
    for m in TOK.finditer(text):
        if m.group(1) is not None:
            yield ("s", m.group(1))
        elif m.group(2) is not None:
            yield ("w", m.group(2))
        else:
            yield ("p", m.group(3))


class G:
    def __init__(self, name, args):
        self.name, self.args, self.attrs, self.kids = name, args, {}, []


def parse_group_text(text):
    """-> liste des groupes de premier niveau du texte"""
    toks = list(lex(text))
    pos = [0]

    def peek():
        return toks[pos[0]] if pos[0] < len(toks) else (None, None)

    def take():
        pos[0] += 1
        return toks[pos[0] - 1]

    def body(g):
        while True:
            k, v = peek()
            if k is None or (k, v) == ("p", "}"):
                return
            name = take()[1]
            k2, v2 = peek()
            if (k2, v2) == ("p", ":"):
                take()
                val = []
                while peek() != ("p", ";") and peek()[0] is not None:
                    val.append(take()[1])
                if peek() == ("p", ";"):
                    take()
                g.attrs[name] = " ".join(val)
            elif (k2, v2) == ("p", "("):
                take()
                args = []
                while peek() != ("p", ")") and peek()[0] is not None:
                    t = take()
                    if t != ("p", ","):
                        args.append(t[1])
                if peek() == ("p", ")"):
                    take()
                if peek() == ("p", "{"):
                    take()
                    c = G(name, args)
                    body(c)
                    if peek() == ("p", "}"):
                        take()
                    g.kids.append(c)
                else:
                    if peek() == ("p", ";"):
                        take()
                    g.attrs[name] = args  # attribut « complexe » : index_1(...), values(...)
            else:
                pass  # ponctuation isolée

    top = G("top", [])
    body(top)
    return top.kids


def floats(strs):
    out = []
    for s in strs:
        out += [float(x) for x in s.replace("\n", " ").split(",") if x.strip()]
    return out


def cell_text(libtext, name):
    m = re.search(r'\bcell\s*\(\s*"%s"\s*\)\s*\{' % re.escape(name), libtext)
    if not m:
        return None
    i, depth = m.end(), 1
    while depth and i < len(libtext):
        c = libtext[i]
        depth += (c == "{") - (c == "}")
        i += 1
    return libtext[m.start():i]


def lib_cell(libtext, name):
    """-> dict : inputs, cap par entrée, sortie, fonction, arcs [(related, when, sens, {table: (i1, i2, valeurs)})]"""
    t = cell_text(libtext, name)
    if t is None:
        return None
    cell = parse_group_text(t)[0]
    info = {"seq": any(k.name in ("ff", "latch", "statetable") for k in cell.kids), "pins": {}, "arcs": []}
    for p in [k for k in cell.kids if k.name == "pin"]:
        pn = p.args[0]
        d = p.attrs.get("direction")
        info["pins"][pn] = {"dir": d, "fn": (p.attrs.get("function") or "").strip('"') or None,
                            "cap": float(p.attrs.get("capacitance", 0))}
        for tg in [k for k in p.kids if k.name == "timing"]:
            tt = tg.attrs.get("timing_type", "combinational")
            if tt != "combinational":
                continue
            tabs = {}
            for tb in tg.kids:
                if tb.name in ("cell_rise", "cell_fall", "rise_transition", "fall_transition"):
                    v = [floats([r]) for r in tb.attrs["values"]]
                    tabs[tb.name] = (floats(tb.attrs["index_1"]), floats(tb.attrs["index_2"]), v)
            info["arcs"].append({"out": pn, "rel": tg.attrs.get("related_pin"), "when": tg.attrs.get("when"),
                                 "sense": tg.attrs.get("timing_sense"), "tabs": tabs})
    return info


def interp(tab, x, y):
    """interpolation bilinéaire sur la table (x : pente d'entrée, y : charge), prolongée linéairement hors grille"""
    i1, i2, v = tab

    def seg(ix, z):
        k = 0
        while k < len(ix) - 2 and z > ix[k + 1]:
            k += 1
        return k, (z - ix[k]) / (ix[k + 1] - ix[k])
    a, ta = seg(i1, x)
    b, tb = seg(i2, y)
    lo = v[a][b] * (1 - tb) + v[a][b + 1] * tb
    hi = v[a + 1][b] * (1 - tb) + v[a + 1][b + 1] * tb
    return lo * (1 - ta) + hi * ta


# --- expressions Liberty (fonction, when) ---------------------------------------------------------------------
def tokens(s):
    return re.findall(r"[A-Za-z_][A-Za-z0-9_]*|[!&|^()*+']|\d", s)


def parse_expr(s):
    t = tokens(s)
    pos = [0]

    def peek():
        return t[pos[0]] if pos[0] < len(t) else None

    def nxt():
        pos[0] += 1
        return t[pos[0] - 1]

    def atom():
        x = nxt()
        if x == "!":
            return ("not", atom())
        if x == "(":
            e = orx()
            assert nxt() == ")"
            r = e
        elif x in ("0", "1"):
            r = ("const", int(x))
        else:
            r = ("var", x)
        while peek() == "'":
            nxt()
            r = ("not", r)
        return r

    def andx():
        e = atom()
        while peek() in ("&", "*") or (peek() is not None and peek() not in ("|", "+", "^", ")")):
            if peek() in ("&", "*"):
                nxt()
            e = ("and", e, atom())
        return e

    def xorx():
        e = andx()
        while peek() == "^":
            nxt()
            e = ("xor", e, andx())
        return e

    def orx():
        e = xorx()
        while peek() in ("|", "+"):
            nxt()
            e = ("or", e, xorx())
        return e

    e = orx()
    assert pos[0] == len(t), "expression non lue en entier : " + s
    return e


def ev(e, env):
    k = e[0]
    if k == "var":
        return env[e[1]]
    if k == "const":
        return e[1]
    if k == "not":
        return 1 - ev(e[1], env)
    a, b = ev(e[1], env), ev(e[2], env)
    return {"and": a & b, "or": a | b, "xor": a ^ b}[k]


# --- SPICE de la bibliothèque ---------------------------------------------------------------------------------
def spice_subckts(path, wanted):
    """-> {cellule: (broches, texte du .subckt)}"""
    out, cur, buf = {}, None, []
    for raw in open(path, encoding="utf-8", errors="replace"):
        l = raw.rstrip("\n")
        if l.lower().startswith(".subckt"):
            t = l.split()
            cur = t[1]
            buf = [l]
            pins = t[2:]
            continue
        if cur is None:
            continue
        buf.append(l)
        if l.lower().startswith(".ends"):
            if cur in wanted:
                out[cur] = (pins, "\n".join(buf))
            cur = None
    return out


# --- plan d'expériences ---------------------------------------------------------------------------------------
SLEWS = [0.03, 0.12, 0.45]  # ns, hors des noeuds de la grille du .lib (0,01 0,023 0,053 0,122 0,282 0,651 1,5)


def points(tab):
    """3 points sur des noeuds de la grille + 3 points hors grille (milieu géométrique de deux charges)"""
    i1, i2, _ = tab
    pts = [(i1[1], i2[1], "noeud"), (i1[3], i2[3], "noeud"), (i1[5], i2[5], "noeud")]
    for s, a in zip(SLEWS, (1, 3, 5)):
        pts.append((s, (i2[a] * i2[a + 1]) ** 0.5, "hors-grille"))
    return pts


def sensitizing(info, out, rel, when):
    """états des autres entrées pour lesquels la sortie dépend de `rel` (et qui satisfont `when`) ->
    liste de (état, sens) ; sens = +1 si la sortie monte quand l'entrée monte, -1 sinon"""
    ins = [p for p, d in info["pins"].items() if d["dir"] == "input"]
    fn = parse_expr(info["pins"][out]["fn"])
    wn = parse_expr(when) if when else None
    res = []
    others = [p for p in ins if p != rel]
    for a in itertools.product((0, 1), repeat=len(others)):
        env = dict(zip(others, a))
        if wn is not None:
            envw = dict(env)
            envw[rel] = 0  # une condition `when` ne doit pas dépendre de la broche d'entrée elle-même
            if ev(wn, envw) != 1:
                continue
        e0 = ev(fn, dict(env, **{rel: 0}))
        e1 = ev(fn, dict(env, **{rel: 1}))
        if e0 != e1:
            res.append((env, +1 if e1 == 1 else -1))
    return res


def spread(lst, k):
    """au plus k éléments de lst, régulièrement répartis, premier et dernier compris"""
    if len(lst) <= k:
        return lst
    return [lst[round(i * (len(lst) - 1) / (k - 1))] for i in range(k)]


def build_jobs(info, cellname, max_states):
    """liste d'expériences : un « job » = (arc, état, sens, point) ; une copie de la cellule par job"""
    jobs = []
    for ai, arc in enumerate(info["arcs"]):
        if not arc["tabs"] or arc["rel"] not in info["pins"]:
            continue
        ref = arc["tabs"].get("cell_rise") or arc["tabs"].get("cell_fall")
        sts = [(env, sense) for env, sense in sensitizing(info, arc["out"], arc["rel"], arc["when"])
               # un groupe `timing` positive_/negative_unate ne décrit que ce sens (xnor, mux : un groupe par sens)
               if not ((arc["sense"] == "positive_unate" and sense < 0) or (arc["sense"] == "negative_unate" and sense > 0))]
        for env, sense in spread(sts, max_states):
            for pt in points(ref):
                jobs.append({"arc": arc, "ai": ai, "env": env, "sense": sense, "pt": pt})
    return jobs


# --- simulation -----------------------------------------------------------------------------------------------
T1, T2, TSTOP = 5.0, 30.0, 55.0  # ns : front montant, front descendant, fin


def deck(cellname, pins, sub, jobs, info, models, corner, spice):
    out = [info_line for info_line in ["* pdk-timing-check : %s" % cellname]]
    out.append(".lib %s %s" % (models, corner))
    out.append(".option scale=1.0e-6")
    out.append(".temp %g" % TEMP)
    out.append("Vdd vpwr 0 %g" % VDD)
    outpin = [p for p in pins if info["pins"].get(p, {}).get("dir") == "output"][0]
    for k, j in enumerate(jobs):
        slew, load, _ = j["pt"]
        T = slew / 0.6  # rampe 0 -> VDD dont la pente 20-80 % vaut `slew`
        pw = "PWL(0 0 %gn 0 %gn %g %gn %g %gn 0)" % (T1, T1 + T, VDD, T2, VDD, T2 + T)
        out.append("Vin%d in%d 0 %s" % (k, k, pw))
        conn = []
        for p in pins:
            if p == "VGND" or p == "VNB":
                conn.append("0")
            elif p == "VPWR" or p == "VPB":
                conn.append("vpwr")
            elif p == j["arc"]["rel"]:
                conn.append("in%d" % k)
            elif p == outpin:
                conn.append("out%d" % k)
            else:
                conn.append("vpwr" if j["env"][p] else "0")
        out.append("X%d %s %s" % (k, " ".join(conn), cellname))
        out.append("Cl%d out%d 0 %gp" % (k, k, load))
    out.append(sub)
    out.append(".tran 5p %gn" % TSTOP)
    out.append(".control")
    out.append("set wr_singlescale")
    out.append("set wr_vecnames")
    out.append("run")
    out.append("wrdata wave.txt " + " ".join("v(out%d)" % k for k in range(len(jobs))))
    out.append(".endc")
    out.append(".end")
    return "\n".join(out) + "\n"


def crossing(ts, vs, level, rising, t0):
    """premier instant >= t0 où la courbe franchit `level` dans le sens demandé (interpolation linéaire)"""
    for i in range(1, len(ts)):
        if ts[i] < t0:
            continue
        a, b = vs[i - 1], vs[i]
        if rising and a < level <= b or (not rising) and a > level >= b:
            return ts[i - 1] + (ts[i] - ts[i - 1]) * (level - a) / (b - a)
    return None


def read_wave(path, n):
    rows = [l.split() for l in open(path) if l.strip()]
    head, data = rows[0], rows[1:]
    cols = list(zip(*[[float(x) for x in r] for r in data]))
    assert len(cols) == n + 1, "colonnes lues : %d, attendues %d" % (len(cols), n + 1)
    return [t * 1e9 for t in cols[0]], [list(c) for c in cols[1:]]  # temps en ns


def simulate(cellname, pins, sub, jobs, info, args, work):
    d = os.path.join(work, cellname)
    os.makedirs(d, exist_ok=True)
    text = deck(cellname, pins, sub, jobs, info, args.models, args.corner, args.spice)
    old = os.path.join(d, "t.cir")
    same = os.path.exists(old) and open(old).read() == text
    open(old, "w").write(text)
    env = dict(os.environ)
    env["LD_LIBRARY_PATH"] = args.ngspice_lib or env.get("LD_LIBRARY_PATH", "")
    if args.reuse and same and os.path.exists(os.path.join(d, "wave.txt")):
        pass
    else:
      with open(os.path.join(d, "ngspice.log"), "w") as log:
        subprocess.run([args.ngspice, "-b", "t.cir"], cwd=d, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    ts, waves = read_wave(os.path.join(d, "wave.txt"), len(jobs))
    res = []
    for j, w in zip(jobs, waves):
        slew, load, kind = j["pt"]
        T = slew / 0.6
        meas = {}
        for edge, t_start in (("in_rise", T1), ("in_fall", T2)):
            t50 = t_start + T / 2
            out_rises = (j["sense"] > 0) == (edge == "in_rise")
            win = [t for t in ts]
            c50 = crossing(ts, w, 0.5 * VDD, out_rises, t_start)
            if out_rises:
                c20, c80 = crossing(ts, w, 0.2 * VDD, True, t_start), crossing(ts, w, 0.8 * VDD, True, t_start)
            else:
                c20, c80 = crossing(ts, w, 0.2 * VDD, False, t_start), crossing(ts, w, 0.8 * VDD, False, t_start)
            if None in (c50, c20, c80):
                meas[edge] = None
                continue
            meas[edge] = {"rises": out_rises, "delay": c50 - t50, "slew": abs(c80 - c20)}
        res.append((j, meas))
    return res


# --- comparaison ----------------------------------------------------------------------------------------------
def tol_ok(lib, sim, args):
    return abs(lib - sim) <= max(args.tol_rel * abs(sim), args.tol_abs)


def compare(cellname, info, results, args, mut=1.0):
    """info : la bibliothèque TESTÉE (les jobs viennent du plan, arcs repérés par leur rang `ai`)"""
    """-> lignes (arc, quantité, point, lib, sim_min, sim_max, écart%, ok) groupées par arc/point/quantité"""
    groups = {}
    for j, meas in results:
        for edge, m in meas.items():
            if m is None:
                groups.setdefault(("ECHEC", j["ai"], edge, j["pt"]), []).append(None)
                continue
            for qty, tabname in (("delai", "cell_rise" if m["rises"] else "cell_fall"),
                                 ("pente", "rise_transition" if m["rises"] else "fall_transition")):
                key = (j["arc"]["rel"], j["arc"]["when"] or "-", "sortie_" + ("monte" if m["rises"] else "descend"),
                       qty, j["pt"], j["ai"], tabname)
                groups.setdefault(key, []).append(m["delay" if qty == "delai" else "slew"])
    lines = []
    for key, vals in sorted(groups.items(), key=lambda kv: str(kv[0][:5])):
        if key[0] == "ECHEC":
            lines.append(("ECHEC", key))
            continue
        rel, when, edge, qty, pt, aid, tabname = key
        arc = info["arcs"][aid]
        tab = arc["tabs"].get(tabname)
        if tab is None:
            continue
        lib = interp(tab, pt[0], pt[1]) * mut
        lo, hi = min(vals), max(vals)
        ref = lo if lib < lo else hi if lib > hi else lib
        gap = lib - ref
        ok = tol_ok(lib, ref, args)
        lines.append((rel, when, edge, qty, pt, lib, lo, hi, gap, ok, len(vals)))
    return lines


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--spice", required=True, help="sky130_fd_sc_hd.spice (schéma) ou dossier de <cellule>.spice (extraction)")
    ap.add_argument("--lib", required=True)
    ap.add_argument("--models", required=True, help="sky130.lib.spice")
    ap.add_argument("--corner", default="tt")
    ap.add_argument("--ngspice", required=True)
    ap.add_argument("--ngspice-lib", default=None, help="valeur de LD_LIBRARY_PATH pour ngspice")
    ap.add_argument("--cells", required=True, help="netlist Verilog dont on compte les instances")
    ap.add_argument("--plan-lib", default=None, help="bibliothèque qui fixe cellules, états et points (défaut : --lib) ; "
                    "sert aux contre-épreuves : un autre coin passé à --lib est testé aux mêmes expériences")
    ap.add_argument("--max-states", type=int, default=4, help="états de sensibilisation simulés par arc sans `when`")
    ap.add_argument("--top", type=int, default=10)
    ap.add_argument("--only", default=None)
    ap.add_argument("--work", default="pdk-timing-work")
    ap.add_argument("--tol-rel", type=float, default=0.25)
    ap.add_argument("--tol-abs", type=float, default=0.010)
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--mutant", type=float, default=None)
    ap.add_argument("--reuse", action="store_true", help="ne pas relancer ngspice si wave.txt existe (re-analyse)")
    ap.add_argument("--vdd", type=float, default=1.8, help="tension d'alimentation (V) du coin simulé")
    ap.add_argument("--temp", type=float, default=25, help="température (C) du coin simulé")
    args = ap.parse_args()
    global VDD, TEMP
    VDD, TEMP = args.vdd, args.temp

    libtext = open(args.plan_lib or args.lib, encoding="utf-8", errors="replace").read()
    testtext = open(args.lib, encoding="utf-8", errors="replace").read()
    net = open(args.cells, encoding="utf-8", errors="replace").read()
    counts = {}
    for m in re.finditer(r"^\s*(sky130_fd_sc_hd__\w+)\s", net, flags=re.M):
        counts[m.group(1)] = counts.get(m.group(1), 0) + 1
    ranked, skipped = [], []
    for n, c in sorted(counts.items(), key=lambda kv: -kv[1]):
        info = lib_cell(libtext, n)
        if info is None or info["seq"] or not info["arcs"]:
            skipped.append((n, c))
            continue
        ranked.append((n, c, info))
    print("Cellules de %s : %d types, %d instances ; combinatoires avec arcs de délai : %d types"
          % (args.cells, len(counts), sum(counts.values()), len(ranked)))
    print("Écartées (séquentielles, remplissage, découplage, diodes, sans arc) : "
          + ", ".join("%s (%d)" % (n.replace("sky130_fd_sc_hd__", ""), c) for n, c in skipped))
    total_comb = sum(c for _, c, _ in ranked)
    print("Classement des cellules combinatoires par nombre d'instances :")
    for i, (n, c, _) in enumerate(ranked[:max(args.top, 15)]):
        print("  %2d. %-40s %6d (%4.1f %% des combinatoires)%s" % (i + 1, n, c, 100.0 * c / total_comb,
                                                                  "  <- simulée" if i < args.top else ""))
    sel = ranked[:args.top]
    if args.only:
        want = set(args.only.split(","))
        sel = [r for r in ranked if r[0].replace("sky130_fd_sc_hd__", "") in want]
    if os.path.isdir(args.spice):  # un fichier <cellule>.spice par cellule (sortie de pdk-timing-pex.sh)
        subs = {}
        for n, _, _ in sel:
            subs.update(spice_subckts(os.path.join(args.spice, n + ".spice"), {n}))
    else:
        subs = spice_subckts(args.spice, {n for n, _, _ in sel})
    os.makedirs(args.work, exist_ok=True)

    def run(item):
        n, c, info = item
        jobs = build_jobs(info, n, args.max_states)
        pins, sub = subs[n]
        return n, info, simulate(n, pins, sub, jobs, info, args, args.work)

    results = []
    with cf.ThreadPoolExecutor(max_workers=args.jobs) as ex:
        for r in ex.map(run, sel):
            results.append((r[0], lib_cell(testtext, r[0]), r[2]))

            print("simulée : %s (%d expériences)" % (r[0], len(r[2])), flush=True)

    rc = 0
    allgaps = []
    mutrefused = 0
    print()
    for n, info, res in results:
        lines = compare(n, info, res, args)
        for ln in lines:
            if ln[0] == "ECHEC":
                print("ECHEC mesure", n, ln[1][2:4])
                rc = 1
                continue
            rel, when, edge, qty, pt, lib, lo, hi, gap, ok, ns = ln
            ref = lo if lib < lo else hi if lib > hi else lib
            pct = 100.0 * gap / ref if ref else 0.0
            allgaps.append((abs(pct), abs(gap), n, rel, when, edge, qty, pt, lib, lo, hi, ok))
            print("%s %-32s %-3s %-26s %-17s %-5s s=%.3f c=%.4f %-11s lib %.4f spice [%.4f, %.4f] écart %+.1f %% (%+.1f ps)"
                  % ("OK    " if ok else "HORS  ", n.replace("sky130_fd_sc_hd__", ""), rel, when[:26], edge, qty, pt[0], pt[1],
                     pt[2], lib, lo, hi, pct, gap * 1000))
            if not ok:
                rc = 1
        if args.mutant is not None:
            # lib faussé : toutes les valeurs x FACTEUR ; la cellule est « refusée » si au moins un point sort de la tolérance
            bad = [l for l in compare(n, info, res, args, mut=args.mutant) if l[0] != "ECHEC" and not l[9]]
            print("MUTANT %-32s facteur %.2f : %d points refusés sur %d" % (n, args.mutant, len(bad), len(lines)))
            if bad:
                mutrefused += 1
    print()
    if args.mutant is not None:
        print("RESUME MUTANT : %d cellules faussées sur %d refusées" % (mutrefused, len(results)))
        sys.exit(0 if mutrefused == len(results) else 1)
    pcts = [g[0] for g in allgaps]
    print("RESUME : %d points (cellules : %d) ; écart relatif max %.1f %%, médian %.1f %%, moyen %.1f %% ; écart absolu max %.1f ps"
          % (len(pcts), len(results), max(pcts), statistics.median(pcts), statistics.mean(pcts), max(g[1] for g in allgaps) * 1000))
    for q in ("delai", "pente"):
        p = [g[0] for g in allgaps if g[6] == q]
        print("  %-5s : %d points, max %.1f %%, médian %.1f %%" % (q, len(p), max(p), statistics.median(p)))
    for kind in ("noeud", "hors-grille"):
        p = [g[0] for g in allgaps if g[7][2] == kind]
        print("  points %-11s : %d, max %.1f %%, médian %.1f %%" % (kind, len(p), max(p), statistics.median(p)))
    percell = {}
    for g in allgaps:
        percell.setdefault(g[2], []).append(g)
    for n, gs in percell.items():
        bad = sum(1 for g in gs if not g[11])
        print("  %-36s max %5.1f %%  médian %5.1f %%  hors tolérance %d/%d"
              % (n, max(g[0] for g in gs), statistics.median(g[0] for g in gs), bad, len(gs)))
    print("tolérance : écart <= max(%.0f %% x spice, %g ps)" % (100 * args.tol_rel, 1000 * args.tol_abs))
    sys.exit(rc)


main()
