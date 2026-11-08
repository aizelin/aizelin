#!/usr/bin/env python3
"""PDK : la fonction logique que la bibliothèque Liberty attribue à chaque cellule standard utilisée est celle du
réseau de transistors du fichier SPICE de la même cellule (analyse « niveau interrupteur », sans simulateur SPICE).

Chaîne visée : synthèse (Yosys/ABC lisent le .lib) -> netlist de cellules -> LVS (netlist de cellules ≡ dessin, via
le SPICE des cellules) ; le maillon « le .lib décrit bien ce que fait le SPICE » n'était pas contrôlé. Il l'est ici
pour la FONCTION LOGIQUE des cellules combinatoires (pas leurs temps, ni les cellules séquentielles).

Modèle : pfet passant si sa grille vaut 0, nfet passant si elle vaut 1 ; un nœud vaut 1 s'il est relié à VPWR par
des transistors passants et ne peut pas l'être à VGND, 0 dans le cas symétrique, Z s'il n'est relié à rien, X sinon
(grille inconnue). Point fixe sur les nœuds internes. Les cellules à trois états sont comparées là où la sortie est
active ; ailleurs elle doit être Z.

Usage : pdk-cell-check.py <sky130_fd_sc_hd.spice> <fichier.lib> [<autre.lib> ...] --cells <liste|netlist.v> [--mutant]
  --cells : fichier texte (un nom par mot) ou netlist Verilog : les noms sky130_fd_sc_hd__* y sont relevés.
  --mutant : contre-épreuve, une copie de chaque cellule combinatoire dont un transistor est inversé (nfet<->pfet)
             doit être refusée ; code de sortie 0 seulement si toutes le sont.
Code de sortie 0 seulement si toutes les cellules combinatoires testées concordent (et aucune n'est ignorée sans
être listée).
"""
import itertools
import re
import sys

VDD, GND = "VPWR", "VGND"


def parse_spice(path):
    cells, cur = {}, None
    cont = None
    for raw in open(path, encoding="utf-8", errors="replace"):
        line = raw.rstrip("\n")
        if line.startswith("+") and cont is not None:
            cont += " " + line[1:].strip()
            continue
        if cont is not None:
            handle(cells, cur_ref, cont)
            cont = None
        if not line.strip() or line.startswith("*"):
            continue
        low = line.lower()
        if low.startswith(".subckt"):
            t = line.split()
            cur = {"pins": t[2:], "fets": [], "other": []}
            cells[t[1]] = cur
            cur_ref = cur
        elif low.startswith(".ends"):
            cur = None
        elif cur is not None:
            cont = line.strip()
            cur_ref = cur
    if cont is not None:
        handle(cells, cur_ref, cont)
    return cells


def handle(cells, cur, line):
    t = line.split()
    if not t:
        return
    if t[0][0] in "Xx" and len(t) >= 6 and re.search(r"(nfet|pfet)", t[5]):
        kind = "n" if "nfet" in t[5] else "p"
        d, g, s, b = t[1:5]
        cur["fets"].append((kind, d, g, s))
    else:
        cur["other"].append(t[0] + " " + (t[5] if len(t) > 5 else ""))


def norm(n):
    return {"VPB": VDD, "VNB": GND}.get(n, n)


def evaluate(cell, inputs, assign):
    """nœuds -> 0/1/'X'/'Z' pour une affectation des entrées"""
    val = {VDD: 1, GND: 0}
    for p, v in zip(inputs, assign):
        val[p] = v
    fets = [(k, norm(d), norm(g), norm(s)) for (k, d, g, s) in cell["fets"]]
    nodes = {n for f in fets for n in (f[1], f[3])} | {f[2] for f in fets}
    for n in nodes:
        val.setdefault(n, "X")
    for _ in range(64):
        def state(f):
            k, d, g, s = f
            gv = val[g]
            if gv == "X" or gv == "Z":
                return "U"
            on = (gv == 1) if k == "n" else (gv == 0)
            return "ON" if on else "OFF"
        st = [state(f) for f in fets]
        new = dict(val)
        for n in nodes:
            if n in (VDD, GND) or n in inputs:
                continue
            reach = {}
            for src, tag in ((VDD, 1), (GND, 0)):
                for definite in (True, False):
                    seen, todo = {src}, [src]
                    while todo:
                        x = todo.pop()
                        for f, s_ in zip(fets, st):
                            if s_ == "OFF" or (definite and s_ == "U"):
                                continue
                            _, d, _, s = f
                            for a, b in ((d, s), (s, d)):
                                if a == x and b not in seen and b not in (VDD, GND):
                                    seen.add(b); todo.append(b)
                                elif a == x and b in (VDD, GND) and b != src:
                                    pass  # court-circuit éventuel : vu comme conflit au nœud d'origine
                    reach[(tag, definite)] = seen
            d1, d0 = n in reach[(1, True)], n in reach[(0, True)]
            p1, p0 = n in reach[(1, False)], n in reach[(0, False)]
            if d1 and not p0:
                new[n] = 1
            elif d0 and not p1:
                new[n] = 0
            elif not p1 and not p0:
                new[n] = "Z"
            else:
                new[n] = "X"
        if new == val:
            break
        val = new
    return val


# --- Liberty -----------------------------------------------------------------------------------------------
def parse_lib(path):
    text = open(path, encoding="utf-8", errors="replace").read()
    out = {}
    for m in re.finditer(r'\bcell\s*\(\s*"([^"]+)"\s*\)\s*\{', text):
        name = m.group(1)
        i, depth = m.end(), 1
        while depth and i < len(text):
            c = text[i]
            depth += (c == "{") - (c == "}")
            i += 1
        body = text[m.end():i]
        info = {"seq": bool(re.search(r"\b(ff|latch|statetable)\s*\(", body)), "pins": {}, "inputs": []}
        for pm in re.finditer(r'\bpin\s*\(\s*"([^"]+)"\s*\)\s*\{', body):
            j, d = pm.end(), 1
            while d and j < len(body):
                d += (body[j] == "{") - (body[j] == "}")
                j += 1
            pb = body[pm.end():j]
            # ne garder que les attributs de premier niveau de la broche
            top, d = [], 0
            for ch in pb:
                if ch == "{":
                    d += 1
                elif ch == "}":
                    d -= 1
                elif d == 0:
                    top.append(ch)
            top = "".join(top)
            dr = re.search(r"direction\s*:\s*\"?(\w+)", top)
            fn = re.search(r'\bfunction\s*:\s*"([^"]*)"', top)
            ts = re.search(r'\bthree_state\s*:\s*"([^"]*)"', top)
            info["pins"][pm.group(1)] = (dr.group(1) if dr else None, fn.group(1) if fn else None,
                                         ts.group(1) if ts else None)
        out[name] = info
    return out


def tokens(s):
    return re.findall(r"[A-Za-z_][A-Za-z0-9_]*|[!&|^()*+']|\d", s)


def parse_expr(s):
    """Liberty : ! ou ' (non), & ou * ou juxtaposition (et), | ou + (ou), ^ (xor)"""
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
            nxt(); r = ("not", r)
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
            nxt(); e = ("xor", e, andx())
        return e

    def orx():
        e = xorx()
        while peek() in ("|", "+"):
            nxt(); e = ("or", e, xorx())
        return e

    e = orx()
    assert pos[0] == len(t), "expression Liberty non lue en entier : " + s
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


def check_cell(name, sp, lib, mutate=None):
    """-> (statut, détail). statut : OK, ECART, IGNORE ; mutate = indice du transistor inversé (nfet<->pfet)"""
    cell = sp[name]
    if mutate is not None:
        cell = dict(cell)
        f = list(cell["fets"])
        k, d, g, s = f[mutate]
        f[mutate] = ("p" if k == "n" else "n", d, g, s)
        cell["fets"] = f
    li = lib.get(name)
    if li is None:
        return "IGNORE", "absente du .lib"
    if li["seq"]:
        return "IGNORE", "séquentielle (non couverte)"
    if cell["other"] and not cell["fets"]:
        return "IGNORE", "pas de transistors : " + ",".join(cell["other"][:2])
    ins = [p for p, (dr, fn, ts) in li["pins"].items() if dr == "input"]
    outs = {p: (fn, ts) for p, (dr, fn, ts) in li["pins"].items() if dr in ("output", "inout") and fn}
    if not outs:
        return "IGNORE", "aucune sortie avec fonction (remplissage, découplage, diode…)"
    bad = []
    for assign in itertools.product((0, 1), repeat=len(ins)):
        env = dict(zip(ins, assign))
        val = evaluate(cell, ins, assign)
        for p, (fn, ts) in outs.items():
            exp = ev(parse_expr(fn), env)
            if ts is not None and ev(parse_expr(ts), env) == 1:
                exp = "Z"
            if val.get(p) != exp:
                bad.append((p, assign, val.get(p), exp))
    if bad:
        return "ECART", "%d affectations, ex. sortie %s entrées %s : SPICE %s, Liberty %s" % ((len(bad),) + bad[0])
    return "OK", "%d entrées, %d sorties, %d affectations" % (len(ins), len(outs), 2 ** len(ins))


def main():
    args = [a for a in sys.argv[1:] if not a.startswith("--")]
    mut = "--mutant" in sys.argv
    if "--cells" not in sys.argv:
        sys.exit(__doc__)
    ci = sys.argv.index("--cells")
    cellsrc = sys.argv[ci + 1]
    args = [a for a in args if a != cellsrc]
    sp = parse_spice(args[0])
    libs = [parse_lib(p) for p in args[1:]]
    txt = open(cellsrc, encoding="utf-8", errors="replace").read()
    names = sorted(set(re.findall(r"sky130_fd_sc_hd__\w+", txt)))
    rc, cnt, tot_m = 0, {"OK": 0, "ECART": 0, "IGNORE": 0}, [0, 0]
    for n in names:
        if n not in sp:
            print("IGNORE %-40s absente du SPICE" % n); cnt["IGNORE"] += 1
            continue
        if mut:
            # contre-épreuve : chaque transistor inversé à tour de rôle ; la cellule est « couverte » si au moins
            # une inversion est refusée (une inversion peut être sans effet : transistor en série hors de portée)
            st0, _ = check_cell(n, sp, libs[0])
            if st0 != "OK":
                continue
            nf = len(sp[n]["fets"]); refused = sum(check_cell(n, sp, libs[0], mutate=i)[0] == "ECART" for i in range(nf))
            print("%s %-40s %d/%d inversions refusées" % ("MUTANT-REFUSE" if refused else "MUTANT-ACCEPTE", n, refused, nf))
            cnt["OK" if refused else "ECART"] += 1
            tot_m[0] += nf; tot_m[1] += refused
            if not refused:
                rc = 1
            continue
        for li, lp in enumerate(libs):
            st, det = check_cell(n, sp, lp)
            if st == "IGNORE" and li > 0:
                continue
            print("%s %-40s lib%d %s" % (st, n, li, det)); cnt[st] += 1
            if st == "ECART":
                rc = 1
    if mut:
        print("transistors inversés : %d, refusés : %d" % tuple(tot_m))
    print("RESUME :", cnt, "(mutant)" if mut else "")
    sys.exit(rc)


main()
