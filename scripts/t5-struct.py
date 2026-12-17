#!/usr/bin/env python3
"""T5 : la netlist placée-routée de nextpnr-ecp5 calcule les mêmes fonctions que la netlist de Yosys qu'il a reçue.

Méthode : pas de SAT. Chaque fil des deux netlists est ramené à une forme canonique partagée (table de vérité sur des
fils déjà canoniques : constantes propagées, entrées en double fusionnées, entrées sans effet retirées, entrées
triées), les feuilles étant les sorties des bascules, des blocs RAM et des multiplieurs (appariés par nom) et les
broches d'entrée. Deux fils de même forme canonique calculent la même fonction des feuilles. On compare, des deux
côtés : pour chaque bascule, la donnée, la validation, la remise à zéro et l'horloge vues après leurs
multiplexeurs, et ses paramètres ; pour chaque bloc RAM et multiplieur, chaque broche d'entrée et les paramètres ;
chaque broche de sortie. La méthode est correcte (formes égales => fonctions égales) mais incomplète : nextpnr ne
fait ici que permuter des entrées de LUT, absorber des constantes et regrouper les cellules, ce que la forme
canonique efface ; un écart demande un examen (scripts/t5-cone.py).

Sémantique des cellules : celle de verif/t5/ecp5_comb_map.v, verif/t5/ecp5_ff.v et scripts/t5-prep.py (relevée sur
nextpnr-0.6 et la base de Project Trellis). Elle reste une hypothèse sur ce que fait la puce, de même que : une
broche LSR non connectée est inactive (nextpnr déconnecte les remises à zéro constantes ; le nombre de bascules
concernées est affiché). Non couvert : l'état
initial des bascules, le contenu initial des blocs RAM (paramètres comparés seulement), le temps.

Usage : t5-struct.py <system.json de Yosys> <routed.json de nextpnr> [--mutant NOM]
        NOM : initval, permute, sd, regset, clkmux, cemux (altère la netlist routée ; le contrôle doit alors échouer)
Code de sortie 0 si aucun écart.
OUTILS : si $OUTILS/nextpnr-netlist-check existe (défaut ../outils à côté du dépôt), le contrôle lui est délégué
(mêmes arguments ; --mutant accepte aussi bbparam, bbpin, all) ; OUTILS=interne garde le contrôle de ce fichier.
"""
import collections
import json
import sys

C0, C1 = 0, 1
table = {}          # (tt, enfants) ou feuille -> identifiant
errors = []
FF_PARAMS = {"CLKMUX": "CLK", "LSRMUX": "LSR", "REGSET": "RESET", "SRMODE": "LSR_OVER_CE",
             "LSRMODE": "LSR", "GSR": "ENABLED", "CEMUX": "1"}
DP_CTRL = ["CLKA", "CLKB", "WEA", "WEB", "RSTA", "RSTB", "CEA", "CEB", "OCEA", "OCEB",
           "CSA0", "CSA1", "CSA2", "CSB0", "CSB1", "CSB2"]
DP_ONE = {"CEA", "CEB", "OCEA", "OCEB"}


def err(msg):
    errors.append(msg)


def ident(key):
    i = table.get(key)
    if i is None:
        i = len(table) + 2
        table[key] = i
    return i


def leaf(*key):
    return ident(("leaf",) + key)


def mk(tt, kids):
    """nœud canonique de la fonction tt (bit m de tt = valeur pour l'affectation m, enfant i = bit i de m)"""
    uniq = sorted({k for k in kids if k > C1})
    pos = {k: i for i, k in enumerate(uniq)}
    n = len(uniq)
    src = [(-1 - k) if k <= C1 else pos[k] for k in kids]      # -1 : constante 0, -2 : constante 1
    new = 0
    for m in range(1 << n):
        idx = 0
        for p, s in enumerate(src):
            bit = (m >> s) & 1 if s >= 0 else (-1 - s)
            idx |= bit << p
        new |= ((tt >> idx) & 1) << m
    # entrées sans effet
    i = 0
    while i < n:
        lo = hi = 0
        j = 0
        for m in range(1 << n):
            if not (m >> i) & 1:
                lo |= ((new >> m) & 1) << j
                hi |= ((new >> (m | (1 << i))) & 1) << j
                j += 1
        if lo == hi:
            new = lo
            uniq.pop(i)
            n -= 1
        else:
            i += 1
    if n == 0:
        return C1 if new & 1 else C0
    if n == 1 and new == 0b10:
        return uniq[0]
    return ident((new, tuple(uniq)))


def NOT(a):
    return mk(0b01, [a])


def MUX(d0, d1, s):
    return mk(0xCA, [d0, d1, s])


def pval(v):
    if isinstance(v, int):
        return str(v)
    return v.rstrip()


def bits_of(v, width):
    v = pval(v)
    if set(v) <= {"0", "1"}:
        return int(v, 2)
    raise ValueError("paramètre non binaire : %r" % v)


def lut_tt(init, inject, mode):
    """tables de (somme/sortie, retenue) sur les entrées A, B, C, D, CIN (5 entrées) ; mode 'L' : LUT simple"""
    s = c = 0
    for m in range(32):
        a4 = m & 15
        cin = (m >> 4) & 1
        l4 = (init >> a4) & 1
        l2 = (init >> (a4 & 3)) & 1
        if mode == "L":
            sv, cv = l4, 0
        else:
            gcin = 0 if inject else cin
            gl2 = 0 if inject else l2
            sv = l4 ^ gcin
            cv = ((1 - l4) & gl2) | (l4 & cin)
        s |= sv << m
        c |= cv << m
    return s, c


class Side:
    def __init__(self, name, mod):
        self.name = name
        self.mod = mod
        self.cells = mod["cells"]
        self.memo = {}
        self.nx = 0
        self.nundriven = 0
        self.nlsr = 0
        self.driver = {}
        self.port_of = {}
        for pn, p in mod.get("ports", {}).items():
            for i, b in enumerate(p["bits"]):
                if isinstance(b, int):
                    self.port_of[b] = (pn, i, p["direction"])
        self.io_out = {}
        for cn, c in self.cells.items():
            dirs = c.get("port_directions", {})
            for p, bits in c["connections"].items():
                if dirs.get(p) == "output":
                    for i, b in enumerate(bits):
                        if isinstance(b, int):
                            self.driver[b] = (cn, p, i)
            if c["type"] == "TRELLIS_IO" and pval(c["parameters"].get("DIR", "INPUT")) != "INPUT":
                for b in c["connections"].get("B", []):
                    self.io_out[b] = cn

    def pin(self, cn, p, i=0):
        """clé d'une broche d'entrée (None si non connectée)"""
        bits = self.cells[cn]["connections"].get(p) or []
        return bits[i] if i < len(bits) else None

    # ---- dépendances et construction, par clé (bit entier, constante, ou clé interne) ----
    def deps(self, key):
        if not isinstance(key, int):
            if isinstance(key, tuple) and key[0] == "c0":
                cn = key[1]
                return [self.pin(cn, p) for p in ("A0", "B0", "C0", "D0", "CIN")]
            return []
        d = self.driver.get(key)
        if d is None:
            return []
        cn, p, _ = d
        c = self.cells[cn]
        t = c["type"]
        if t == "LUT4":
            return [self.pin(cn, x) for x in "ABCD"]
        if t == "PFUMX":
            return [self.pin(cn, x) for x in ("BLUT", "ALUT", "C0")]
        if t == "L6MUX21":
            return [self.pin(cn, x) for x in ("D0", "D1", "SD")]
        if t == "CCU2C":
            if p == "S0":
                return [self.pin(cn, x) for x in ("A0", "B0", "C0", "D0", "CIN")]
            return [self.pin(cn, x) for x in ("A1", "B1", "C1", "D1")] + [("c0", cn)]
        if t == "TRELLIS_COMB":
            if p in ("F", "FCO"):
                return [self.pin(cn, x) for x in ("A", "B", "C", "D", "FCI")]
            cc = c["connections"]
            if cc.get("FXA") or cc.get("FXB"):
                return [self.pin(cn, x) for x in ("FXA", "FXB", "M")]
            return [self.pin(cn, x) for x in ("A", "B", "C", "D", "FCI", "F1", "M")]
        if t == "TRELLIS_IO":
            return []
        if t == "DCCA":
            return [self.pin(cn, "CLKI")]
        return []

    def build(self, key, v):
        if key is None:
            raise KeyError("None")
        if not isinstance(key, int):
            if key == "0":
                return C0
            if key == "1":
                return C1
            if isinstance(key, tuple) and key[0] == "c0":
                c = self.cells[key[1]]
                init = bits_of(c["parameters"]["INIT0"], 16)
                inj = pval(c["parameters"].get("INJECT1_0", "YES")) == "YES"
                return mk(lut_tt(init, inj, "C")[1], v)
            self.nx += 1
            return leaf("x", self.name, self.nx)
        d = self.driver.get(key)
        if d is None:
            po = self.port_of.get(key)
            if po and po[2] in ("input", "inout") and key not in self.io_out:
                return leaf("in", po[0], po[1])
            self.nundriven += 1
            return leaf("nondriven", self.name, key)
        cn, p, i = d
        c = self.cells[cn]
        t = c["type"]
        par = c.get("parameters", {})
        if t == "TRELLIS_FF":
            return leaf("ff", cn)
        if t in ("DP16KD", "MULT18X18D"):
            return leaf("bb", cn, p, i)
        if t == "LUT4":
            return mk(bits_of(par["INIT"], 16), v)
        if t in ("PFUMX", "L6MUX21"):
            return mk(0xCA, v)
        if t == "CCU2C":
            if p == "S0":
                init = bits_of(par["INIT0"], 16)
                inj = pval(par.get("INJECT1_0", "YES")) == "YES"
                return mk(lut_tt(init, inj, "C")[0], v)
            init = bits_of(par["INIT1"], 16)
            inj = pval(par.get("INJECT1_1", "YES")) == "YES"
            s, co = lut_tt(init, inj, "C")
            return mk(s if p == "S1" else co, v)
        if t == "TRELLIS_COMB":
            mode = pval(par.get("MODE", "LOGIC"))
            init = bits_of(par.get("INITVAL", "0"), 16)
            inj = pval(par.get("CCU2_INJECT1", "YES")) == "YES"
            s, co = lut_tt(init, inj, "C" if mode == "CCU2" else "L")
            if p == "F":
                return mk(s, v)
            if p == "FCO":
                return mk(co, v) if mode == "CCU2" else C0
            if p == "OFX":
                cc = c["connections"]
                if cc.get("FXA") or cc.get("FXB"):
                    return MUX(v[0], v[1], v[2])
                return MUX(mk(s, v[:5]), v[5], v[6])
        if t == "TRELLIS_IO":
            if pval(par.get("DIR", "INPUT")) == "INPUT" and p == "O":
                b = self.pin(cn, "B")
                po = self.port_of.get(b)
                if po:
                    return leaf("in", po[0], po[1])
            err("%s : TRELLIS_IO %s, sortie %s non prévue" % (self.name, cn, p))
            return leaf("io", self.name, cn, p)
        if t == "DCCA":
            return v[0]
        err("%s : type de cellule non prévu %s (%s)" % (self.name, t, cn))
        return leaf("inconnu", self.name, cn, p, i)

    def default(self, key, owner, pos):
        """valeur d'une entrée non connectée, d'après la cellule qui la lit"""
        cn, p, _ = owner if owner else (None, None, None)
        if cn is not None:
            c = self.cells[cn]
            cc = c["connections"]
            z1 = p == "OFX" and (cc.get("FXA") or cc.get("FXB"))
            if c["type"] == "TRELLIS_COMB" and pos < 4 and not z1:
                return C1 if pval(c["parameters"].get("MODE", "LOGIC")) == "CCU2" else C0
        self.nx += 1
        return leaf("nc", self.name, cn, p, pos)

    def get(self, key):
        """identifiant canonique d'une clé (parcours en profondeur sans récursion)"""
        if key is None:
            self.nx += 1
            return leaf("nc", self.name, self.nx)
        if key in self.memo:
            return self.memo[key]
        stack = [key]
        seen_on_stack = set()
        while stack:
            k = stack[-1]
            if k in self.memo:
                stack.pop()
                continue
            ds = self.deps(k)
            todo = [d for d in ds if d is not None and d not in self.memo]
            if todo:
                if k in seen_on_stack:
                    err("%s : boucle combinatoire en %r" % (self.name, k))
                    for d in todo:
                        self.memo[d] = leaf("boucle", self.name, repr(d))
                    continue
                seen_on_stack.add(k)
                stack.extend(todo)
                continue
            owner = self.driver.get(k) if isinstance(k, int) else ((k[1], "c0", 0) if isinstance(k, tuple) else None)
            vals = [self.memo[d] if d is not None else self.default(d, owner, i) for i, d in enumerate(ds)]
            self.memo[k] = self.build(k, vals)
            stack.pop()
        return self.memo[key]

    # ---- points de comparaison ----
    def ff_view(self, cn, gold):
        c = self.cells[cn]
        par = {k: pval(c.get("parameters", {}).get(k, d)) for k, d in FF_PARAMS.items()}
        cc = c["connections"]
        sd = "1" if gold else pval(c.get("parameters", {}).get("SD", "0"))

        def g(p):
            b = cc.get(p) or []
            return self.get(b[0]) if b else None
        d = g("DI") if sd == "1" else g("M")
        ce = g("CE")
        cemux = par["CEMUX"]
        if cemux == "1":
            cev = C1
        elif cemux == "0":
            cev = C0
        elif ce is None:
            cev = leaf("nc-ce", self.name, cn)
        else:
            cev = NOT(ce) if cemux == "INV" else ce
        lsr = g("LSR")
        if lsr is None:
            # HYPOTHÈSE : une broche LSR non connectée est inactive (nextpnr déconnecte une remise à zéro constante
            # à 0 et laisse LSRMUX = LSR) ; comptée et affichée
            self.nlsr += 1
            lsrv = C0
            if par["LSRMUX"] != "LSR":
                err("%s : LSR non connectée avec LSRMUX = %s (%s)" % (self.name, par["LSRMUX"], cn))
        else:
            lsrv = NOT(lsr) if par["LSRMUX"] == "INV" else lsr
        clk = g("CLK")
        view = {"D": d if d is not None else leaf("nc-d", self.name, cn), "CE": cev, "LSR": lsrv,
                "CLK": clk if clk is not None else leaf("nc-clk", self.name, cn),
                "CLKMUX": par["CLKMUX"], "REGSET": par["REGSET"], "SRMODE": par["SRMODE"],
                "LSRMODE": par["LSRMODE"], "GSR": par["GSR"]}
        if par["SRMODE"] == "ASYNC":
            err("%s : bascule ASYNC non modélisée (%s)" % (self.name, cn))
        if par["LSRMODE"] == "PRLD":
            m = g("M")
            view["M"] = m if m is not None else leaf("nc-m", self.name, cn)
        return view

    def bb_pins(self, cn):
        return {p for p, d in self.cells[cn].get("port_directions", {}).items() if d == "input"}

    def bb_view(self, cn, pins):
        """broches d'entrée vues après leur multiplexeur ; pins : broches d'entrée connues d'un côté ou de l'autre
        (Yosys n'écrit pas les broches non connectées)"""
        c = self.cells[cn]
        t = c["type"]
        par = {k: pval(v) for k, v in c.get("parameters", {}).items()}
        view = {}
        for p in sorted(pins):
            bits = c["connections"].get(p) or []
            mux = par.get(p + "MUX")
            if t == "DP16KD" and p in DP_CTRL:
                src = self.get(bits[0]) if bits else C1
                if mux is None:
                    mux = p if (bits or p in DP_ONE) else "INV"
                if mux == p:
                    view[p] = src
                elif mux == "INV":
                    view[p] = NOT(src)
                elif mux in ("0", "1"):
                    view[p] = C1 if mux == "1" else C0
                else:
                    err("%s %s : %sMUX inconnu %r" % (self.name, cn, p, mux))
            elif t == "DP16KD" or (p[:1] in "ABC" and p[1:].isdigit()):
                view[p] = self.get(bits[0]) if bits else (C1 if mux == "1" else C0)
            else:
                view[p] = self.get(bits[0]) if bits else C0
        for k, v in par.items():
            if not k.endswith("MUX"):
                view["param:" + k] = v
        return view

    def out_view(self):
        view = {}
        for pn, p in self.mod.get("ports", {}).items():
            if p["direction"] == "input":
                continue
            for i, b in enumerate(p["bits"]):
                if b in self.io_out:
                    io = self.io_out[b]
                    src = self.pin(io, "I")
                    view["%s[%d]" % (pn, i)] = self.get(src)
                elif p["direction"] == "output":
                    view["%s[%d]" % (pn, i)] = self.get(b)
        return view


def mutate(mod, name):
    for n, c in mod["cells"].items():
        par = c.get("parameters", {})
        cc = c["connections"]
        if c["type"] == "TRELLIS_COMB" and pval(par.get("MODE", "LOGIC")) == "LOGIC" and all(cc.get(p) for p in "ABCD"):
            v = pval(par["INITVAL"])
            if name == "initval":
                par["INITVAL"] = v[:-1] + ("1" if v[-1] == "0" else "0")
                return n
            if name == "permute":
                t = int(v, 2)
                sw = 0
                for m in range(16):
                    sw |= ((t >> ((m & 12) | ((m & 1) << 1) | ((m >> 1) & 1))) & 1) << m
                if sw != t and cc["A"] != cc["B"]:
                    cc["A"], cc["B"] = cc["B"], cc["A"]
                    return n
        if c["type"] == "TRELLIS_FF":
            if name == "sd":
                par["SD"] = "0" if pval(par.get("SD", "0")) == "1" else "1"
                return n
            if name == "regset" and pval(par.get("REGSET", "RESET")) == "RESET" and cc.get("LSR"):
                par["REGSET"] = "SET"
                return n
            if name == "clkmux":
                par["CLKMUX"] = "INV"
                return n
            if name == "cemux" and pval(par.get("CEMUX", "1")) == "CE":
                par["CEMUX"] = "INV"
                return n
    sys.exit("mutant %s : aucune cellule ne convient" % name)


def views(path, name, gold, mutant=None):
    mod = json.load(open(path))["modules"]["top"]
    if mutant:
        print("mutant %s sur la cellule %s" % (mutant, mutate(mod, mutant)))
    s = Side(name, mod)
    cnt = collections.Counter(c["type"] for c in s.cells.values())
    print("%s : %s" % (name, ", ".join("%s %d" % kv for kv in cnt.most_common())))
    ff = {cn: s.ff_view(cn, gold) for cn, c in s.cells.items() if c["type"] == "TRELLIS_FF"}
    out = s.out_view()
    return s, ff, out


def bb_views(sg, st):
    names_g = {cn for cn, c in sg.cells.items() if c["type"] in ("DP16KD", "MULT18X18D")}
    names_t = {cn for cn, c in st.cells.items() if c["type"] in ("DP16KD", "MULT18X18D")}
    bg, bt = {}, {}
    for cn in names_g | names_t:
        pins = (sg.bb_pins(cn) if cn in names_g else set()) | (st.bb_pins(cn) if cn in names_t else set())
        if cn in names_g:
            bg[cn] = sg.bb_view(cn, pins)
        if cn in names_t:
            bt[cn] = st.bb_view(cn, pins)
    return bg, bt


def compare(kind, a, b):
    n = bad = nx = 0
    names = []
    xs = {v for k, v in table.items() if k[0] == "leaf" and k[1] == "x" and k[2] == "gold"}
    if set(a) != set(b):
        err("%s : %d seulement chez Yosys, %d seulement dans la netlist routée (%s)"
            % (kind, len(set(a) - set(b)), len(set(b) - set(a)), sorted(set(a) ^ set(b))[:5]))
    for k in sorted(set(a) & set(b)):
        va, vb = a[k], b[k]
        if not isinstance(va, dict):
            va, vb = {"": va}, {"": vb}
        for f in sorted(set(va) | set(vb)):
            n += 1
            if va.get(f) in xs:
                nx += 1         # valeur indifférente (x) dans la netlist de Yosys : toute valeur la raffine
            elif va.get(f) != vb.get(f):
                bad += 1
                names.append("%s %s" % (k, f))
    print("%s : %d points comparés, %d écart(s)%s" % (kind, n, bad, " ; %d indifférents (x) chez Yosys" % nx if nx else ""))
    if bad:
        rev = {v: k for k, v in table.items()}

        def show(v):
            if not isinstance(v, int):
                return repr(v)
            return {C0: "0", C1: "1"}.get(v) or repr(rev.get(v))[:110]
        print("  par champ :", dict(collections.Counter(x.rsplit(" ", 1)[1] for x in names).most_common(12)))
        seen = set()
        for x in names:
            k, f = x.rsplit(" ", 1)
            if f in seen and len(seen) < 99:
                continue
            seen.add(f)
            va = a[k] if not isinstance(a[k], dict) else a[k].get(f)
            vb = b[k] if not isinstance(b[k], dict) else b[k].get(f)
            print("  ÉCART : %s %s\n      Yosys  : %s\n      routée : %s" % (k[-70:], f, show(va), show(vb)))
            if len(seen) > 14:
                break
    return bad


def outil():
    """délègue à nextpnr-netlist-check (dépôt frère $OUTILS, défaut ../outils à côté du dépôt), même méthode,
    mêmes mutants plus bbparam et bbpin ; OUTILS=interne ou outil absent : contrôle interne ci-dessous"""
    import os
    import subprocess
    here = os.path.dirname(os.path.abspath(__file__))
    o = os.environ.get("OUTILS") or os.path.join(here, "..", "..", "outils")
    t = os.path.join(o, "nextpnr-netlist-check", "nextpnr_ecp5_equiv.py")
    if o == "interne" or not os.path.isfile(t):
        return
    print("t5-struct : délégué à %s (OUTILS=interne pour le contrôle interne)" % os.path.normpath(t), flush=True)
    sys.exit(subprocess.call([sys.executable, "-I", t] + sys.argv[1:]))


def main():
    outil()
    a = sys.argv[1:]
    mutant = a[a.index("--mutant") + 1] if "--mutant" in a else None
    sg, fg, og = views(a[0], "gold", True)
    st, ft, ot = views(a[1], "gate", False, mutant)
    bg, bt = bb_views(sg, st)
    for s in (sg, st):
        print("%s : %d fils canonisés, %d constantes x ou entrées non connectées, %d fils sans pilote ; "
              "hypothèse « LSR non connectée = inactive » utilisée pour %d bascule(s)"
              % (s.name, len(s.memo), s.nx, s.nundriven, s.nlsr))
    bad = compare("bascules", fg, ft) + compare("blocs RAM et multiplieurs", bg, bt) + compare("sorties", og, ot)
    for e in errors[:40]:
        print("ERREUR :", e)
    print("formes canoniques distinctes : %d ; écarts : %d ; erreurs : %d" % (len(table), bad, len(errors)))
    sys.exit(1 if bad or errors else 0)


main()
