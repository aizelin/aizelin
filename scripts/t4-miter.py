#!/usr/bin/env python3
"""T4, première moitié de la synthèse : deux instantanés successifs de synth_ecp5 calculent les mêmes fonctions.

Chaque instantané est donné en portes simples (techmap, simplemap) avec ses mémoires ($mem_v2), ses multiplieurs
(MULT18X18D) et ses blocs RAM (DP16KD). Le script construit un seul circuit combinatoire (AIGER) dont chaque sortie
vaut 1 si les deux instantanés diffèrent en un point ; ABC doit montrer que toutes les sorties sont nulles.

Points comparés : prochaine valeur de chaque bascule appariée par nom ; écritures de chaque mémoire (validation,
adresse, donnée) ; broches d'entrée des blocs appariés par nom ; sorties.

Mémoires : une lecture est une fonction non interprétée de l'adresse. Chaque lecture (des deux côtés) reçoit ses
propres entrées libres, sous la contrainte « même mémoire et même adresse => même donnée ». Un port de lecture
synchrone est traité comme le registre qu'il a absorbé : état apparié par nom, prochaine valeur = lecture à
l'adresse présentée ; s'il est marqué « collision indifférente », on demande en plus que la collision
(lecture et écriture validées à la même adresse) soit impossible.

Bascules supprimées par la synthèse (présentes du seul côté de départ) : traitées par invariant inductif, calculé
ici : une bascule dont la prochaine valeur, sous les invariants déjà admis, est une constante compatible avec sa
valeur initiale est remplacée par cette constante ; une bascule dont la prochaine valeur est celle d'une autre
bascule, de valeur initiale compatible, est remplacée par elle. Une valeur initiale non définie (x) est choisie
égale : c'est un raffinement licite.

Valeurs indifférentes (x) : un multiplexeur dont une entrée de données est x rend l'autre entrée ; une autre
constante x vaut 0. La règle est la même pour tous les instantanés : la chaîne compare donc une même
concrétisation de chacun, et la première est un raffinement licite du circuit de départ.

Usage : t4-miter.py <gold.json> <gate.json> <dossier> [--mutant NOM]
Écrit <dossier>/miter.aig, zero.aig, po.txt ; code 0 si les contrôles structurels passent.
"""
import collections
import json
import sys

errors = []
notes = collections.Counter()
XSEL = {}        # multiplexeur de gold à entrée x -> « 0 », « 1 » ou « f » (libre) ; défaut : l'autre entrée
XFREE = {}       # multiplexeur libre -> littéral de l'entrée qui tient lieu de x
X = -1           # valeur « indifférente » pendant la construction (jamais un littéral)
UNDEF = X        # même valeur, sous un nom que main() ne masque pas
XSITE = {}       # valeur indifférente du circuit d'arrivée (gate) -> entrée libre (quantifiée universellement)
XNEW = []        # sites découverts à la première passe


def xsite(key):
    if key not in XSITE:
        XSITE[key] = 0
        XNEW.append(key)
    return XSITE[key]


def err(m):
    errors.append(m)


def pval(v):
    return v.rstrip() if isinstance(v, str) else str(v)


class Aig:
    def __init__(self, npi):
        self.npi = npi
        self.ands = []
        self.hash = {}

    def AND(self, a, b):
        if a < b:
            a, b = b, a
        if b == 0 or a == (b ^ 1):
            return 0
        if b == 1 or a == b:
            return a
        k = (a, b)
        r = self.hash.get(k)
        if r is None:
            self.ands.append(k)
            r = 2 * (self.npi + len(self.ands))
            self.hash[k] = r
        return r

    def OR(self, a, b):
        return self.AND(a ^ 1, b ^ 1) ^ 1

    def MUX(self, s, t, e):
        if t == e:
            return t
        return self.OR(self.AND(s, t), self.AND(s ^ 1, e))

    def XOR(self, a, b):
        return self.OR(self.AND(a, b ^ 1), self.AND(a ^ 1, b))

    def ADDV(self, xs, ys):
        """somme de deux vecteurs de même largeur, retenue finale perdue"""
        c, out = 0, []
        for a, b in zip(xs, ys):
            h = self.XOR(a, b)
            out.append(self.XOR(h, c))
            c = self.OR(self.AND(a, b), self.AND(c, h))
        return out

    def EQV(self, xs, ys):
        r = 1
        for a, b in zip(xs, ys):
            r = self.AND(r, self.XOR(a, b) ^ 1)
        return r

    def ANY(self, xs):
        r = 0
        for a in xs:
            r = self.OR(r, a)
        return r

    def TT(self, tt, ins):
        n = len(ins)
        if n == 0:
            return tt & 1
        half = 1 << (n - 1)
        lo = self.TT(tt & ((1 << half) - 1), ins[:-1])
        hi = self.TT(tt >> half, ins[:-1])
        return self.MUX(ins[-1], hi, lo)

    def cof(self, roots, amap):
        """littéraux de roots quand les entrées de amap (numéro de variable -> 0 ou 1) sont fixées"""
        need, stack = set(), [r >> 1 for r in roots]
        while stack:
            v = stack.pop()
            if v <= self.npi or v in need:
                continue
            need.add(v)
            a, b = self.ands[v - self.npi - 1]
            stack.append(a >> 1)
            stack.append(b >> 1)
        val = {}

        def f(l):
            v = l >> 1
            if v <= self.npi:
                base = amap.get(v, l & ~1) if v else 0
            else:
                base = val[v]
            return base ^ (l & 1)
        for v in sorted(need):
            a, b = self.ands[v - self.npi - 1]
            val[v] = self.AND(f(a), f(b))
        return [f(r) for r in roots]

    def support_has(self, root, vars_):
        seen, stack = set(), [root >> 1]
        while stack:
            v = stack.pop()
            if v in seen:
                continue
            seen.add(v)
            if v <= self.npi:
                if v in vars_:
                    return True
                continue
            a, b = self.ands[v - self.npi - 1]
            stack.append(a >> 1)
            stack.append(b >> 1)
        return False

    def write(self, path, outs):
        with open(path, "wb") as f:
            m = self.npi + len(self.ands)
            f.write(("aig %d %d 0 %d %d\n" % (m, self.npi, len(outs), len(self.ands))).encode())
            f.write(("".join("%d\n" % o for o in outs)).encode())
            buf = bytearray()
            for i, (a, b) in enumerate(self.ands):
                lhs = 2 * (self.npi + 1 + i)
                for d in (lhs - a, a - b):
                    while d >= 0x80:
                        buf.append((d & 0x7f) | 0x80)
                        d >>= 7
                    buf.append(d)
            f.write(bytes(buf))


def lut_tt(init, inject, mode):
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


BB = ("DP16KD", "MULT18X18D")
MEM = "$mem_v2"
OPS = ("$mul", "$div", "$mod")     # opérateurs gardés entiers : fonctions non interprétées
MULK = 64                          # largeur canonique des multiplications
FFT = ("$_DFF_P_", "TRELLIS_FF")
GATES = {"$_AND_": "AB", "$_OR_": "AB", "$_XOR_": "AB", "$_NAND_": "AB", "$_NOR_": "AB", "$_XNOR_": "AB",
         "$_ANDNOT_": "AB", "$_ORNOT_": "AB", "$_NOT_": "A", "$_BUF_": "A", "$_MUX_": "ABS"}


class Mem:
    """vue d'une cellule $mem_v2 : ports de lecture et d'écriture"""

    def __init__(self, side, cn, c):
        p = {k: pval(v) for k, v in c["parameters"].items()}
        cc = c["connections"]
        self.name = cn
        self.w = int(p["WIDTH"], 2)
        self.ab = int(p["ABITS"], 2)
        self.nrd = int(p["RD_PORTS"], 2)
        self.nwr = int(p["WR_PORTS"], 2)
        self.sig = (self.w, self.ab, int(p["SIZE"], 2), int(p["OFFSET"], 2), p["INIT"])

        def bit(k, i):
            s = p[k]
            return s[len(s) - 1 - i] if i < len(s) else "0"
        self.rd = []
        for k in range(self.nrd):
            self.rd.append({
                "addr": cc["RD_ADDR"][k * self.ab:(k + 1) * self.ab],
                "data": cc["RD_DATA"][k * self.w:(k + 1) * self.w],
                "en": cc["RD_EN"][k], "srst": cc["RD_SRST"][k], "arst": cc["RD_ARST"][k], "clk": cc["RD_CLK"][k],
                "sync": bit("RD_CLK_ENABLE", k) == "1", "ce_over_srst": bit("RD_CE_OVER_SRST", k) == "1",
                "transp": [bit("RD_TRANSPARENCY_MASK", k * self.nwr + j) == "1" for j in range(self.nwr)],
                "colx": [bit("RD_COLLISION_X_MASK", k * self.nwr + j) == "1" for j in range(self.nwr)],
                "srstval": p["RD_SRST_VALUE"][::-1][k * self.w:(k + 1) * self.w],
                "initval": p["RD_INIT_VALUE"][::-1][k * self.w:(k + 1) * self.w],
                "wide": bit("RD_WIDE_CONTINUATION", k) == "1"})
        self.wr = []
        for k in range(self.nwr):
            self.wr.append({"addr": cc["WR_ADDR"][k * self.ab:(k + 1) * self.ab],
                            "data": cc["WR_DATA"][k * self.w:(k + 1) * self.w],
                            "en": cc["WR_EN"][k * self.w:(k + 1) * self.w], "clk": cc["WR_CLK"][k],
                            "wide": bit("WR_WIDE_CONTINUATION", k) == "1"})
        for r in self.rd:
            if r["wide"] or (r["sync"] and r["arst"] != "0") or any(r["transp"]):
                err("%s : port de lecture de %s non prévu (large, remise à zéro asynchrone ou transparent)" % (side, cn))
        for wp in self.wr:
            if wp["wide"]:
                err("%s : port d'écriture large de %s non prévu" % (side, cn))


class Side:
    def __init__(self, name, mod):
        self.name = name
        self.mod = mod
        self.cells = mod["cells"]
        self.driver = {}
        self.names = collections.defaultdict(list)
        self.anames = collections.defaultdict(list)       # tous les noms, cachés compris
        # « / » (séparateur de hiérarchie d'Icarus Verilog) et « . » (celui de Yosys) sont confondus
        for n, v in mod["netnames"].items():
            n = n.replace("/", ".")
            for i, b in enumerate(v["bits"]):
                if isinstance(b, int):
                    self.anames[b].append(n if len(v["bits"]) == 1 else "%s[%d]" % (n, i))
        for n, v in mod["netnames"].items():
            if v.get("hide_name"):
                continue
            n = n.replace("/", ".")
            w = len(v["bits"])
            for i, b in enumerate(v["bits"]):
                if isinstance(b, int):
                    self.names[b].append(n if w == 1 else "%s[%d]" % (n, i))
        self.init = {}
        for wn, v in mod["netnames"].items():
            iv = v.get("attributes", {}).get("init")
            if iv is None:
                continue
            iv = pval(iv)[::-1]
            for i, b in enumerate(v["bits"]):
                if i < len(iv) and iv[i] in "01" and isinstance(b, int):
                    self.init[b] = int(iv[i])
        for cn, c in self.cells.items():
            dirs = c.get("port_directions", {})
            for p, bits in c["connections"].items():
                if dirs.get(p) == "output":
                    for i, b in enumerate(bits):
                        if isinstance(b, int):
                            self.driver[b] = (cn, p, i)
        self.ffs = {cn: c for cn, c in self.cells.items() if c["type"] in FFT}
        self.bbs = {cn: c for cn, c in self.cells.items() if c["type"] in BB}
        self.mems = {cn: Mem(name, cn, c) for cn, c in self.cells.items() if c["type"] == MEM}
        self.ops = {cn: c for cn, c in self.cells.items() if c["type"] in OPS}
        for cn, c in self.cells.items():
            t = c["type"]
            if t not in FFT and t not in BB and t != MEM and t not in GATES and t not in OPS and \
                    t not in ("LUT4", "PFUMX", "L6MUX21", "CCU2C"):
                err("%s : type de cellule non prévu %s (%s)" % (name, t, cn))
        self.pi = {}
        self.memo = {}

    def reset(self):
        self.memo = {}

    def ffq(self, cn):
        return self.cells[cn]["connections"]["Q"][0]

    def ffinit(self, cn):
        c = self.cells[cn]
        if c["type"] == "TRELLIS_FF":
            return 1 if pval(c["parameters"].get("REGSET", "RESET")) == "SET" else 0
        return self.init.get(self.ffq(cn))

    def pin(self, cn, p, i=0):
        bits = self.cells[cn]["connections"].get(p) or []
        return bits[i] if i < len(bits) else None

    def deps(self, key):
        if not isinstance(key, int):
            if isinstance(key, tuple):
                return [self.pin(key[1], p) for p in ("A0", "B0", "C0", "D0", "CIN")]
            return []
        if key in self.pi:
            return []
        d = self.driver.get(key)
        if d is None:
            return []
        cn, p, _ = d
        t = self.cells[cn]["type"]
        if t in GATES:
            return [self.pin(cn, x) for x in GATES[t]]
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
        return []

    def build(self, g, key, v):
        if not isinstance(key, int):
            if key == "0":
                return 0
            if key == "1":
                return 1
            if isinstance(key, tuple):
                par = self.cells[key[1]]["parameters"]
                inj = pval(par.get("INJECT1_0", "YES")) == "YES"
                return g.TT(lut_tt(int(pval(par["INIT0"]), 2), inj, "C")[1], [0 if x == X else x for x in v])
            return X if key == "x" else 0
        if key in self.pi:
            return self.pi[key]
        d = self.driver.get(key)
        if d is None:
            err("%s : fil sans pilote ni entrée (%s)" % (self.name, self.names.get(key, key)))
            return 0
        cn, p, _ = d
        c = self.cells[cn]
        t = c["type"]
        par = c.get("parameters", {})
        if t == "$_MUX_":
            # un multiplexeur dont les deux données sont indifférentes l'est ; une seule : choix (XSEL)
            a, b, sv = v[0], v[1], (0 if v[2] == X else v[2])
            if a == X and b == X:
                return X
            if a == X or b == X:
                other = b if a == X else a
                if self.name == "gate":
                    # arrivée : la valeur indifférente est une entrée libre, la preuve doit tenir pour toute valeur
                    xv = xsite("m:" + min(self.anames.get(key) or [cn]))
                else:
                    # départ : on choisit. Même valeur que l'arrivée si le même multiplexeur y subsiste, sinon
                    # l'autre entrée, ou le choix de XSEL
                    ch = XSEL.get(cn)
                    shared = [n for n in self.anames.get(key, []) if ("m:" + n) in XSITE]
                    if ch == "f":
                        xv = XFREE[cn]
                    elif ch in ("0", "1"):
                        xv = int(ch)
                    elif shared:
                        xv = XSITE["m:" + shared[0]]
                    else:
                        return other
                return g.MUX(sv, b, xv) if a == X else g.MUX(sv, xv, a)
            return g.MUX(sv, b, a)
        if self.name == "gate":
            v = [xsite("u:%s:%d" % (cn, i)) if x == X else x for i, x in enumerate(v)]
        v = [0 if x == X else x for x in v]
        if t in GATES:
            a = v[0]
            b = v[1] if len(v) > 1 else None
            if t == "$_AND_":
                return g.AND(a, b)
            if t == "$_NAND_":
                return g.AND(a, b) ^ 1
            if t == "$_OR_":
                return g.OR(a, b)
            if t == "$_NOR_":
                return g.OR(a, b) ^ 1
            if t == "$_XOR_":
                return g.XOR(a, b)
            if t == "$_XNOR_":
                return g.XOR(a, b) ^ 1
            if t == "$_ANDNOT_":
                return g.AND(a, b ^ 1)
            if t == "$_ORNOT_":
                return g.OR(a, b ^ 1)
            if t == "$_NOT_":
                return a ^ 1
            if t == "$_BUF_":
                return a
            return a
        if t == "LUT4":
            return g.TT(int(pval(par["INIT"]), 2), v)
        if t in ("PFUMX", "L6MUX21"):
            return g.MUX(v[2], v[1], v[0])
        if t == "CCU2C":
            if p == "S0":
                inj = pval(par.get("INJECT1_0", "YES")) == "YES"
                return g.TT(lut_tt(int(pval(par["INIT0"]), 2), inj, "C")[0], v)
            inj = pval(par.get("INJECT1_1", "YES")) == "YES"
            s, co = lut_tt(int(pval(par["INIT1"]), 2), inj, "C")
            return g.TT(s if p == "S1" else co, v)
        err("%s : sortie non prévue %s.%s" % (self.name, cn, p))
        return 0

    def get(self, g, key):
        r = self.raw(g, key)
        if r == X:
            return xsite("b:%s" % (min(self.anames.get(key) or [str(key)]),)) if self.name == "gate" else 0
        return r

    def raw(self, g, key):
        if key is None:
            return 0
        if key in self.memo:
            return self.memo[key]
        stack = [key]
        while stack:
            k = stack[-1]
            if k in self.memo:
                stack.pop()
                continue
            ds = self.deps(k)
            todo = [d for d in ds if d is not None and d not in self.memo]
            if todo:
                stack.extend(todo)
                continue
            self.memo[k] = self.build(g, k, [0 if d is None else self.memo[d] for d in ds])
            stack.pop()
        return self.memo[key]

    def ff_next(self, g, cn):
        c = self.cells[cn]
        cc = c["connections"]
        if c["type"] == "$_DFF_P_":
            return self.get(g, cc["D"][0])
        par = {k: pval(v) for k, v in c.get("parameters", {}).items()}
        q = self.get(g, cc["Q"][0])
        d = self.get(g, (cc.get("DI") or [None])[0])
        cemux = par.get("CEMUX", "1")
        if cemux == "1":
            ce = 1
        elif cemux == "0":
            ce = 0
        else:
            ce = self.get(g, (cc.get("CE") or [None])[0]) ^ (1 if cemux == "INV" else 0)
        lsrb = cc.get("LSR") or []
        lsr = (self.get(g, lsrb[0]) ^ (1 if par.get("LSRMUX", "LSR") == "INV" else 0)) if lsrb else 0
        if par.get("SRMODE", "LSR_OVER_CE") != "LSR_OVER_CE" or par.get("LSRMODE", "LSR") != "LSR" or \
                par.get("CLKMUX", "CLK") != "CLK":
            err("%s : mode de bascule non prévu (%s)" % (self.name, cn))
        sr = 1 if par.get("REGSET", "RESET") == "SET" else 0
        return g.MUX(lsr, sr, g.MUX(ce, d, q))

    def ffclk(self, cn):
        cc = self.cells[cn]["connections"]
        return (cc.get("CLK") or cc.get("C"))[0]


def mutate(mod, name):
    dbits = {c["connections"]["D"][0] for c in mod["cells"].values() if c["type"] == "$_DFF_P_"}
    for n, c in mod["cells"].items():
        # une porte ET qui pilote directement l'entrée d'une bascule devient une porte OU
        if name == "porte" and c["type"] == "$_AND_" and c["connections"]["Y"][0] in dbits:
            c["type"] = "$_OR_"
            return n
        # la même contre-épreuve pour une netlist sans porte ET (tables de vérité en somme de produits)
        if name == "ou" and c["type"] == "$_OR_" and c["connections"]["Y"][0] in dbits:
            c["type"] = "$_AND_"
            return n
        # deux bits de sortie d'un bloc multiplieur échangés
        if name == "mult" and c["type"] == "MULT18X18D" and c["connections"].get("P0") and c["connections"].get("P1")                 and c["connections"]["P0"] != c["connections"]["P1"]:
            c["connections"]["P0"], c["connections"]["P1"] = c["connections"]["P1"], c["connections"]["P0"]
            return n
        if name == "lut" and c["type"] == "LUT4":
            v = pval(c["parameters"]["INIT"])
            c["parameters"]["INIT"] = v[:-1] + ("1" if v[-1] == "0" else "0")
            return n
    sys.exit("mutant %s : aucune cellule ne convient" % name)


def main():
    a = sys.argv[1:]
    mutant = a[a.index("--mutant") + 1] if "--mutant" in a else None
    gm = json.load(open(a[0]))["modules"]["top"]
    tm = json.load(open(a[1]))["modules"]["top"]
    if mutant:
        print("mutant %s sur la cellule %s" % (mutant, mutate(tm, mutant)))
    G, T = Side("gold", gm), Side("gate", tm)
    out = a[2]
    only = a[a.index("--only") + 1] if "--only" in a else None
    try:
        for line in open(out + "/xsel.txt"):
            if line.strip():
                cn, ch = line.rstrip(chr(10)).rsplit(" ", 1)
                XSEL[cn] = ch
    except FileNotFoundError:
        pass
    if "--cone" in a:
        # multiplexeurs à entrée x de gold dans le cône de la prochaine valeur d'une bascule (par nom)
        want = a[a.index("--cone") + 1]
        for cn in G.ffs:
            if want in ["ff " + n for n in G.names.get(G.ffq(cn), [])]:
                for cn2 in sorted(XSEL):
                    if XSEL[cn2] == "f":
                        XFREE[cn2] = 0
                gtmp = Aig(1 << 20)
                for cn2 in G.ffs:
                    G.pi[G.ffq(cn2)] = 2
                for b2 in list(G.driver):
                    if G.cells[G.driver[b2][0]]["type"] in BB or G.cells[G.driver[b2][0]]["type"] == MEM:
                        G.pi[b2] = 2
                for pn2, p2 in gm["ports"].items():
                    if p2["direction"] == "input":
                        for b2 in p2["bits"]:
                            G.pi[b2] = 2
                G.raw(gtmp, G.cells[cn]["connections"]["D"][0])

                def isx(b):
                    return b == "x" or (isinstance(b, int) and G.memo.get(b) == UNDEF)
                seen, stack, found = set(), [G.cells[cn]["connections"]["D"][0]], []
                while stack:
                    b = stack.pop()
                    if b in seen or not isinstance(b, int):
                        continue
                    seen.add(b)
                    d = G.driver.get(b)
                    if d is None:
                        continue
                    c = G.cells[d[0]]
                    if c["type"] in FFT or c["type"] in BB or c["type"] == MEM:
                        continue
                    if c["type"] == "$_MUX_" and isx(G.pin(d[0], "A")) != isx(G.pin(d[0], "B")):
                        found.append(d[0])
                    for pp, bits in c["connections"].items():
                        if c["port_directions"].get(pp) == "input":
                            stack.extend(bits)
                print(chr(10).join(found))
                return
        sys.exit("bascule inconnue : " + want)
    for s in (G, T):
        print("%s : %s" % (s.name, ", ".join("%s %d" % kv for kv in
                                             collections.Counter(c["type"] for c in s.cells.values()).most_common())))
    # ---------- entrées ----------
    pis = []

    def newpi(key):
        pis.append(key)
        return 2 * len(pis)
    for cn in sorted(XSEL):
        if XSEL[cn] == "f":
            XFREE[cn] = newpi("x libre " + cn)
    if "--pass2" in a:
        for line in open(out + "/xsites.txt"):
            if line.strip():
                XSITE[line.rstrip(chr(10))] = newpi("x de gate " + line.rstrip(chr(10)))
    # bascules de gold : une entrée chacune ; état d'une lecture synchrone : apparié par nom à une bascule de gold
    gname = {}
    gff_pi = {}
    for cn in sorted(G.ffs):
        lit = newpi("ff " + (sorted(G.names.get(G.ffq(cn), [])) or [cn])[0])
        gff_pi[cn] = lit
        G.pi[G.ffq(cn)] = lit
        for n in G.names.get(G.ffq(cn), []):
            gname[n] = cn
    pairs = {}                 # bascule gold -> (genre, objet gate)
    gate_only = 0
    for cn in sorted(T.ffs):
        cands = sorted(n for n in T.names.get(T.ffq(cn), []) if n in gname)
        if not cands:
            gate_only += 1
            err("gate : bascule sans homologue (%s)" % (T.names.get(T.ffq(cn), [cn])[:1]))
            continue
        g = gname[cands[0]]
        if g in pairs:
            err("deux bascules de gate pour %s" % cands[0])
        pairs[g] = ("ff", cn)
        T.pi[T.ffq(cn)] = gff_pi[g]
    # lectures de mémoire : entrées libres par lecture ; port synchrone = état
    reads = collections.defaultdict(list)       # mémoire -> [(side, port, [lits donnée])]
    syncq = []                                  # (side, mem, k, bit i, littéral d'état, bascule gold ou None)
    for s in (G, T):
        for mn, m in sorted(s.mems.items()):
            for k, r in enumerate(m.rd):
                data = [newpi("lecture %s %s[%d][%d]" % (s.name, mn, k, i)) for i in range(m.w)]
                reads[mn].append((s, k, data))
                r["uf"] = data
                if not r["sync"]:
                    for i, b in enumerate(r["data"]):
                        if isinstance(b, int):
                            s.pi[b] = data[i]
                else:
                    for i, b in enumerate(r["data"]):
                        cands = sorted(n for n in s.names.get(b, []) if n in gname) if s is T else []
                        if cands and gname[cands[0]] not in pairs:
                            g = gname[cands[0]]
                            pairs[g] = ("rd", (mn, k, i))
                            lit = gff_pi[g]
                        else:
                            lit = newpi("etat-lecture %s %s[%d][%d]" % (s.name, mn, k, i))
                            notes["%s : sortie de lecture synchrone sans bascule homologue" % s.name] += 1
                        s.pi[b] = lit
                        syncq.append((s, mn, k, i, lit))
    # opérateurs arithmétiques : une application de fonction non interprétée par cellule
    # (multiplication non signée ramenée à MULK bits : les MULK bits bas du produit ne dépendent que des MULK
    #  bits bas des opérandes, et étendre un opérande par des zéros ne change pas le produit)
    apps = collections.defaultdict(list)       # famille -> [(side, cellule, [lits résultat])]
    for s in (G, T):
        for cn, c in sorted(s.ops.items()):
            par = {k: pval(v) for k, v in c["parameters"].items()}
            aw, bw, yw = int(par["A_WIDTH"], 2), int(par["B_WIDTH"], 2), int(par["Y_WIDTH"], 2)
            if int(par["A_SIGNED"], 2) or int(par["B_SIGNED"], 2):
                err("%s : opérateur signé non prévu (%s)" % (s.name, cn))
            ybits = c["connections"]["Y"]
            if c["type"] == "$mul":
                res = [newpi("produit %s %s[%d]" % (s.name, cn, i)) for i in range(MULK)]
                fam = ("$mul", MULK)
                for i, b in enumerate(ybits):
                    lit = res[i] if i < MULK else newpi("produit (bits hauts) %s %s[%d]" % (s.name, cn, i))
                    if isinstance(b, int):
                        s.pi[b] = lit
            else:
                res = [newpi("%s %s %s[%d]" % (c["type"], s.name, cn, i)) for i in range(yw)]
                fam = (c["type"], aw, bw, yw)
                for i, b in enumerate(ybits):
                    if isinstance(b, int):
                        s.pi[b] = res[i]
            apps[fam].append((s, cn, res))
    # blocs RAM de gate qui réalisent une mémoire de gold : modélisés, pas appariés par nom
    gstate = {}                                 # nom public d'un bit de lecture synchrone de gold -> (mem, k, i, lit)
    for s, mn, k, i, lit in syncq:
        if s is G:
            for n in G.names.get(G.mems[mn].rd[k]["data"][i], []):
                gstate[n] = (mn, k, i, lit)
    modeled = {}
    for cn, c in sorted(T.bbs.items()):
        if c["type"] == "DP16KD" and cn not in G.bbs and cn.rsplit(".", 2)[0] in G.mems:
            mn = cn.rsplit(".", 2)[0]
            par = {k: pval(v) for k, v in c["parameters"].items()}
            ports = {}
            for X in "AB":
                w = int(par["DATA_WIDTH_" + X], 2)
                do = []
                for i in range(18):
                    b = T.pin(cn, "DO%s%d" % (X, i))
                    hit = [gstate[n] for n in T.names.get(b, []) if n in gstate] if isinstance(b, int) else []
                    if hit:
                        lit = hit[0][3]
                    else:
                        lit = newpi("sortie de bloc sans homologue %s.DO%s%d" % (cn, X, i))
                    if isinstance(b, int):
                        T.pi[b] = lit
                    do.append((lit, hit[0][:3] if hit else None))
                uf = [newpi("lecture de bloc %s.%s[%d]" % (cn, X, i)) for i in range(w)] if w in (1, 2, 4, 9) else []
                ports[X] = {"w": w, "do": do, "uf": uf}
            modeled[cn] = {"mem": mn, "par": par, "ports": ports, "j": int(cn.rsplit(".", 1)[1]),
                           "d": int(cn.rsplit(".", 2)[1])}
    # blocs appariés par nom
    bbout = {}
    for cn in sorted((set(G.bbs) | set(T.bbs)) - set(modeled)):
        gc, tc = G.bbs.get(cn), T.bbs.get(cn)
        ref = gc or tc
        if gc and tc:
            ga = {k: pval(v) for k, v in gc["parameters"].items() if k != "GSR"}
            ta = {k: pval(v) for k, v in tc["parameters"].items() if k != "GSR"}
            if gc["type"] != tc["type"] or ga != ta:
                err("bloc %s : type ou paramètres différents" % cn)
        else:
            notes["bloc d'un seul côté (%s, %s)" % ("gold" if gc else "gate", ref["type"])] += 1
        for p, d in sorted(ref.get("port_directions", {}).items()):
            if d != "output":
                continue
            n = max(len((x or {"connections": {}})["connections"].get(p) or []) for x in (gc, tc))
            for i in range(n):
                lit = newpi("bloc %s.%s[%d]" % (cn, p, i))
                bbout[(cn, p, i)] = lit
                for s, c in ((G, gc), (T, tc)):
                    bits = (c["connections"].get(p) or []) if c else []
                    if i < len(bits) and isinstance(bits[i], int):
                        s.pi[bits[i]] = lit
    for pn, p in sorted(gm["ports"].items()):
        if p["direction"] == "input":
            for i, b in enumerate(p["bits"]):
                lit = newpi("entree %s[%d]" % (pn, i))
                G.pi[b] = lit
                T.pi[tm["ports"][pn]["bits"][i]] = lit
    only_g = [cn for cn in sorted(G.ffs) if cn not in pairs]
    print("bascules : gold %d, gate %d ; appariées %d (dont %d à une lecture synchrone) ; seulement gold %d"
          % (len(G.ffs), len(T.ffs), len(pairs), sum(1 for v in pairs.values() if v[0] == "rd"), len(only_g)))
    # mémoires : mêmes dimensions et même contenu initial
    for mn in sorted(set(G.mems) | set(T.mems)):
        if mn in G.mems and mn not in T.mems and any(v["mem"] == mn for v in modeled.values()):
            continue
        if mn not in G.mems or mn not in T.mems:
            err("mémoire d'un seul côté : %s" % mn)
        elif G.mems[mn].sig != T.mems[mn].sig:
            err("mémoire %s : dimensions ou contenu initial différents" % mn)
        elif G.mems[mn].nwr != T.mems[mn].nwr:
            err("mémoire %s : nombres de ports d'écriture différents" % mn)
    print("mémoires : %d (dimensions et contenu initial comparés) ; lectures : %s"
          % (len(G.mems), ", ".join("%s %d+%d" % (mn, G.mems[mn].nrd, T.mems[mn].nrd if mn in T.mems else 0)
                                    for mn in sorted(G.mems))))
    if modeled:
        print("blocs RAM DP16KD modélisés : %d, pour %d mémoire(s)"
              % (len(modeled), len({v["mem"] for v in modeled.values()})))

    # ---------- invariants des bascules du seul côté gold (point fixe) ----------
    subst = {}        # bascule gold -> littéral (constante ou autre entrée)
    free_lit = {cn: G.pi[G.ffq(cn)] for cn in only_g}

    def rebuild():
        gg = Aig(len(pis))
        G.reset()
        T.reset()
        for cn in only_g:
            G.pi[G.ffq(cn)] = subst.get(cn, free_lit[cn])
        return gg
    # 1. constantes : plus grand ensemble de bascules supprimées qui, supposées toutes à leur valeur initiale
    #    (0 si elle n'est pas définie), y restent
    cand = {cn: (G.ffinit(cn) or 0) for cn in only_g}
    while cand:
        subst = dict(cand)
        gg = rebuild()
        fail = [cn for cn in cand if G.ff_next(gg, cn) != cand[cn]]
        if not fail:
            break
        for cn in fail:
            del cand[cn]
    subst = dict(cand)
    notes["invariant : bascule supprimée constante"] += len(subst)
    # 2. doublons : même prochaine valeur qu'une bascule conservée, valeur initiale compatible
    for rnd in range(8):
        gg = rebuild()
        nxt = {cn: G.ff_next(gg, cn) for cn in sorted(G.ffs)}
        by_next = {}
        for cn in sorted(G.ffs):
            if cn not in free_lit:
                by_next.setdefault(nxt[cn], cn)
        new = 0
        for cn in only_g:
            if cn in subst:
                continue
            n, iv = nxt[cn], G.ffinit(cn)
            if n in by_next and (iv is None or G.ffinit(by_next[n]) == iv):
                subst[cn] = G.pi[G.ffq(by_next[n])]
                notes["invariant : bascule supprimée égale à une autre"] += 1
                new += 1
        if not new:
            break
    g = rebuild()
    left = [cn for cn in only_g if cn not in subst]
    print("bascules du seul côté gold : %d traitées par invariant, %d laissées libres" % (len(subst), len(left)))
    for cn in left[:6]:
        print("   libre :", (sorted(G.names.get(G.ffq(cn), [])) or [cn])[0])

    # ---------- contraintes : lectures d'une même mémoire à la même adresse ----------
    cons = 1

    def addr_of(s, mn, k):
        return [s.get(g, b) for b in s.mems[mn].rd[k]["addr"]]
    for mn, lst in sorted(reads.items()):
        for i in range(len(lst)):
            for j in range(i + 1, len(lst)):
                (s1, k1, d1), (s2, k2, d2) = lst[i], lst[j]
                same = g.EQV(addr_of(s1, mn, k1), addr_of(s2, mn, k2))
                cons = g.AND(cons, g.OR(same ^ 1, g.EQV(d1, d2)))
    # opérateurs : mêmes opérandes => même résultat (et commutativité de la multiplication)
    nuf = 0

    def operands(s, cn, fam):
        c = s.cells[cn]
        a_ = [s.get(g, b) for b in c["connections"]["A"]]
        b_ = [s.get(g, b) for b in c["connections"]["B"]]
        if fam[0] == "$mul":
            a_ = (a_ + [0] * MULK)[:MULK]
            b_ = (b_ + [0] * MULK)[:MULK]
        return a_, b_
    for fam, lst in sorted(apps.items()):
        ops_ = [operands(s, cn, fam) for s, cn, _ in lst]
        for i in range(len(lst)):
            for j in range(i + 1, len(lst)):
                (a1, b1), (a2, b2) = ops_[i], ops_[j]
                same = g.AND(g.EQV(a1, a2), g.EQV(b1, b2))
                if fam[0] == "$mul":
                    same = g.OR(same, g.AND(g.EQV(a1, b2), g.EQV(b1, a2)))
                cons = g.AND(cons, g.OR(same ^ 1, g.EQV(lst[i][2], lst[j][2])))
                nuf += 1
    # découpage d'une multiplication en blocs 18 x 18 (--mul-lemma).
    # Lemme (arithmétique, non signé) : si A et B sont découpés sans trou ni recouvrement en tranches
    # A_i (décalage s_i) et B_j (décalage t_j), alors
    #     A * B  =  somme des A_i * B_j * 2^(s_i + t_j)     modulo 2^MULK,
    # où il suffit de garder les couples de décalage s_i + t_j < MULK (les autres sont nuls modulo 2^MULK).
    # Avec le modèle du bloc MULT18X18D (P = A * B non signé, combinatoire), la somme des sorties P décalées des
    # blocs de gate est donc le produit des deux opérandes reconstitués en recollant leurs tranches. On ajoute
    # la contrainte : si ces opérandes reconstitués égalent ceux de la multiplication de gold, son résultat est
    # cette somme. Les décalages sont devinés (littéraux communs avec gold, puis largeur des trous) ; une
    # mauvaise hypothèse rend la contrainte sans effet et la comparaison échoue : elle ne peut rien faire accepter
    # à tort.
    if "--mul-lemma" in a:
        gmul = [(cn, res) for s, cn, res in apps.get(("$mul", MULK), []) if s is G]
        blocks = [cn for cn, c in sorted(T.bbs.items()) if c["type"] == "MULT18X18D" and cn not in G.bbs]
        if len(gmul) != 1 or not blocks:
            err("--mul-lemma : il faut une multiplication chez gold et des blocs chez gate")
        else:
            mcn, res = gmul[0]
            A64, B64 = operands(G, mcn, ("$mul", MULK))
            refs = {"A": A64, "B": B64}

            def opnd(cn, port):
                c = T.cells[cn]
                for k in ("SIGNEDA", "SIGNEDB", "SOURCEA", "SOURCEB"):
                    if T.get(g, T.pin(cn, k)) != 0:
                        err("bloc %s : %s n'est pas la constante 0" % (cn, k))
                if any(k.startswith("REG_") and pval(v) not in ("NONE", "DISABLED", "0") for k, v in c.get("parameters", {}).items()):
                    err("bloc %s : registres internes non prévus" % cn)
                op = [T.get(g, T.pin(cn, "%s%d" % (port, i))) for i in range(18)]
                w = 18
                while w and op[w - 1] == 0:
                    w -= 1
                return tuple(op[:w])

            def guess(op, ref):
                """décalage suggéré par les littéraux communs (None : aucun indice ; -1 : indices contradictoires)"""
                found = {ref.index(l) - i for i, l in enumerate(op) if l > 1 and l in ref}
                return None if not found else (found.pop() if len(found) == 1 else -1)
            # rôle de chaque opérande de chaque bloc : tranche de A ou de B
            pairs_ = {}
            for cn in blocks:
                x, y = opnd(cn, "A"), opnd(cn, "B")
                sc = {(n, r): guess(o, refs[r]) for n, o in (("x", x), ("y", y)) for r in "AB"}
                direct = sum(1 for k in (("x", "A"), ("y", "B")) if sc[k] is not None and sc[k] >= 0)
                swapped = sum(1 for k in (("x", "B"), ("y", "A")) if sc[k] is not None and sc[k] >= 0)
                if direct == swapped:
                    err("bloc %s : rôle des opérandes indéterminé" % cn[-28:])
                    continue
                pairs_[cn] = (x, y) if direct > swapped else (y, x)
            if len(pairs_) == len(blocks):
                offs = {}
                for nm, idx in (("A", 0), ("B", 1)):
                    chunks = sorted({v[idx] for v in pairs_.values()}, key=lambda o: -len(o))
                    known = {}
                    for o in chunks:
                        s_ = guess(o, refs[nm])
                        if s_ is not None and s_ >= 0:
                            known[o] = s_
                    used = sorted((s_, s_ + len(o)) for o, s_ in known.items())
                    gaps, pos = [], 0
                    for lo, hi in used + [(MULK, MULK)]:
                        if lo > pos:
                            gaps.append((pos, lo - pos))
                        pos = max(pos, hi)
                    for o in chunks:
                        if o in known:
                            continue
                        # tranches sans indice : rangées par largeur décroissante dans les trous, du bas vers le haut
                        # (la tranche étroite est la dernière)
                        fit = [gp for gp in gaps if gp[1] >= len(o)]
                        if not fit:
                            err("--mul-lemma : tranche de %s de largeur %d sans place (%s)" % (nm, len(o), gaps))
                            continue
                        known[o] = fit[0][0]
                        k_ = gaps.index(fit[0])
                        gaps[k_] = (fit[0][0] + len(o), fit[0][1] - len(o))
                    cover = sorted((s_, s_ + len(o)) for o, s_ in known.items())
                    pos = 0
                    for lo, hi in cover:
                        if lo != pos:
                            err("--mul-lemma : tranches de %s non contiguës (%s)" % (nm, cover))
                        pos = hi
                    if pos != MULK:
                        err("--mul-lemma : tranches de %s ne couvrant pas %d bits (%s)" % (nm, MULK, cover))
                    offs[nm] = known
                if not errors:
                    At, Bt = [0] * MULK, [0] * MULK
                    for o, s_ in offs["A"].items():
                        At[s_:s_ + len(o)] = list(o)
                    for o, s_ in offs["B"].items():
                        Bt[s_:s_ + len(o)] = list(o)
                    have = {}
                    for cn, (xa, xb) in pairs_.items():
                        k = (offs["A"][xa], offs["B"][xb])
                        if k in have:
                            err("--mul-lemma : deux blocs pour le même couple de tranches")
                        have[k] = cn
                    for sa in offs["A"].values():
                        for sb in offs["B"].values():
                            if sa + sb < MULK and (sa, sb) not in have:
                                err("--mul-lemma : couple de tranches (%d, %d) sans bloc" % (sa, sb))
                    total = [0] * MULK
                    for (sa, sb), cn in sorted(have.items()):
                        P = [bbout.get((cn, "P%d" % i, 0), 0) for i in range(36)]
                        total = g.ADDV(total, ([0] * (sa + sb) + P + [0] * MULK)[:MULK])
                    same = g.OR(g.AND(g.EQV(A64, At), g.EQV(B64, Bt)), g.AND(g.EQV(A64, Bt), g.EQV(B64, At)))
                    cons = g.AND(cons, g.OR(same ^ 1, g.EQV(res, total)))
                    print("découpage de la multiplication : %d blocs ; tranches de A aux décalages %s, de B %s"
                          % (len(have), sorted(offs["A"].values()), sorted(offs["B"].values())))
    if apps:
        print("opérateurs non interprétés : %s ; contraintes de cohérence : %d"
              % (", ".join("%s %d" % (f[0], len(l)) for f, l in sorted(apps.items())), nuf))
    # ---------- sorties ----------
    po = []
    # collisions lecture/écriture des ports synchrones marqués « indifférent » : montrées impossibles (sortie
    # propre), puis exclues des autres comparaisons
    ncol = 0
    nocol = 1
    for s in (G, T):
        for mn, m in sorted(s.mems.items()):
            for k, r in enumerate(m.rd):
                if not r["sync"]:
                    continue
                for j, wp in enumerate(m.wr):
                    if r["colx"][j]:
                        ra = [s.get(g, b) for b in r["addr"]]
                        wa = [s.get(g, b) for b in wp["addr"]]
                        col = g.AND(g.AND(s.get(g, r["en"]), g.ANY([s.get(g, b) for b in wp["en"]])), g.EQV(ra, wa))
                        po.append(("collision %s %s lecture %d écriture %d" % (s.name, mn, k, j), g.AND(cons, col)))
                        nocol = g.AND(nocol, col ^ 1)
                        ncol += 1
    cons = g.AND(cons, nocol)
    # blocs RAM modélisés : lecture du bloc = tranche de la lecture de la mémoire quand les adresses coïncident
    SHIFT = {1: 0, 2: 1, 4: 2, 9: 3, 18: 4}
    dpp = {}
    for cn, md in sorted(modeled.items()):
        m = G.mems[md["mem"]]
        par = md["par"]
        if md["d"] != 0:
            err("bloc %s : découpage en profondeur non prévu" % cn)
        if par.get("REGMODE_A", "NOREG") != "NOREG" or par.get("REGMODE_B", "NOREG") != "NOREG":
            err("bloc %s : registre de sortie non prévu" % cn)
        for X in "AB":
            pt = md["ports"][X]
            w = pt["w"]
            dec = par.get("CSDECODE_" + X, "0b000")[2:]
            sel = T.get(g, T.pin(cn, "CE" + X))
            for i in range(3):
                sel = g.AND(sel, T.get(g, T.pin(cn, "CS%s%d" % (X, i))) ^ (0 if dec[2 - i] == "1" else 1))
            we = T.get(g, T.pin(cn, "WE" + X))
            rst = T.get(g, T.pin(cn, "RST" + X))
            ad = [T.get(g, T.pin(cn, "AD%s%d" % (X, i))) for i in range(SHIFT[w], 14)]
            di = [T.get(g, T.pin(cn, "DI%s%d" % (X, i))) for i in range(w)]
            used = sel != 0
            dpp[(cn, X)] = {"sel": sel, "we": we, "ad": ad, "di": di, "used": used, "w": w}
            if not used:
                continue
            if rst != 0:
                err("bloc %s : remise à zéro de la sortie non prévue (port %s)" % (cn, X))
            if not pt["uf"]:
                err("bloc %s : largeur %d non prévue sur un port actif (%s)" % (cn, w, X))
                continue
            if len(ad) < m.ab or w * (md["j"] + 1) > m.w:
                err("bloc %s : mémoire plus profonde ou plus étroite que le bloc" % cn)
                continue
            for (s1, k1, d1) in reads[md["mem"]]:
                if s1 is not G:
                    continue
                ga = addr_of(G, md["mem"], k1) + [0] * (len(ad) - m.ab)
                same = g.EQV(ga, ad)
                cons = g.AND(cons, g.OR(same ^ 1, g.EQV(pt["uf"], d1[md["j"] * w:(md["j"] + 1) * w])))

    def bad(name, x, y):
        po.append((name, g.AND(cons, g.XOR(x, y))))

    def rd_next(s, mn, k, i, q):
        r = s.mems[mn].rd[k]
        en, srst = s.get(g, r["en"]), s.get(g, r["srst"])
        rv = r["srstval"][i] if i < len(r["srstval"]) else "x"
        rvl = 1 if rv == "1" else 0
        if rv == "x" and r["srst"] != "0":
            err("%s : valeur de remise à zéro indéfinie sur une lecture de %s" % (s.name, mn))
        d = r["uf"][i]
        if r["ce_over_srst"]:
            return g.MUX(en, g.MUX(srst, rvl, d), q)
        return g.MUX(srst, rvl, g.MUX(en, d, q))
    nclk = ninit = 0
    for gcn in sorted(pairs):
        kind, obj = pairs[gcn]
        nm = (sorted(G.names.get(G.ffq(gcn), [])) or [gcn])[0]
        gn = G.ff_next(g, gcn)
        gi = G.ffinit(gcn)
        if kind == "ff":
            bad("ff " + nm, gn, T.ff_next(g, obj))
            if not (set(G.names.get(G.ffclk(gcn), [])) & set(T.names.get(T.ffclk(obj), []))):
                nclk += 1
            ti = T.ffinit(obj)
        else:
            mn, k, i = obj
            r = T.mems[mn].rd[k]
            bad("ff/lecture " + nm, gn, rd_next(T, mn, k, i, gff_pi[gcn]))
            if not (set(G.names.get(G.ffclk(gcn), [])) & set(T.names.get(r["clk"], []))):
                nclk += 1
            tv = r["initval"][i] if i < len(r["initval"]) else "x"
            ti = int(tv) if tv in "01" else None
        if gi is not None:
            ninit += 1
            if ti != gi:
                err("bascule %s : valeur initiale %s chez gold, %s chez gate" % (nm, gi, ti))
    if nclk:
        err("%d bascules dont l'horloge n'a pas de nom commun" % nclk)
    # états de lecture synchrone présents des deux côtés sans bascule : comparés par position
    both = collections.defaultdict(dict)
    for s, mn, k, i, lit in syncq:
        both[(mn, k, i)][s.name] = (s, lit)
    for (mn, k, i), d in sorted(both.items()):
        if "gold" in d and "gate" in d and not modeled:
            err("lecture synchrone des deux côtés (%s) : cas non prévu" % mn)
    # écritures des mémoires
    for mn in sorted(set(G.mems) & set(T.mems)):
        for j in range(min(G.mems[mn].nwr, T.mems[mn].nwr)):
            wg, wt = G.mems[mn].wr[j], T.mems[mn].wr[j]
            eg = [G.get(g, b) for b in wg["en"]]
            et = [T.get(g, b) for b in wt["en"]]
            for i in range(len(eg)):
                bad("écriture %s[%d] validation[%d]" % (mn, j, i), eg[i], et[i])
                x, y = G.get(g, wg["data"][i]), T.get(g, wt["data"][i])
                po.append(("écriture %s[%d] donnée[%d]" % (mn, j, i), g.AND(g.AND(cons, eg[i]), g.XOR(x, y))))
            anyg = g.ANY(eg)
            for i in range(len(wg["addr"])):
                x, y = G.get(g, wg["addr"][i]), T.get(g, wt["addr"][i])
                po.append(("écriture %s[%d] adresse[%d]" % (mn, j, i), g.AND(g.AND(cons, anyg), g.XOR(x, y))))
            if not (set(G.names.get(wg["clk"], [])) & set(T.names.get(wt["clk"], []))):
                err("mémoire %s : horloges d'écriture sans nom commun" % mn)
    # blocs RAM modélisés : prochaine valeur des sorties appariées, écritures, contenu initial
    matched_state = set()
    for cn, md in sorted(modeled.items()):
        m = G.mems[md["mem"]]
        par = md["par"]
        j = md["j"]
        writers = []
        for X in "AB":
            pp, pt = dpp[(cn, X)], md["ports"][X]
            if not pp["used"]:
                continue
            w = pp["w"]
            mode = par.get("WRITEMODE_" + X, "NORMAL")
            for i in range(w):
                q, hit = pt["do"][i]
                if hit is None:
                    continue
                onwrite = {"NORMAL": q, "READBEFOREWRITE": pt["uf"][i], "WRITETHROUGH": pp["di"][i]}[mode]
                nxt = g.MUX(pp["sel"], g.MUX(pp["we"], onwrite, pt["uf"][i]), q)
                mn, k, bi = hit
                if bi != j * w + i:
                    err("bloc %s : sortie %d reliée au bit %d de la mémoire" % (cn, i, bi))
                bad("lecture %s[%d] bit %d (bloc %s)" % (mn, k, bi, cn), rd_next(G, mn, k, bi, q), nxt)
                matched_state.add((mn, k, bi))
                r = G.mems[mn].rd[k]
                tv = r["initval"][bi] if bi < len(r["initval"]) else "x"
                if tv == "1":
                    err("bloc %s : valeur initiale de lecture 1 chez gold, 0 pour un bloc RAM" % cn)
                if not (set(G.names.get(r["clk"], [])) & set(T.names.get(T.pin(cn, "CLK" + X), []))):
                    err("bloc %s : horloge du port %s sans nom commun avec la mémoire" % (cn, X))
            if pp["we"] != 0:
                writers.append(X)
        if len(m.wr) != 1 or len(writers) > 1:
            err("bloc %s : plusieurs ports d'écriture, cas non prévu" % cn)
            continue
        wg = m.wr[0]
        ga = [G.get(g, b) for b in wg["addr"]]
        if writers:
            pp = dpp[(cn, writers[0])]
            w = pp["w"]
            wen = g.AND(pp["sel"], pp["we"])
            for i in range(w):
                bad("écriture %s validation[%d] (bloc %s)" % (md["mem"], j * w + i, cn),
                    G.get(g, wg["en"][j * w + i]), wen)
                po.append(("écriture %s donnée[%d] (bloc %s)" % (md["mem"], j * w + i, cn),
                           g.AND(g.AND(cons, wen), g.XOR(G.get(g, wg["data"][j * w + i]), pp["di"][i]))))
            gaw = ga + [0] * (len(pp["ad"]) - len(ga))
            for i in range(len(pp["ad"])):
                po.append(("écriture %s adresse[%d] (bloc %s)" % (md["mem"], i, cn),
                           g.AND(g.AND(cons, wen), g.XOR(gaw[i], pp["ad"][i]))))
            if not (set(G.names.get(wg["clk"], [])) & set(T.names.get(T.pin(cn, "CLK" + writers[0]), []))):
                err("bloc %s : horloge d'écriture sans nom commun avec la mémoire" % cn)
            w0 = w
        else:
            w0 = max(dpp[(cn, X)]["w"] for X in "AB" if dpp[(cn, X)]["used"])
            for i in range(w0):
                bad("écriture %s validation[%d] (bloc %s, jamais écrit)" % (md["mem"], j * w0 + i, cn),
                    G.get(g, wg["en"][j * w0 + i]), 0)
        # contenu initial : INITVAL_xx du bloc contre INIT de la mémoire (convention de scripts/mk-dp16kd-sim.py)
        init = m.sig[4]
        nbad = 0
        for a_ in range(m.sig[2]):
            for i in range(w0):
                gi_ = a_ * m.w + j * w0 + i
                gb = init[len(init) - 1 - gi_] if gi_ < len(init) else "x"
                if gb not in "01":
                    continue
                sidx = a_ * w0 + i
                ph = (sidx // 8) * 9 + sidx % 8 if w0 < 9 else sidx
                xx, kk = divmod(ph, 288)
                iv = par.get("INITVAL_%02X" % xx, "0" * 320)
                pos = (kk // 18) * 20 + kk % 18
                tb = iv[len(iv) - 1 - pos] if pos < len(iv) else "0"
                if tb != gb:
                    nbad += 1
        if nbad:
            err("bloc %s : %d bits du contenu initial diffèrent de la mémoire" % (cn, nbad))
        notes["contenu initial des blocs RAM comparé à celui des mémoires (blocs)"] += 1
    for s, mn, k, i, lit in syncq:
        if s is G and modeled and any(v["mem"] == mn for v in modeled.values()) and (mn, k, i) not in matched_state:
            err("lecture synchrone %s[%d] bit %d : aucune sortie de bloc ne lui correspond" % (mn, k, i))
    # broches d'entrée des blocs communs
    nx = 0
    for cn in sorted(set(G.bbs) & set(T.bbs)):
        gc, tc = G.bbs[cn], T.bbs[cn]
        for p, d in sorted(gc.get("port_directions", {}).items()):
            if d != "input":
                continue
            gb, tb = gc["connections"].get(p) or [], tc["connections"].get(p) or []
            if len(gb) != len(tb):
                err("bloc %s : broche %s de largeurs différentes" % (cn, p))
                continue
            for i in range(len(gb)):
                if gb[i] == "x":
                    nx += 1
                    continue
                bad("bloc %s.%s[%d]" % (cn, p, i), G.get(g, gb[i]), T.get(g, tb[i]))
    for pn, p in sorted(gm["ports"].items()):
        if p["direction"] == "output":
            for i, b in enumerate(p["bits"]):
                bad("sortie %s[%d]" % (pn, i), G.get(g, b), T.get(g, tm["ports"][pn]["bits"][i]))
    if XNEW:
        if "--pass2" in a:
            err("valeurs indifférentes de gate découvertes à la seconde passe (%d)" % len(XNEW))
        else:
            # seconde passe : chaque valeur indifférente de gate devient une entrée
            import os
            with open(out + "/xsites.txt", "w") as f:
                f.write(chr(10).join(XNEW) + chr(10))
            sys.stdout.flush()
            os.execv(sys.executable, [sys.executable, "-I"] + sys.argv + ["--pass2"])
    # valeurs indifférentes laissées libres : pour toute valeur des autres entrées, il doit exister une valeur de
    # ces x qui annule ensemble tous les points qui en dépendent
    if XFREE:
        xv = sorted(l >> 1 for l in XFREE.values())
        if len(xv) > 8:
            err("trop de valeurs indifférentes libres (%d)" % len(xv))
        else:
            dep = [i for i, (_, l) in enumerate(po) if g.support_has(l, set(xv))]
            rest = [x for i, x in enumerate(po) if i not in set(dep)]
            allbad = 1
            for a_ in range(1 << len(xv)):
                amap = {v: (a_ >> i) & 1 for i, v in enumerate(xv)}
                lits = g.cof([po[i][1] for i in dep], amap)
                allbad = g.AND(allbad, g.ANY(lits))
            po = rest + [("groupe de %d points dépendant de %d valeurs indifférentes libres" % (len(dep), len(xv)), allbad)]
    if only:
        po = [x for x in po if x[0] == only]
    g.write(out + "/miter.aig", [l for _, l in po])
    Aig(len(pis)).write(out + "/zero.aig", [0] * len(po))
    with open(out + "/po.txt", "w") as f:
        f.write("\n".join(n for n, _ in po) + "\n")
    triv = sum(1 for _, l in po if l == 0)
    print("entrées : %d ; points comparés : %d (dont %d déjà nuls par construction) ; collisions à exclure : %d ; "
          "valeurs initiales comparées : %d ; broches indifférentes (x) chez gold : %d ; portes ET : %d"
          % (len(pis), len(po), triv, ncol, ninit, nx, len(g.ands)))
    if XSEL:
        print("note : valeurs indifférentes de gold choisies (constante ou libre) : %d" % len(XSEL))
    if XSITE:
        print("note : valeurs indifférentes de gate, entrées libres : %d (dont multiplexeurs %d)"
              % (len(XSITE), sum(1 for k in XSITE if k.startswith("m:"))))
    for k, v in sorted(notes.items()):
        print("note : %s : %d" % (k, v))
    for e in errors[:20]:
        print("ERREUR :", e)
    print("contrôles structurels : %d erreur(s)" % len(errors))
    sys.exit(1 if errors else 0)


main()
