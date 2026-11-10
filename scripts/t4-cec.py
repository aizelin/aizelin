#!/usr/bin/env python3
"""T4 : la netlist ECP5 de Yosys calcule les mêmes fonctions que le circuit avant sa traduction en portes.

Entrées (scripts/t4-cec.sh) :
  gold : instantané de synth_ecp5 juste avant l'étape map_gates, traduit en portes simples par techmap/simplemap
         (cellules $_AND_, $_OR_, $_XOR_, $_NOT_, $_MUX_, $_DFF_P_, blocs DP16KD et MULT18X18D) ;
  gate : la netlist finale (LUT4, PFUMX, L6MUX21, CCU2C, TRELLIS_FF, DP16KD, MULT18X18D), avant le renommage autoname.
Les bascules sont appariées par le nom de leur fil de sortie, les blocs RAM et les multiplieurs par leur nom de
cellule. Chaque côté devient un circuit purement combinatoire (AIGER binaire) : entrées = sorties des bascules, des
blocs et broches d'entrée ; sorties = prochaine valeur de chaque bascule, chaque broche d'entrée des blocs, chaque
broche de sortie. Deux circuits combinatoires égaux sur ces points, avec les mêmes bascules, ont les mêmes
exécutions depuis un même état. L'égalité est décidée par ABC (cec), hors de ce script.

Contrôles faits ici, sans solveur : mêmes bascules des deux côtés, même horloge, valeur initiale (gold) = valeur de
remise à zéro (gate), mêmes blocs et mêmes paramètres.
Sémantique des cellules ECP5 : celle de scripts/t5-struct.py.

Usage : t4-cec.py <gold.json> <gate.json> <dossier de sortie> [--mutant NOM]   (NOM : lut, ff ; altère gate)
"""
import collections
import json
import sys

errors = []
notes = collections.Counter()


def err(m):
    errors.append(m)


def pval(v):
    return v.rstrip() if isinstance(v, str) else str(v)


class Aig:
    def __init__(self, npi):
        self.npi = npi
        self.ands = []                # (a, b) avec a >= b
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

    def MUX(self, s, t, e):          # s ? t : e
        if t == e:
            return t
        return self.OR(self.AND(s, t), self.AND(s ^ 1, e))

    def XOR(self, a, b):
        return self.OR(self.AND(a, b ^ 1), self.AND(a ^ 1, b))

    def TT(self, tt, ins):
        """fonction de table tt (bit m = valeur pour l'affectation m, entrée i = bit i de m)"""
        n = len(ins)
        if n == 0:
            return tt & 1
        half = 1 << (n - 1)
        lo = self.TT(tt & ((1 << half) - 1), ins[:-1])
        hi = self.TT(tt >> half, ins[:-1])
        return self.MUX(ins[-1], hi, lo)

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
FFT = ("$_DFF_P_", "TRELLIS_FF")
GATES = {"$_AND_": "AB", "$_OR_": "AB", "$_XOR_": "AB", "$_NAND_": "AB", "$_NOR_": "AB", "$_XNOR_": "AB",
         "$_ANDNOT_": "AB", "$_ORNOT_": "AB", "$_NOT_": "A", "$_BUF_": "A", "$_MUX_": "ABS"}


class Side:
    def __init__(self, name, mod):
        self.name = name
        self.mod = mod
        self.cells = mod["cells"]
        self.driver = {}
        self.names = collections.defaultdict(list)       # bit -> noms publics
        for n, v in mod["netnames"].items():
            if v.get("hide_name"):
                continue
            w = len(v["bits"])
            for i, b in enumerate(v["bits"]):
                if isinstance(b, int):
                    self.names[b].append(n if w == 1 else "%s[%d]" % (n, i))
        self.port_of = {}
        for pn, p in mod.get("ports", {}).items():
            for i, b in enumerate(p["bits"]):
                if isinstance(b, int):
                    self.port_of[b] = (pn, i, p["direction"])
        for cn, c in self.cells.items():
            dirs = c.get("port_directions", {})
            for p, bits in c["connections"].items():
                if dirs.get(p) == "output":
                    for i, b in enumerate(bits):
                        if isinstance(b, int):
                            self.driver[b] = (cn, p, i)
        self.ffs = {cn: c for cn, c in self.cells.items() if c["type"] in FFT}
        self.bbs = {cn: c for cn, c in self.cells.items() if c["type"] in BB}
        for cn, c in self.cells.items():
            t = c["type"]
            if t not in FFT and t not in BB and t not in GATES and t not in ("LUT4", "PFUMX", "L6MUX21", "CCU2C"):
                err("%s : type de cellule non prévu %s (%s)" % (name, t, cn))
        self.pi = {}        # bit -> littéral (entrées)
        self.memo = {}

    def ffq(self, cn):
        return self.cells[cn]["connections"]["Q"][0]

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
                return g.TT(lut_tt(int(pval(par["INIT0"]), 2), inj, "C")[1], v)
            notes[self.name + " : constante " + str(key)] += 1
            return 0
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
            # valeur indifférente (x) sur une entrée de données : le multiplexeur rend l'autre entrée. C'est un
            # choix licite de la valeur de x (un raffinement du circuit de départ), celui que fait opt_expr -mux_undef
            pa, pb = self.pin(cn, "A"), self.pin(cn, "B")
            if pa == "x" and pb != "x":
                notes[self.name + " : multiplexeur à entrée x rendu égal à son autre entrée"] += 1
                return b
            if pb == "x" and pa != "x":
                notes[self.name + " : multiplexeur à entrée x rendu égal à son autre entrée"] += 1
                return a
            return g.MUX(v[2], b, a)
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
        if key is None:
            notes[self.name + " : entrée non connectée lue comme 0"] += 1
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
            vals = []
            for d in ds:
                if d is None:
                    notes[self.name + " : entrée non connectée lue comme 0"] += 1
                    vals.append(0)
                else:
                    vals.append(self.memo[d])
            self.memo[k] = self.build(g, k, vals)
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
        if lsrb:
            lsr = self.get(g, lsrb[0]) ^ (1 if par.get("LSRMUX", "LSR") == "INV" else 0)
        else:
            lsr = 0
        if par.get("SRMODE", "LSR_OVER_CE") != "LSR_OVER_CE" or par.get("LSRMODE", "LSR") != "LSR":
            err("%s : mode de bascule non prévu (%s)" % (self.name, cn))
        if par.get("CLKMUX", "CLK") != "CLK":
            err("%s : horloge inversée (%s)" % (self.name, cn))
        sr = 1 if par.get("REGSET", "RESET") == "SET" else 0
        return g.MUX(lsr, sr, g.MUX(ce, d, q))


def mutate(mod, name):
    for n, c in mod["cells"].items():
        if name == "lut" and c["type"] == "LUT4":
            v = pval(c["parameters"]["INIT"])
            c["parameters"]["INIT"] = v[:-1] + ("1" if v[-1] == "0" else "0")
            return n
        if name == "ff" and c["type"] == "TRELLIS_FF" and pval(c["parameters"].get("CEMUX", "1")) == "CE":
            c["parameters"]["CEMUX"] = "INV"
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
    for s in (G, T):
        print("%s : %s" % (s.name, ", ".join("%s %d" % kv for kv in
                                             collections.Counter(c["type"] for c in s.cells.values()).most_common())))
    # --- appariement des bascules par nom public du fil de sortie
    gname = {}
    for cn in G.ffs:
        for n in G.names.get(G.ffq(cn), []):
            gname[n] = cn
    pairs = {}
    for cn in T.ffs:
        cands = sorted(n for n in T.names.get(T.ffq(cn), []) if n in gname)
        if not cands:
            err("gate : bascule sans homologue (%s)" % cn)
            continue
        if len({gname[n] for n in cands}) > 1:
            err("gate : bascule %s associée à plusieurs bascules de gold" % cn)
        pairs[cands[0]] = (gname[cands[0]], cn)
    used = {g for g, _ in pairs.values()}
    only_g = [cn for cn in G.ffs if cn not in used]
    if len(used) != len(pairs):
        err("deux bascules de gate associées à la même bascule de gold")
    print("bascules : gold %d, gate %d, appariées %d, seulement gold %d" % (len(G.ffs), len(T.ffs), len(pairs), len(only_g)))
    if only_g:
        err("bascules de gold sans homologue : %d (%s…)" % (len(only_g), G.names.get(G.ffq(only_g[0]), only_g[0])))
    # --- blocs
    bb_common = sorted(set(G.bbs) & set(T.bbs))
    for cn in sorted(set(G.bbs) ^ set(T.bbs)):
        err("bloc d'un seul côté : %s" % cn)
    for cn in bb_common:
        gc, tc = G.bbs[cn], T.bbs[cn]
        # GSR : la passe lattice_gsr le met à DISABLED partout (aucun signal de remise à zéro globale ici)
        if gc["type"] != tc["type"] or {k: pval(v) for k, v in gc["parameters"].items() if k != "GSR"} != \
                {k: pval(v) for k, v in tc["parameters"].items() if k != "GSR"}:
            err("bloc %s : type ou paramètres différents" % cn)
    print("blocs RAM et multiplieurs : gold %d, gate %d, communs %d (types et paramètres comparés)"
          % (len(G.bbs), len(T.bbs), len(bb_common)))
    # --- entrées primaires communes
    pis = []

    def addpi(key, gbit, tbit):
        lit = 2 * (len(pis) + 1)
        pis.append(key)
        for s, b in ((G, gbit), (T, tbit)):
            if isinstance(b, int):
                if b in s.pi and s.pi[b] != lit:
                    err("%s : un même fil est deux entrées (%s)" % (s.name, key))
                s.pi[b] = lit
    for n in sorted(pairs):
        g, t = pairs[n]
        addpi("ff " + n, G.ffq(g), T.ffq(t))
    for cn in bb_common:
        gc, tc = G.bbs[cn], T.bbs[cn]
        for p in sorted(set(gc.get("port_directions", {})) | set(tc.get("port_directions", {}))):
            if gc.get("port_directions", {}).get(p, tc.get("port_directions", {}).get(p)) != "output":
                continue
            gb, tb = gc["connections"].get(p) or [], tc["connections"].get(p) or []
            for i in range(max(len(gb), len(tb))):
                addpi("bb %s.%s[%d]" % (cn, p, i), gb[i] if i < len(gb) else None, tb[i] if i < len(tb) else None)
    for pn, p in sorted(gm["ports"].items()):
        if p["direction"] == "input":
            tp = tm["ports"][pn]
            for i, b in enumerate(p["bits"]):
                addpi("in %s[%d]" % (pn, i), b, tp["bits"][i])
    ag, at = Aig(len(pis)), Aig(len(pis))
    # --- sorties
    po_names, og, ot = [], [], []
    nclk = ninit = 0
    for n in sorted(pairs):
        g, t = pairs[n]
        po_names.append("ff " + n)
        og.append(G.ff_next(ag, g))
        ot.append(T.ff_next(at, t))
        # horloge : même nom public
        cg = set(G.names.get(G.cells[g]["connections"]["C"][0], []))
        ct = set(T.names.get((T.cells[t]["connections"].get("CLK") or T.cells[t]["connections"]["C"])[0], []))
        if not (cg & ct):
            nclk += 1
            if nclk <= 3:
                err("bascule %s : horloges sans nom commun (%s / %s)" % (n, sorted(cg)[:2], sorted(ct)[:2]))
    # valeur initiale (attribut init du fil chez gold) contre REGSET (gate)
    init = {}
    for wn, v in gm["netnames"].items():
        iv = v.get("attributes", {}).get("init")
        if iv is None:
            continue
        iv = pval(iv)[::-1]
        for i, b in enumerate(v["bits"]):
            if i < len(iv) and iv[i] in "01" and isinstance(b, int):
                init[b] = int(iv[i])
    for n in sorted(pairs):
        g, t = pairs[n]
        qb = G.ffq(g)
        if qb in init:
            ninit += 1
            rs = 1 if pval(T.cells[t]["parameters"].get("REGSET", "RESET")) == "SET" else 0
            if rs != init[qb]:
                err("bascule %s : valeur initiale %d chez gold, REGSET %d chez gate" % (n, init[qb], rs))
    print("horloges comparées : %d bascules, %d écart(s) ; valeurs initiales définies chez gold : %d (comparées à REGSET)"
          % (len(pairs), nclk, ninit))
    nx = 0
    for cn in bb_common:
        gc, tc = G.bbs[cn], T.bbs[cn]
        for p in sorted(set(gc.get("port_directions", {})) | set(tc.get("port_directions", {}))):
            if gc.get("port_directions", {}).get(p, tc.get("port_directions", {}).get(p)) != "input":
                continue
            gb, tb = gc["connections"].get(p) or [], tc["connections"].get(p) or []
            if len(gb) != len(tb):
                err("bloc %s : broche %s de largeurs différentes" % (cn, p))
                continue
            for i in range(len(gb)):
                if gb[i] == "x":
                    nx += 1
                    continue
                po_names.append("bb %s.%s[%d]" % (cn, p, i))
                og.append(G.get(ag, gb[i]))
                ot.append(T.get(at, tb[i]))
    for pn, p in sorted(gm["ports"].items()):
        if p["direction"] == "output":
            tp = tm["ports"][pn]
            for i, b in enumerate(p["bits"]):
                po_names.append("out %s[%d]" % (pn, i))
                og.append(G.get(ag, b))
                ot.append(T.get(at, tp["bits"][i]))
    ag.write(out + "/gold.aig", og)
    at.write(out + "/gate.aig", ot)
    with open(out + "/po.txt", "w") as f:
        f.write("\n".join(po_names) + "\n")
    with open(out + "/pi.txt", "w") as f:
        f.write("\n".join(pis) + "\n")
    print("entrées : %d ; sorties comparées : %d (bascules %d) ; broches de blocs indifférentes (x) chez gold : %d"
          % (len(pis), len(po_names), len(pairs), nx))
    print("portes ET : gold %d, gate %d" % (len(ag.ands), len(at.ands)))
    for k, v in sorted(notes.items()):
        print("note : %s : %d" % (k, v))
    for e in errors[:30]:
        print("ERREUR :", e)
    print("contrôles structurels : %d erreur(s)" % len(errors))
    sys.exit(1 if errors else 0)


main()
