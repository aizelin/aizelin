#!/usr/bin/env python3
"""Contrôle d'une image à trois processus (scripts/mk-image.py --n3) sur l'interpréteur de image-emu.py.

Contrôles (cadrage du projet 7, docs/n-processus-cadrage.md §5) :
  A. PMP statique : la configuration PMP vue par chaque processus en mode U est unique et, sur toute la RAM
     (par mots) et le port de sortie, autorise exactement ses régions (R-X code, RW pile, port pour le
     consommateur) ; les régions inscriptibles des trois processus sont deux à deux disjointes et aucune ne
     recoupe le code d'un autre.
  B. dynamique : tout accès réussi en mode U tombe dans une région du processus qui l'a fait.
  C. ordonnancement : les trappes enchaînent les processus en tourniquet 0, 1, 2, 0, 1, 2, ...
  D. sortie : les écritures sur le port 0x1001200c sont le message répété.
  Avec --relais (image de mk-image.py --relais, docs/n-processus-relais.md) :
  R. flux : le producteur n'envoie que sur l'endpoint 0, le consommateur ne reçoit que sur l'endpoint 1, le relais
     reçoit sur 0 et n'envoie que sur 1, et les valeurs qu'il envoie sont le message dans l'ordre.
  Avec --hostile : le processus 2 tente des accès interdits (sw/user/hostile.s) ; chaque tentative doit être
  refusée (causes 5 et 7), rien ne change hors de ses régions, la sortie reste correcte.

Usage : nproc-check.py [--hostile | --relais] [--instrs N] DOSSIER   (DOSSIER contient program0..3.hex)"""
import importlib.util
import os
import sys

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("image_emu", os.path.join(here, "image-emu.py"))
emu = importlib.util.module_from_spec(spec)
spec.loader.exec_module(emu)

OUT, RAM, MSG = emu.OUT, emu.RAM, emu.MSG
# (code R-X, pile RW, port) de chaque processus
REG = [
    {"x": [(0x2000, 0x3000)], "r": [(0x2000, 0x3000), (0x4000, 0x6000)], "w": [(0x4000, 0x6000)]},
    # le consommateur a RW sur toute la fenêtre [0x6000, 0x10013000) (quatre entrées TOR : écart connu de docs/c4-isolation-memoire.md)
    {"x": [(0x3000, 0x4000)], "r": [(0x3000, 0x4000), (0x6000, 0x10013000)], "w": [(0x6000, 0x10013000)]},
    # le processus 2 n'a que son code (R-X) : ni pile, ni écriture
    {"x": [(0x1C00, 0x1E00)], "r": [(0x1C00, 0x1E00)], "w": []},
]


def proc_of(pc):
    for q, r in enumerate(REG):
        if any(a <= pc < b for a, b in r["x"]):
            return q
    return None


def inside(addr, n, regs):
    return any(a <= addr and addr + n <= b for a, b in regs)


class Probe(emu.Cpu):
    def __init__(self, ram):
        super().__init__(ram)
        self.cfgs = {}          # processus -> ensemble de configurations PMP vues en mode U
        self.bad = []           # accès réussis hors région
        self.seq = []           # processus à chaque trappe
        self.calls = []         # (processus, a7, a0, a1) à chaque ecall
        self.nacc = [0, 0, 0]
        self.cause_by = {}

    def read(self, a, n, kind):
        v = super().read(a, n, kind)
        if self.priv == 0:
            q = proc_of(self.pc)
            ok = q is not None and inside(a, n, REG[q]["x" if kind == "x" else "r"])
            if kind != "x" and q is not None:
                self.nacc[q] += 1
            if not ok:
                self.bad.append(("lecture" if kind != "x" else "fetch", self.pc, a))
        return v

    def write(self, a, n, v):
        super().write(a, n, v)
        if self.priv == 0:
            q = proc_of(self.pc)
            self.nacc[q if q is not None else 0] += 1
            if q is None or not inside(a, n, REG[q]["w"]):
                self.bad.append(("écriture", self.pc, a))

    def step(self):
        if self.priv == 0:
            q = proc_of(self.pc)
            cfg = (self.csr[0x3A0],) + tuple(self.csr[0x3B0 + i] for i in range(4))
            self.cfgs.setdefault(q, set()).add(cfg)
        super().step()

    def trap(self, cause, tval):
        if self.priv == 0:
            q = proc_of(self.pc)
            self.seq.append((q, cause))
            if cause == 8:
                self.calls.append((q, self.x[17], self.x[10], self.x[11]))
        super().trap(cause, tval)


def static_pmp(cfgs):
    """A : sur toute la RAM et le port, ce que la configuration autorise = les régions du processus."""
    ok = True
    for q, cs in sorted(cfgs.items()):
        if q is None or len(cs) != 1:
            print("ÉCHEC A : processus %s voit %d configurations PMP" % (q, len(cs)))
            return False
        c = next(iter(cs))
        t = emu.Cpu(bytearray(RAM))
        t.priv = 0
        t.csr[0x3A0] = c[0]
        for i in range(4):
            t.csr[0x3B0 + i] = c[1 + i]
        diff = []
        grid = list(range(0, RAM, 4)) + [OUT, OUT + 0x100, 0x10012000, 0x10013000, 0xFFFFFFFC]
        for a in grid:
            for kind, need, key in (("x", 4, "x"), ("r", 1, "r"), ("w", 2, "w")):
                want = inside(a, 4, REG[q][key])
                if t.pmp_ok(a, 4, need) != want:
                    diff.append((kind, hex(a)))
        print("A  processus %d : pmpcfg0 %#010x, adresses %s, %d adresses x 3 droits, écarts %d" % (
            q, c[0], [hex(x << 2) for x in c[1:]], len(grid), len(diff)))
        if diff:
            print("   écarts :", diff[:6])
            ok = False
    for p in range(3):
        for q in range(3):
            if p == q:
                continue
            wp = REG[p]["w"]
            for key in ("w", "r", "x"):
                for a, b in wp:
                    for c2, d2 in REG[q][key]:
                        if a < d2 and c2 < b:
                            print("ÉCHEC A : la région RW de %d recoupe %s de %d" % (p, key, q))
                            ok = False
    return ok


def main():
    args = sys.argv[1:]
    hostile = "--hostile" in args
    relais = "--relais" in args
    args = [a for a in args if a not in ("--hostile", "--relais")]
    n = 600_000
    if args[:1] == ["--instrs"]:
        n, args = int(args[1]), args[2:]
    cpu = Probe(emu.load_hex(args[0]))
    init = bytes(cpu.ram)
    try:
        for _ in range(n):
            cpu.step()
    except emu.Violation as e:
        print("ÉCHEC : accès hors plan mémoire :", e)
        return 1
    ok = static_pmp(cpu.cfgs)
    if cpu.bad:
        print("ÉCHEC B : %d accès hors région, par exemple %s" % (len(cpu.bad), cpu.bad[:3]))
        ok = False
    else:
        print("B  accès réussis en mode U (hors fetch) : %s, tous dans la région de leur processus" % cpu.nacc)
    ecalls = [q for q, c in cpu.seq if c == 8]
    exp = [i % 3 for i in range(len(ecalls))]
    if hostile:
        # les fautes sont aussi des trappes qui rendent la main : ordonnancement sur les trappes d'un tour
        turn = []
        for q, c in cpu.seq:
            if not turn or turn[-1] != q:
                turn.append(q)
        exp_t = [i % 3 for i in range(len(turn))]
        sched_ok = turn == exp_t
        print("C  tourniquet (processus de chaque tour, %d tours) : %s" % (len(turn), "OK" if sched_ok else "ÉCHEC"))
    else:
        sched_ok = ecalls == exp and len(ecalls) > 10
        print("C  tourniquet : %d trappes ecall, ordre 0,1,2,0,... : %s" % (len(ecalls), "OK" if sched_ok else "ÉCHEC"))
    ok &= sched_ok
    mexp = [MSG[k % len(MSG)] << 16 for k in range(len(cpu.out))]
    d_ok = cpu.out == mexp and len(cpu.out) > 20
    print("D  sortie : %d écritures sur le port, message répété : %s" % (len(cpu.out), "OK" if d_ok else "ÉCHEC"))
    ok &= d_ok
    if relais:
        bad = [c for c in cpu.calls if c[1] in (1, 2) and (c[0], c[1], c[2]) not in ((0, 1, 0), (2, 2, 0), (1, 2, 1), (2, 1, 1))]
        fwd = [c[3] & 0xFF for c in cpu.calls if c[:3] == (2, 1, 1)]
        r_ok = not bad and len(fwd) > 20 and fwd == [MSG[k % len(MSG)] for k in range(len(fwd))]             and len(fwd) >= len(cpu.out)
        print("R  flux : %d envois du relais (endpoint 1), message dans l'ordre, %d appels hors du plan : %s" % (
            len(fwd), len(bad), "OK" if r_ok else "ÉCHEC"))
        if bad:
            print("   ", bad[:4])
        ok &= r_ok
    tr = cpu.traps
    if hostile:
        f5, f7 = tr.get(5, 0), tr.get(7, 0)
        h_ok = f5 > 0 and f7 > 0 and abs(f5 * 9 - f7 * 5) <= 9 and not (set(tr) - {5, 7, 8})
        print("H  fautes provoquées : cause 5 = %d, cause 7 = %d (5 chargements et 9 rangements par tour) : %s" % (
            f5, f7, "OK" if h_ok else "ÉCHEC"))
        # rien ne change hors du noyau, des régions des autres : code des trois programmes et piles non écrites par 2
        for nm, a, b in (("code producteur", 0x2000, 0x3000), ("code consommateur", 0x3000, 0x4000),
                         ("code du processus 2", 0x1C00, 0x1E00)):
            if bytes(cpu.ram[a:b]) != init[a:b]:
                print("ÉCHEC H : %s modifié" % nm)
                h_ok = False
        ok &= h_ok
    else:
        if set(tr) - {8}:
            print("ÉCHEC : trappes inattendues", tr)
            ok = False
        else:
            print("   trappes : %s" % tr)
    print("%s : %d instructions" % ("OK" if ok else "ÉCHEC", n))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
