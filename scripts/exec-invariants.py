#!/usr/bin/env python3
"""Banc d'invariants sur l'exécution réelle de l'image, interruptions comprises (docs/exec-invariants.md).

C'est un TEST, pas une preuve : chaque prédicat de verif/invariants/*.py est une traduction à la main d'un énoncé Rocq
(fichier:ligne en commentaire) et peut diverger de l'original.  Un prédicat qui casse désigne un énoncé à revoir AVANT de
le prouver ; un prédicat qui tient ne prouve rien.

Usage : exec-invariants.py [--instrs N] [--scenario S]... [--only NOM,...] [--list] [--image KImageWords.v|DOSSIER_hex]
  S = none | at:K (mtimecmp = K : MTIP monte au pas K et reste, comme un CLINT) | pulse:K (MTIP un seul pas, oracle)
      | rand:GRAINE[:P] (MTIP aléatoire par pas, probabilité P, 0.01 par défaut ; oracle de PrivPlatform.v l.281)
Sortie : par scénario, le premier pas qui casse chaque prédicat, avec l'état complet ; code 1 si un prédicat casse."""
import argparse
import importlib
import importlib.util
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, ROOT)
_sp = importlib.util.spec_from_file_location("image_emu", os.path.join(HERE, "image-emu.py"))
emu = importlib.util.module_from_spec(_sp)
_sp.loader.exec_module(emu)

MODS = ["static", "smoke", "irqoff", "armed", "hinone", "axs"]


def predicates():
    d = os.path.join(ROOT, "verif", "invariants")
    names = sorted(f[:-3] for f in os.listdir(d) if f.endswith(".py") and f != "__init__.py")
    out = []
    for n in names:
        out += importlib.import_module("verif.invariants." + n).PREDICATES
    return out


class Ctx:
    pass


def make_cpu(path, scen):
    cpu = emu.Cpu(emu.load_hex(path) if not path.endswith(".v") else emu.load_image(path))
    kind, *a = scen.split(":")
    if kind == "at":
        cpu.mtimecmp = int(a[0])
    elif kind == "pulse":
        k = int(a[0])
        cpu.timer_wire = lambda s, k=k: s == k
    elif kind == "rand":
        rng, p = random.Random(int(a[0])), float(a[1]) if len(a) > 1 else 0.01
        cache = {}
        cpu.timer_wire = lambda s: cache.setdefault(s, rng.random() < p)
    elif kind != "none":
        sys.exit("scénario inconnu : " + scen)
    return cpu


def dump(cpu, ctx, trace):
    from verif.invariants import cur, ctx_pc
    r = ["  état complet au pas %d (scénario %s) :" % (ctx.step, ctx.scen),
         "    pc %#x  priv %d  pc avant le pas %#x  mot %s  irq prise %s" % (cpu.pc, cpu.priv, ctx.pc0, "%#010x" % ctx.ins if ctx.ins is not None else "-", ctx.irq),
         "    x : " + " ".join("x%d=%#x" % (i, v) for i, v in enumerate(cpu.x) if v),
         "    csr : " + " ".join("%#x=%#x" % (k, v) for k, v in sorted(cpu.csr.items())),
         "    mstatus MIE=%d MPIE=%d MPP=%d ; mtip=%s msip=%d mtimecmp=%#x ; sorties %d ; traps %s ; irqs %s" % (
             (cpu.csr[0x300] >> 3) & 1, (cpu.csr[0x300] >> 7) & 1, (cpu.csr[0x300] >> 11) & 3, cpu.mtip(), cpu.msip, cpu.mtimecmp, len(cpu.out), cpu.traps, cpu.irqs),
         "    noyau : cur=%d, pc sauvés des contextes %s" % (cur(cpu), [hex(ctx_pc(cpu, p)) for p in range(3)]),
         "    derniers pas (pc, mot) : " + " ".join("%#x:%s" % (p, "%08x" % i if i is not None else "irq") for p, i in trace)]
    return "\n".join(r)


def run(path, scen, n, preds):
    cpu = make_cpu(path, scen)
    ctx = Ctx()
    ctx.cpu, ctx.scen, ctx.st = cpu, scen, {}
    ctx.step, ctx.pc0, ctx.priv0, ctx.ins, ctx.irq, ctx.violation, ctx.is_mret = 0, 0, 3, None, None, None, False
    firsts, sts = {}, {p.name: {} for p in preds}
    trace = []
    cur_ins = [None]
    cpu.fetch_log = lambda pc, w: cur_ins.__setitem__(0, w)

    def check(phase):
        for p in preds:
            if p.name in firsts or p.phase != phase:
                continue
            ctx.st = sts[p.name]
            msg = p.fn(ctx)
            if msg:
                firsts[p.name] = (ctx.step, msg, dump(cpu, ctx, trace))
    check("init")
    for i in range(n):
        ctx.step, ctx.pc0, ctx.priv0, cur_ins[0], ctx.violation = i + 1, cpu.pc, cpu.priv, None, None
        irq0 = sum(cpu.irqs.values())
        try:
            cpu.step()
        except emu.Violation as e:
            ctx.violation = str(e)
        ctx.ins, ctx.irq = cur_ins[0], (cpu.csr[0x342] & 0xFF if sum(cpu.irqs.values()) > irq0 else None)
        ctx.is_mret = ctx.ins == 0x30200073
        trace = (trace + [(ctx.pc0, ctx.ins)])[-10:]
        check("step")
        if ctx.violation:
            break
    return cpu, firsts


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--instrs", type=int, default=200000)
    ap.add_argument("--scenario", action="append")
    ap.add_argument("--only")
    ap.add_argument("--list", action="store_true")
    ap.add_argument("--image", default=os.path.join(ROOT, "proofs", "kernel", "KImageWords.v"))
    a = ap.parse_args()
    preds = predicates()
    if a.list:
        for p in preds:
            print("%-22s %-5s %s" % (p.name, p.phase, p.ref))
        return 0
    if a.only:
        preds = [p for p in preds if p.name in a.only.split(",")]
    bad = 0
    for scen in a.scenario or ["none", "at:10", "at:300", "at:5000", "pulse:50", "rand:1", "rand:2:0.05"]:
        cpu, firsts = run(a.image, scen, a.instrs, preds)
        print("== scénario %s : %d pas, %d sorties, traps %s, interruptions %s" % (scen, a.instrs, len(cpu.out), cpu.traps, cpu.irqs))
        for p in preds:
            if p.name in firsts:
                s, m, d = firsts[p.name]
                if p.known:
                    print("  CASSE %-22s au pas %d (attendu : %s) : %s" % (p.name, s, p.known, m))
                    continue
                bad += 1
                print("  CASSE %-22s au pas %d : %s\n  (%s)\n%s" % (p.name, s, m, p.ref, d))
            else:
                print("  tient %-22s (%s)%s" % (p.name, p.ref, "  [attendu faux : %s]" % p.known if p.known else ""))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
