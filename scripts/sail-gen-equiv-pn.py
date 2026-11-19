#!/usr/bin/env python3
"""Engendre proofs/sail/SailEquivMemPn<N>.v (N = 1 ou 2) : équivalence de Sail et de la spécification pour les chargements et rangements d'un octet (N = 1 : LB, LBU, SB)
ou d'un demi-mot (N = 2 : LH, LHU, SH) en mode M sous une PMP qui accepte l'accès.

Même transformation que scripts/sail-gen-user-eq.py pour le mode M : théorèmes de SailEquivLoad<N> et SailEquivStore<N> où l'hypothèse
« seize pmpcfg à A = OFF » est remplacée par [run (pmpCheck (Physaddr a) N (Load Data | Store Data) Machine) st = Some (None, st)] ; noms suffixés _P.

Usage : sail-gen-equiv-pn.py N > proofs/sail/SailEquivMemPn<N>.v
"""
import os, re, sys

N = int(sys.argv[1])
d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "proofs", "sail") + "/"
def rd(f): return open(d + f, encoding="utf-8").read()
ld, st = rd("SailEquivLoad%d.v" % N), rd("SailEquivStore%d.v" % N)
L_NAMES = {1: ["equiv_LOAD1", "equiv_LB", "equiv_LBU"], 2: ["equiv_LOAD2", "equiv_LH", "equiv_LHU"]}[N]
S_NAME = {1: "equiv_SB", 2: "equiv_SH"}[N]

def thm(s, name):
    a = s.index("  Theorem %s " % name)
    b = s.index("  Qed.", a) + len("  Qed.")
    return s[a:b]

OLDH = "(forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b\"00\") : mword 2)) ->"
ren = {n: n + "_P" for n in L_NAMES + [S_NAME]}
ren["runm_execute_LOAD%d" % N] = "runm_execute_LOAD%d_P" % N
ren["runm_execute_STORE%d" % N] = "runm_execute_STORE%d_P" % N

def to_p(t, kind):
    assert t.count(OLDH) == 1
    t = t.replace(OLDH, "run (pmpCheck (Physaddr (zero_extend' 34 va)) %d (%s Data) Machine) st = Some (None, st) ->" % (N, kind))
    for k in sorted(ren, key=len, reverse=True):
        t = re.sub(r"\b" + re.escape(k) + r"\b", ren[k], t)
    return t

blocks = [to_p(thm(ld, n), "Load") for n in L_NAMES] + [to_p(thm(st, S_NAME), "Store")]

hdr = '''(** * Chargements et rangements de %d octet(s) en mode M sous une PMP qui accepte l'accès : équivalence Sail / spécification (engendré par scripts/sail-gen-equiv-pn.py)

    Comme [SailEquivMemP.equiv_LW_P] / [equiv_SW_P] pour la largeur %d : [%s_P] (générique), [%s_P], [%s_P], [%s_P] ;
    l'hypothèse sur [pmpCheck] de Sail est celle de [SailMemMachLd%d] et [SailMemMachSt%d].

    Axiomes : ceux de [SailEquivLoad%d] et [SailEquivStore%d]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv
  Aizelin.Sail.SailBits Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailSpecMem
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemRelW Aizelin.Sail.SailEquivLoad%d Aizelin.Sail.SailEquivStore%d
  Aizelin.Sail.SailSpecMem%d Aizelin.Sail.SailSpecStore%d Aizelin.Sail.SailMemLoad%d Aizelin.Sail.SailMemAccessW%d
  Aizelin.Sail.SailMemMachLd%d Aizelin.Sail.SailMemMachSt%d.
Import Defs.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

''' % ((N, N, L_NAMES[0], L_NAMES[1], L_NAMES[2], S_NAME, N, N, N, N) + (N,) * 8)
NL = chr(10)
sys.stdout.write(hdr + (NL + NL).join(blocks) + NL + "End T.\n")
