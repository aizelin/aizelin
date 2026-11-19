#!/usr/bin/env python3
"""Engendre proofs/sail/SailFullMemP.v : décodage puis exécution des huit accès mémoire en mode M, sous une PMP quelconque qui accepte l'accès.

Même transformation que scripts/sail-gen-full-mem-u.py (variante U) pour le mode M : [full_X] de SailFullMem où l'hypothèse « seize pmpcfg à A = OFF »
est remplacée par [run (pmpCheck (Physaddr a) N (Load Data | Store Data) Machine) st = Some (None, st)] et [equiv_X] par [equiv_X_P].

Usage : sail-gen-full-mem-p.py > proofs/sail/SailFullMemP.v
"""
import os, sys

d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "proofs", "sail") + "/"
c = open(d + "SailFullMem.v", encoding="utf-8").read()
NL = chr(10)
info = {"LB": (1, "Load"), "LH": (2, "Load"), "LW": (4, "Load"), "LBU": (1, "Load"), "LHU": (2, "Load"),
        "SB": (1, "Store"), "SH": (2, "Store"), "SW": (4, "Store")}
OLDH = "(forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b\"00\") : mword 2)) ->"
blocks = []
for n in ["LB", "LH", "LW", "LBU", "LHU", "SB", "SH", "SW"]:
    a = c.index("  Theorem full_%s " % n)
    b = c.index("  Qed.", a) + len("  Qed.")
    t = c[a:b]
    N, kind = info[n]
    t = t.replace("Theorem full_%s " % n, "Theorem full_%s_P " % n, 1)
    assert t.count(OLDH) == 1, n
    t = t.replace(OLDH, "run (pmpCheck (Physaddr (zero_extend' 34 va)) %d (%s Data) Machine) st = Some (None, st) ->" % (N, kind))
    old = "(equiv_%s st mem s " % n
    assert t.count(old) == 1, n
    t = t.replace(old, "(equiv_%s_P st mem s " % n)
    blocks.append(t)

hdr = '''(** * Décodage puis exécution des accès mémoire en mode M sous une PMP qui accepte l'accès (engendré par scripts/sail-gen-full-mem-p.py)

    [full_X_P] pour les huit accès mémoire (LB, LH, LW, LBU, LHU, SB, SH, SW) : comme [SailFullMem.full_X], avec l'hypothèse
    [run (pmpCheck (Physaddr a) N (Load Data | Store Data) Machine) st = Some (None, st)] à la place des seize [pmpcfg] à A = OFF
    (elle s'établit par [SailPmpAllowM.pmpCheck_machine_aligned] pour un accès aligné) ; [equiv_X_P] remplace [equiv_X].

    Axiomes : ceux de [SailFullMem]. *)

From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine.
Require Import riscv.Platform.Memory riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform processor.SpecExec.
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailExec Aizelin.Sail.SailArith
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeZLemmas Aizelin.Sail.SailDecodeBridge
  Aizelin.Sail.SailDecodeZMem Aizelin.Sail.SailRegs Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailMemAccess
  Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailMemLoad1 Aizelin.Sail.SailMemLoad2
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailEquivLoad1 Aizelin.Sail.SailEquivLoad2 Aizelin.Sail.SailEquivStore1 Aizelin.Sail.SailEquivStore2
  Aizelin.Sail.SailDec_LW Aizelin.Sail.SailDec_LB Aizelin.Sail.SailDec_LH Aizelin.Sail.SailDec_LBU Aizelin.Sail.SailDec_LHU
  Aizelin.Sail.SailDec_SW Aizelin.Sail.SailDec_SB Aizelin.Sail.SailDec_SH Aizelin.Sail.SailFullMem
  Aizelin.Sail.SailEquivMemP Aizelin.Sail.SailEquivMemPn1 Aizelin.Sail.SailEquivMemPn2.
Import Defs.
Local Open Scope Z_scope.

Section Full.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

'''
sys.stdout.write(hdr + (NL + NL).join(blocks) + NL + "End Full." + NL)
