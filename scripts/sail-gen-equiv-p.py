#!/usr/bin/env python3
"""Engendre proofs/sail/SailEquivMemP.v : équivalence de Sail et de la spécification pour LW et SW en mode M sous une PMP qui accepte l'accès.

Même transformation que scripts/sail-gen-equiv-u.py pour le mode M : [equiv_LW] et [equiv_SW] de SailEquivMem, où l'hypothèse « seize pmpcfg à A = OFF »
est remplacée par [run (pmpCheck (Physaddr a) 4 (Load Data | Store Data) Machine) st = Some (None, st)] ; [runm_execute_LW_P] et [runm_execute_SW_P]
(SailMemMachL4, SailMemMachW4) remplacent [runm_execute_LW] et [runm_execute_SW].

Usage : sail-gen-equiv-p.py > proofs/sail/SailEquivMemP.v
"""
import os
d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "proofs", "sail") + "/"
c = open(d + "SailEquivMem.v", encoding="utf-8").read()
old = "(forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b\"00\") : mword 2)) ->"

a = c.index("  Theorem equiv_LW ")
b = c.index("  Qed.", a) + len("  Qed.")
t = c[a:b]
t = t.replace("Theorem equiv_LW ", "Theorem equiv_LW_P ", 1)
assert t.count(old) == 1
t = t.replace(old, "run (pmpCheck (Physaddr (zero_extend' 34 va)) 4 (Load Data) Machine) st = Some (None, st) ->")
t = t.replace("runm_execute_LW imm rs1 rd st mem reg", "runm_execute_LW_P imm rs1 rd st mem reg")
assert "runm_execute_LW_P" in t

a2 = c.index("  Theorem equiv_SW ")
b2 = c.index("  Qed.", a2) + len("  Qed.")
t2 = c[a2:b2]
t2 = t2.replace("Theorem equiv_SW ", "Theorem equiv_SW_P ", 1)
assert t2.count(old) == 1
t2 = t2.replace(old, "run (pmpCheck (Physaddr (zero_extend' 34 va)) 4 (Store Data) Machine) st = Some (None, st) ->")
t2 = t2.replace("runm_execute_SW imm rs2 rs1 st mem reg", "runm_execute_SW_P imm rs2 rs1 st mem reg")
assert "runm_execute_SW_P" in t2

hdr = '''(** * Équivalence du modèle Sail et de la spécification pour LW et SW en mode M sous une PMP qui accepte l'accès (engendré par scripts/sail-gen-equiv-p.py)

    [equiv_LW_P] : comme [SailEquivMem.equiv_LW], mais la PMP de Sail est quelconque pourvu que [pmpCheck] accepte l'accès
    ([run (pmpCheck (Physaddr a) 4 (Load Data) Machine) st = Some (None, st)], que [SailPmpAllowM.pmpCheck_machine_aligned] établit sous
    [pmp_csr_rel]).  [equiv_SW_P] : de même pour SW.  Les autres hypothèses et la conclusion sont celles de [equiv_LW] et [equiv_SW].

    Axiomes : ceux de [equiv_LW] et [equiv_SW]. *)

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
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv
  Aizelin.Sail.SailBits Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailSpecMem
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemMachL4 Aizelin.Sail.SailMemMachW4.
Import Defs.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

'''
import sys
sys.stdout.write(hdr + t + "\n\n" + t2 + "\nEnd T.\n")
