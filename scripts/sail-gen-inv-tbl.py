#!/usr/bin/env python3
"""Engendre SailInvTblInst.v : conservation d'[InvM] par les six Zicsr sur mscratch, mepc, mcause, pmpaddr0..3 et pmpcfg0.

Chaque théorème [InvM_CSR_<num>_<reg|imm>] reprend l'instance [equiv_CSR_<num>_<reg|imm>] de SailCsrInst.v / SailCsrInstCfg.v : mêmes
arguments, appliqués à [inv_CSR_reg] ou [inv_CSR_imm] ([SailInvTbl.v]) avec en plus les preuves de cadre ([hFr], [hWf], [hMt], [hGmt]).
Usage : sail-gen-inv-tbl.py   (le dépôt contient exactement la sortie).
"""
import os
import re
import sys

d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "proofs", "sail") + "/"
src = open(d + "SailCsrInst.v", encoding="utf-8").read() + "\n" + open(d + "SailCsrInstCfg.v", encoding="utf-8").read()

HFR = "(fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate))"
HWF = "(fun cs u => ltac:(destruct cs; repeat split; reflexivity))"
HMT = "(fun cs x u => ltac:(destruct cs; reflexivity))"
HGMT = "(fun cs x => ltac:(destruct cs; reflexivity))"

nums = ["340", "341", "342", "3B0", "3B1", "3B2", "3B3", "3A0"]
out = []
for num in nums:
    for kind in ("reg", "imm"):
        name = "equiv_CSR_%s_%s" % (num, kind)
        a = src.index("Theorem %s " % name)
        b = src.index("Qed.", a) + 4
        t = src[a:b]
        t = t.replace("Theorem " + name, "Theorem InvM_CSR_%s_%s" % (num, kind))
        t = t.replace("rel st s -> csr_rel csr_tblA st s.(mpcsrs) ->", "InvM st s.(mpcsrs) -> rel st s ->")
        t = t.replace("/\\ rel st' s' /\\ csr_rel csr_tblA st' s'.(mpcsrs).", "/\\ rel st' s' /\\ InvM st' s'.(mpcsrs) /\\ st' cur_privilege = Machine.")
        t = t.replace("intros Hr Hc Hp Hm", "intros HI Hr Hp Hm")
        t = t.replace("exact (equiv_CSR_%s csr_tblA" % kind, "exact (inv_CSR_%s" % kind)
        t = t.replace('m340_hTbl (Ox"', 'm340_hTbl %s %s %s %s (Ox"' % (HFR, HWF, HMT, HGMT))
        t = t.replace(" Hr Hc Hp Hm", " HI Hr Hp Hm")
        t = t.replace("rel_P_of_A st _ Hc", "csr_rel_P_of_N st _ (proj1 (proj1 HI))")
        # les instances sans `intros` finissent par `op rs1 rd st s).` : rien à changer
        assert "csr_tblA" not in t.replace("exact (inv_", ""), (num, kind, t)
        out.append("  " + t.strip())

hdr = """(** * Conservation de [InvM] par les Zicsr sur mscratch, mepc, mcause, pmpaddr0..3 et pmpcfg0

    [InvM_CSR_<num>_<reg|imm>] : mêmes instances que [equiv_CSR_<num>_<reg|imm>] ([SailCsrInst], [SailCsrInstCfg]), avec [InvM st cs]
    pour hypothèse au lieu de [csr_rel csr_tblA st cs] : Sail et la spécification réussissent, les états finaux sont en relation
    ([rel]), [InvM] se conserve et le privilège reste Machine.  Mêmes préconditions d'écriture que les équivalences : valeur de
    [mcause] acceptée par [legalize_cause] ([okw_cause]), [pmpaddr] strictement sous 2^30, octets de [pmpcfg0] sous 16 ; « non verrouillé »
    se déduit de [InvM].  [mtval] n'est pas dans l'invariant : sa lecture n'est pas couverte.  Fichier engendré par
    [scripts/sail-gen-inv-tbl.py].

    Axiomes : ceux de [SailCsrInst] (extensionnalité fonctionnelle, fonctions du modèle [rv32d.*] mentionnées). *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec Aizelin.Sail.SailEquivCsr
  Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrCause Aizelin.Sail.SailVecLemmas Aizelin.Sail.SailCsrPmpAddr Aizelin.Sail.SailCsrPmpLock
  Aizelin.Sail.SailCsrPmp Aizelin.Sail.SailCsrPmpCfg Aizelin.Sail.SailCsrPmpCfgZ Aizelin.Sail.SailCsrPmpCfgReg
  Aizelin.Sail.SailCsrInst Aizelin.Sail.SailCsrInstCfg Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs
  Aizelin.Sail.SailInvTbl.
Import Defs.
Local Open Scope Z_scope.

Section InstI.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

"""
sys.stdout.write(hdr + "\n\n".join(out) + "\nEnd InstI.\n")
