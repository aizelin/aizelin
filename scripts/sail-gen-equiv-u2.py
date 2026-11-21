import re
d = str(__import__("pathlib").Path(__file__).resolve().parent.parent / "proofs" / "sail") + "/"
c = open(d + "SailEquivMemU.v", encoding="utf-8").read()

def stmt(name):
    a = c.index("  Theorem %s " % name)
    b = c.index("  Proof.", a)
    return c[a:b]

LDH = "run (pmpCheck (Physaddr (zero_extend' 34 va)) 4 (Load Data) User) st = Some (None, st) ->"
STH = "run (pmpCheck (Physaddr (zero_extend' 34 va)) 4 (Store Data) User) st = Some (None, st) ->"
REL = ("pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->")

lw = stmt("equiv_LW_U")
assert lw.count(LDH) == 1
lw = lw.replace(LDH, REL).replace("Theorem equiv_LW_U ", "Theorem equiv_LW_U2 ", 1)
sw = stmt("equiv_SW_U")
assert sw.count(STH) == 1
sw = sw.replace(STH, REL).replace("Theorem equiv_SW_U ", "Theorem equiv_SW_U2 ", 1)

PRE = '''  Proof.
    intros off va addr Hrel Hmr Hc Hsm Hmp Hal Hcsr %s.
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    assert (Hva: va = to_mw addr) by (subst va addr off; rewrite G1, br_ext, br_add; reflexivity).
    assert (Hua: uint va = Zmod.unsigned addr) by (rewrite Hva, uint_to_mw; reflexivity).
    assert (Hz: uint (zero_extend' 34 va : mword 34) = uint va).
    { unfold zero_extend'. change 34 with 34. erewrite uint_zext; [reflexivity|lia|lia]. }
    assert (HF: exists f, run (accessFaultFromAccessType (%s Data)) st = Some (f, st)) by (eexists; reflexivity).
    destruct HF as [f HF].
    assert (Hok: PmpSpec.pmp_ok (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) Spec.Machine.User Spec.Machine.%s (uint (zero_extend' 34 va : mword 34)) 4 = true).
    { rewrite Hz, Hua. unfold pmp_gate, pmp_okR in %s. rewrite Hsm in %s. cbn [data_mode ld_access] in %s. exact %s. }
    pose proof (pmpCheck_user_of_pmp_ok st _ _ _ _ _ (zero_extend' 34 va) 4 (%s Data) Spec.Machine.%s f Hcsr ltac:(lia) ltac:(%s) HF Hok) as HP.
    exact (%s st mem s imm %s reg %s Hrel Hmr Hc Hsm Hmp Hal HP Hm %s Hpal Hh Hg %s).
  Qed.
'''
lw_proof = PRE % ("Hm Hr Hpal Hh Hg Hl", "Load", "Load", "Hg", "Hg", "Hg", "Hg", "Load", "Load",
                  "left; split; reflexivity", "equiv_LW_U", "rs1 rd", "z", "Hr", "Hl")
sw_proof = PRE % ("Hm Hw Hpal Hh Hg Hs", "Store", "Store", "Hg", "Hg", "Hg", "Hg", "Store", "Store",
                  "right; split; reflexivity", "equiv_SW_U", "rs2 rs1", "m2", "Hw", "Hs")
# equiv_SW_U : arguments (imm rs2 rs1 reg m2)
sw_proof = sw_proof.replace("st mem s imm rs2 rs1 reg m2", "st mem s imm rs2 rs1 reg m2")
sw_proof = sw_proof.replace("pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.", "pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.")

hdr = '''(** * LW et SW en mode U : la PMP de la spécification suffit

    Comme [SailEquivMemU.equiv_LW_U] et [equiv_SW_U], mais l'hypothèse « [pmpCheck] de Sail accepte l'accès » est remplacée par la
    relation [SailPmpRel2.pmp_csr_rel] entre les registres PMP de Sail (entrées 0 à 3) et ceux de la machine de la spécification
    ([pmpcfg0], [pmpaddr0..3] de [mpcsrs]) : [pmp_gate] accepté côté spécification (hypothèse conservée) entraîne, par
    [SailPmpRel2.pmpCheck_user_of_pmp_ok], que [pmpCheck] accepte côté Sail.  Il ne reste donc qu'une hypothèse de PMP, celle de la
    spécification, plus la relation des CSR.  Le refus (faute d'accès des deux côtés) n'est pas traité.

    Axiomes : ceux de [equiv_LW_U] et [equiv_SW_U]. *)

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
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemUserL2 Aizelin.Sail.SailMemUserW Aizelin.Sail.SailEquivMemU Aizelin.Sail.SailPmpRel2.
Import Defs.
Local Open Scope Z_scope.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

'''
open(d + "SailEquivMemU2.v", "w", encoding="utf-8").write(hdr + lw + lw_proof + "\n" + sw + sw_proof + "End T.\n")
