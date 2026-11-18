#!/usr/bin/env python3
"""Engendre SailInvMemP.v : [InvM] conservé par LW et SW réussis en mode M sous une PMP quelconque qui accepte l'accès.

Pour chaque théorème d'équivalence [equiv_X] listé ci-dessous, [InvM_X] a le même énoncé plus l'hypothèse [InvM st (mpcsrs s)] et la
conclusion [InvM st' (mpcsrs s')].  Chargements : l'état final de Sail est [sset st rd _] (lemme [runm_execute_*] de la chaîne de
refus/réussite), donc [prot_same] ; rangements : l'état de Sail est inchangé.  Côté spécification : [SailNoCsr].
Usage : sail-gen-inv-mem-p.py   (le dépôt contient exactement la sortie).
"""
import os
import re
import sys

d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "proofs", "sail") + "/"

# (théorème, fichier, 'ld' ou 'st', appel du lemme explicite pour les chargements)
ITEMS = [
    ("equiv_LW_P", "SailEquivMemP.v", "ld", "runm_execute_LW_P imm rs1 rd st mem reg"),
    ("equiv_SW_P", "SailEquivMemP.v", "st", None),
    ("equiv_LW_P", "SailEquivMemP.v", "ldp2", "LW_P 4"),
    ("equiv_SW_P", "SailEquivMemP.v", "stp2", "SW_P 4"),
    ("equiv_LB_P", "SailEquivMemPn1.v", "ld", "runm_execute_LOAD1_P imm false rs1 rd st mem reg"),
    ("equiv_LBU_P", "SailEquivMemPn1.v", "ld", "runm_execute_LOAD1_P imm true rs1 rd st mem reg"),
    ("equiv_LH_P", "SailEquivMemPn2.v", "ld", "runm_execute_LOAD2_P imm false rs1 rd st mem reg"),
    ("equiv_LHU_P", "SailEquivMemPn2.v", "ld", "runm_execute_LOAD2_P imm true rs1 rd st mem reg"),
    ("equiv_SB_P", "SailEquivMemPn1.v", "st", None),
    ("equiv_SH_P", "SailEquivMemPn2.v", "st", None),
    ("equiv_LB_P", "SailEquivMemPn1.v", "ldp2", "LB_P 1"),
    ("equiv_LBU_P", "SailEquivMemPn1.v", "ldp2", "LBU_P 1"),
    ("equiv_LH_P", "SailEquivMemPn2.v", "ldp2", "LH_P 2"),
    ("equiv_LHU_P", "SailEquivMemPn2.v", "ldp2", "LHU_P 2"),
    ("equiv_SB_P", "SailEquivMemPn1.v", "stp2", "SB_P 1"),
    ("equiv_SH_P", "SailEquivMemPn2.v", "stp2", "SH_P 2"),
]

hdr = """(** * Conservation de [InvM] par LW et SW en mode M sous une PMP qui accepte l'accès (fichier engendré)

    [InvM_LW_P] et [InvM_SW_P] : [equiv_LW_P] et [equiv_SW_P] (SailEquivMemP) plus [InvM st (mpcsrs s)] et [InvM] sur l'état final.
    [InvM_LW_P2] et [InvM_SW_P2] : l'hypothèse [pmpCheck … Machine = Some (None, st)] est remplacée par [pmp_hi_off st] : [InvM] donne [pmp_csr_rel]
    ([inv_pmp]) et l'absence d'entrée verrouillée ([unlocked4_of_rel]), puis [SailPmpAllowM.pmpCheck_machine_aligned] pour un accès aligné.
    Fichier engendré par [scripts/sail-gen-inv-mem-p.py].

    Axiomes : ceux de [equiv_LW_P] et [equiv_SW_P]. *)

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
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemMachL4 Aizelin.Sail.SailMemMachW4 Aizelin.Sail.SailEquivMemP
  Aizelin.Sail.SailMemMachLd1 Aizelin.Sail.SailMemMachSt1 Aizelin.Sail.SailMemMachLd2 Aizelin.Sail.SailMemMachSt2 Aizelin.Sail.SailEquivMemPn1 Aizelin.Sail.SailEquivMemPn2
  Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailCsrInstCfg Aizelin.Sail.SailPmpAllowM Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs
  Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailNoCsr Aizelin.Sail.SailInvNoncsr Aizelin.Sail.SailInvMem.
Import Defs.
Local Open Scope Z_scope.

Ltac spec_all H :=
  cbv zeta in H;
  repeat match type of H with
    | ?A -> _ => let X := fresh "X" in assert (X: A) by assumption; specialize (H X); clear X
    end.

Lemma hp_M st (a: mword 34) (N: Z) (access: MemoryAccessType mem_payload) (at_: riscv.Spec.Machine.AccessType) (cfg0 a0 a1 a2 a3: Z) :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> (forall i, 0 <= i < 4 -> pmpLocked (vec_access_dec (st pmpcfg_n) i) = false) -> pmp_hi_off st ->
  (N = 1 \\/ N = 2 \\/ N = 4) -> uint a mod N = 0 -> acc3 access ->
  run (pmpCheck (Physaddr a) N access Machine) st = Some (None, st).
Proof.
  intros R Hun Hhi HN Hm Hacc.
  assert (HF: exists f, run (accessFaultFromAccessType access) st = Some (f, st)) by (destruct Hacc as [-> | [-> | ->]]; eexists; reflexivity).
  destruct HF as [f HF].
  exact (pmpCheck_machine_aligned st cfg0 a0 a1 a2 a3 a N access at_ f R Hun Hhi HN Hm Hacc HF).
Qed.

Lemma uint_zext34 (va: mword 32) : uint (zero_extend' 34 va : mword 34) = uint va.
Proof. unfold zero_extend'. change 34 with 34. erewrite uint_zext; [reflexivity|lia|lia]. Qed.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

"""

out = []
for name, f, kind, call in ITEMS:
    src = open(d + f, encoding="utf-8").read()
    a = src.index("Theorem " + name + " ")
    b = src.index("Proof.", a)
    st = src[a:b]
    header = st[: st.index(":\n") if ":\n" in st else st.index(" :")]
    # noms des binders : mots simples puis groupes (a b: T) avant le premier « : » de tête
    head = st[len("Theorem " + name):]
    head = head[: head.index(" :\n")] if " :\n" in head else head[: head.index(" :")]
    names = []
    for tok in re.findall(r"\(([^():]*?):[^()]*(?:\([^()]*\)[^()]*)*\)|([A-Za-z_][A-Za-z0-9_']*)", head):
        if tok[0]:
            names += tok[0].split()
        elif tok[1]:
            names.append(tok[1])
    stmt = st.rstrip()
    assert stmt.endswith("."), name
    stmt = stmt[:-1]
    assert "\n    exists " in stmt, name
    stmt = stmt.replace("Theorem " + name, "Theorem InvM_" + name[len("equiv_"):], 1)
    stmt = stmt.replace("\n    exists ", "\n    InvM st (mpcsrs s) ->\n    exists ", 1)
    if kind in ("st2", "ld2"):
        stmt, nsub = re.subn(r"\n    pmp_csr_rel st [^\n]*->", "", stmt, count=1)
        assert nsub == 1, name
    if kind in ("ldp2", "stp2"):
        stmt, nsub = re.subn(r"\n    run \(pmpCheck [^\n]*->", "\n    pmp_hi_off st ->", stmt, count=1)
        assert nsub == 1, name
        stmt = stmt.replace("Theorem InvM_" + name[len("equiv_"):], "Theorem InvM_" + name[len("equiv_"):] + "2", 1)
    if kind in ("ld", "ld2", "ldp2"):
        stmt += " /\\ InvM st' (mpcsrs s')."
    else:
        stmt += " /\\ InvM st (mpcsrs s')."
    args = " ".join(names)
    body = ["  Proof.", "    intros.",
            "    pose proof (%s %s) as Heq. spec_all Heq." % (name, args)]
    if kind == "ld2":
        base, width = call.split()
        body = ["  Proof.", "    intros.",
                "    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp end.",
                "    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.",
                "    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) %s (Load Data) User) st = Some (None, st))." % width,
                "    { eapply (hp_load st s _ _ %s); [lia | exact Hvaaddr | assumption | exact Hpmp | assumption]. }" % width,
                "    pose proof (InvM_%s st mem s imm rs1 rd reg z) as Heq. spec_all Heq. exact Heq." % base,
                "  Qed."]
    elif kind == "ldp2":
        base, width = call.split()
        body = ["  Proof.", "    intros.",
                "    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp; pose proof (unlocked4_of_rel st _ (csr_rel_P_of_N st _ (proj1 (proj1 HI)))) as Hun end.",
                "    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.",
                "    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) %s (Load Data) Machine) st = Some (None, st))." % width,
                "    { refine (hp_M st _ %s (Load Data) Spec.Machine.Load _ _ _ _ _ Hpmp Hun _ ltac:(lia) _ ltac:(left; reflexivity)); [assumption | rewrite uint_zext34; first [assumption | apply Z.mod_1_r]]. }" % width,
                "    pose proof (InvM_%s st mem s imm rs1 rd reg z) as Heq. spec_all Heq. exact Heq." % base,
                "  Qed."]
    elif kind == "stp2":
        base, width = call.split()
        body = ["  Proof.", "    intros.",
                "    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp; pose proof (unlocked4_of_rel st _ (csr_rel_P_of_N st _ (proj1 (proj1 HI)))) as Hun end.",
                "    match goal with Hr: rel st s |- _ => pose proof (va_addr_eq st s imm rs1 Hr) as Hvaaddr end.",
                "    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm)))) %s (Store Data) Machine) st = Some (None, st))." % width,
                "    { refine (hp_M st _ %s (Store Data) Spec.Machine.Store _ _ _ _ _ Hpmp Hun _ ltac:(lia) _ ltac:(right; left; reflexivity)); [assumption | rewrite uint_zext34; first [assumption | apply Z.mod_1_r]]. }" % width,
                "    pose proof (InvM_%s st mem s imm rs2 rs1 reg m2) as Heq. spec_all Heq." % base,
                "    destruct Heq as (mm & s1 & R & E & Hr & Hm0 & HIn).",
                "    exists mm, s1. exact (conj R (conj E (conj Hr (conj Hm0 HIn)))).",
                "  Qed."]
    elif kind == "st2":
        body = ["  Proof.", "    intros.",
                "    match goal with HI: InvM st (mpcsrs s) |- _ => pose proof (inv_pmp st _ (proj1 HI)) as Hpmp end.",
                "    pose proof (%s %s) as Heq. spec_all Heq." % (name, args),
                "    destruct Heq as (mm & s1 & R & E & Hr & Hm0).",
                "    exists mm, s1. refine (conj R (conj E (conj Hr (conj Hm0 _)))).",
                "    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_st _ st s s1 HI E) end.",
                "  Qed."]
    elif kind == "ld":
        body += ["    destruct Heq as (st1 & s1 & R & E & Hr & Hm0).",
                 "    pose proof R as R0.",
                 "    pose proof (%s) as Hlem. spec_all Hlem. destruct Hlem as (dd & _ & R2)." % call,
                 "    rewrite R2 in R. injection R as Hst.",
                 "    exists st1, s1. refine (conj R0 (conj E (conj Hr (conj Hm0 _)))).",
                 "    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_ld _ st st1 s s1 _ _ (eq_sym Hst) HI E) end.",
                 "  Qed."]
    elif kind == "st":
        body += ["    destruct Heq as (mm & s1 & R & E & Hr & Hm0).",
                 "    exists mm, s1. refine (conj R (conj E (conj Hr (conj Hm0 _)))).",
                 "    match goal with HI: InvM st (mpcsrs s) |- _ => exact (finish_st _ st s s1 HI E) end.",
                 "  Qed."]
    out.append("  " + stmt.strip() + "\n" + "\n".join(body))

sys.stdout.write(hdr + "\n\n".join(out) + "\nEnd T.\n")
