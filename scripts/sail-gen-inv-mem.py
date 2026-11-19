#!/usr/bin/env python3
"""Engendre SailInvMem.v : [InvM] conservé par les chargements et rangements réussis en mode U (et SW en mode M).

Pour chaque théorème d'équivalence [equiv_X] listé ci-dessous, [InvM_X] a le même énoncé plus l'hypothèse [InvM st (mpcsrs s)] et la
conclusion [InvM st' (mpcsrs s')].  Chargements : l'état final de Sail est [sset st rd _] (lemme [runm_execute_*] de la chaîne de
refus/réussite), donc [prot_same] ; rangements : l'état de Sail est inchangé.  Côté spécification : [SailNoCsr].
Usage : sail-gen-inv-mem.py   (le dépôt contient exactement la sortie).
"""
import os
import re
import sys

d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "proofs", "sail") + "/"

# (théorème, fichier, 'ld' ou 'st', appel du lemme explicite pour les chargements)
ITEMS = [
    ("equiv_LW", "SailEquivMem.v", "ld", "runm_execute_LW imm rs1 rd st mem reg"),
    ("equiv_LW_U", "SailEquivMemU.v", "ld", "runm_execute_LW_U imm rs1 rd st mem reg"),
    ("equiv_LB_U", "SailEquivMemUn1.v", "ld", "runm_execute_LOAD1_U imm false rs1 rd st mem reg"),
    ("equiv_LBU_U", "SailEquivMemUn1.v", "ld", "runm_execute_LOAD1_U imm true rs1 rd st mem reg"),
    ("equiv_LH_U", "SailEquivMemUn2.v", "ld", "runm_execute_LOAD2_U imm false rs1 rd st mem reg"),
    ("equiv_LHU_U", "SailEquivMemUn2.v", "ld", "runm_execute_LOAD2_U imm true rs1 rd st mem reg"),
    ("equiv_SW", "SailEquivMem.v", "st", None),
    ("equiv_SW_U", "SailEquivMemU.v", "st", None),
    ("equiv_SW_U2", "SailEquivMemU2.v", "st2", None),
    ("equiv_LW_U2", "SailEquivMemU2.v", "ld2", "LW_U 4"),
    ("equiv_LB_U2", "SailEquivMemUn1.v", "ld2", "LB_U 1"),
    ("equiv_LBU_U2", "SailEquivMemUn1.v", "ld2", "LBU_U 1"),
    ("equiv_LH_U2", "SailEquivMemUn2.v", "ld2", "LH_U 2"),
    ("equiv_LHU_U2", "SailEquivMemUn2.v", "ld2", "LHU_U 2"),
    ("equiv_SB_U", "SailEquivMemUn1.v", "st", None),
    ("equiv_SB_U2", "SailEquivMemUn1.v", "st2", None),
    ("equiv_SH_U", "SailEquivMemUn2.v", "st", None),
    ("equiv_SH_U2", "SailEquivMemUn2.v", "st2", None),
]

hdr = """(** * Conservation de [InvM] par les chargements et rangements réussis

    [InvM_<X>] pour les théorèmes [equiv_<X>] des chargements (LW en modes M et U, LB, LBU, LH, LHU : variantes à hypothèse [pmpCheck]) et des
    rangements (SW en modes M et U, SB et SH en mode U, variantes [pmpCheck] et [pmp_gate]) : mêmes hypothèses plus [InvM st (mpcsrs s)],
    mêmes conclusions plus [InvM] sur l'état final.  Chargements : l'état de Sail est [sset st rd _] par le lemme [runm_execute_*] et
    l'unicité du résultat de [runm] ; rangements : l'état de Sail ne change pas ; côté spécification, [SailNoCsr] donne [mpcsrs] inchangé.
    Fichier engendré par [scripts/sail-gen-inv-mem.py].

    Axiomes : ceux des équivalences correspondantes. *)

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
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailMemUserL2 Aizelin.Sail.SailMemUserW Aizelin.Sail.SailEquivMemU Aizelin.Sail.SailEquivMemU2
  Aizelin.Sail.SailEquivMemUn1 Aizelin.Sail.SailEquivMemUn2 Aizelin.Sail.SailMemUserLd1 Aizelin.Sail.SailMemUserLd2
  Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailNoCsr
  Aizelin.Sail.SailInvNoncsr.
Import Defs.
Local Open Scope Z_scope.

Ltac spec_all H :=
  cbv zeta in H;
  repeat match type of H with
    | ?A -> _ => let X := fresh "X" in assert (X: A) by assumption; specialize (H X); clear X
    end.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Lemma finish_ld (i: InstructionI) (st st1: sstate) (s s1: MPrivMachine) (rd: regidx) (v: mword 32) :
    st1 = sset st (ridx rd) v -> InvM st (mpcsrs s) ->
    exec_free (Execute.execute (IInstruction i)) s = ONormal tt s1 -> InvM st1 (mpcsrs s1).
  Proof. intros H HI E. subst st1. exact (finish_I i st _ s s1 (prot_same_sset st (ridx rd) v) HI E). Qed.

  Lemma finish_st (i: InstructionI) (st: sstate) (s s1: MPrivMachine) :
    InvM st (mpcsrs s) -> exec_free (Execute.execute (IInstruction i)) s = ONormal tt s1 -> InvM st (mpcsrs s1).
  Proof. intros HI E. exact (finish_I i st st s s1 (fun r _ => eq_refl) HI E). Qed.

  Lemma va_addr_eq st (s: MPrivMachine) (imm: mword 12) (rs1: regidx) :
    rel st s -> uint (add_vec (sget st (ridx rs1)) (sign_extend' 32 imm))
      = Zmod.unsigned (Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm))).
  Proof.
    intros Hrel. pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    assert (Hva: add_vec (sget st (ridx rs1)) (sign_extend' 32 imm) = to_mw (Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)))).
    { rewrite G1, br_ext, br_add. reflexivity. }
    rewrite Hva, uint_to_mw. reflexivity.
  Qed.

  Lemma hp_load st (s: MPrivMachine) (va: mword 32) (addr: W) (N: Z) :
    0 < N < 2 ^ 32 -> uint va = Zmod.unsigned addr -> s.(mpmode) = Spec.Machine.User ->
    pmp_csr_rel st (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) ->
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) N = true ->
    run (pmpCheck (Physaddr (zero_extend' 34 va)) N (Load Data) User) st = Some (None, st).
  Proof.
    intros HN Hua Hsm Hcsr Hg.
    assert (Hz: uint (zero_extend' 34 va : mword 34) = uint va).
    { unfold zero_extend'. change 34 with 34. erewrite uint_zext; [reflexivity|lia|lia]. }
    assert (HF: exists f, run (accessFaultFromAccessType (Load Data)) st = Some (f, st)) by (eexists; reflexivity).
    destruct HF as [f HF].
    assert (Hok: PmpSpec.pmp_ok (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) Spec.Machine.User Spec.Machine.Load (uint (zero_extend' 34 va : mword 34)) N = true).
    { rewrite Hz, Hua. unfold pmp_gate, pmp_okR in Hg. rewrite Hsm in Hg. cbn [data_mode ld_access] in Hg. exact Hg. }
    exact (pmpCheck_user_of_pmp_ok st _ _ _ _ _ (zero_extend' 34 va) N (Load Data) Spec.Machine.Load f Hcsr HN ltac:(left; split; reflexivity) HF Hok).
  Qed.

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
    if kind in ("ld", "ld2"):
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
