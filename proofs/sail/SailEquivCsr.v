(** * CSR : relation [csr_rel] et équivalence de `CSRRW` sur `mscratch`

    [csr_rel tbl st cs] : pour chaque entrée de la table [tbl], la lecture côté Sail (un entier tiré de l'état
    [st]) égale la lecture côté spécification (un champ de [cs : PrivRegs]).  La table [csr_tbl] ne contient
    encore que [mscratch] ; un CSR de plus est une entrée de plus et un cas de plus dans les lemmes de
    conservation.  [rel] (registres et pc) reste la relation des instructions sans CSR : les théorèmes de CSR
    supposent [rel] et [csr_rel].

    [equiv_CSRRW_340] : Sail ([run] de [execute_CSRReg 0x340 … CSRRW]) et la spécification ([exec_free] de
    [Csrrw rd rs1 832]) réussissent, les états finaux sont en relation ([rel] et [csr_rel]).

    Restrictions : privilège Machine des deux côtés ; seul [mscratch] ; [CSRRW] seul ; [csr_rel] est une
    hypothèse (aucune preuve qu'un état réel la satisfait).

    Axiomes : [functional_extensionality_dep] et la fonction du modèle [rv32d.get_16_random_bits] que le calcul
    de [SailCsr] traverse. *)

Set Default Timeout 600.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec.
Import Defs.
Local Open Scope Z_scope.

Definition csr_entry : Type := ((sstate -> Z) * (PrivRegs -> Z))%type.

Definition csr_rel (tbl: list csr_entry) (st: sstate) (cs: PrivRegs) : Prop :=
  forall e, In e tbl -> fst e st = snd e cs.

Definition e_mscratch : csr_entry := (fun st : sstate => uint (st mscratch), r_mscratch).

Definition csr_tbl : list csr_entry := e_mscratch :: nil.

Lemma csr_rel_mscratch tbl (st: sstate) cs : csr_rel tbl st cs -> In e_mscratch tbl -> uint (st mscratch) = r_mscratch cs.
Proof. intros H Hi. exact (H _ Hi). Qed.

Lemma xreg_ne_mscratch i : 1 <= i < 32 -> R_bitvector_32 (xreg i) <> R_bitvector_32 mscratch.
Proof.
  intros H E. injection E as E. apply (f_equal regnum) in E. rewrite regnum_xreg in E by lia. cbn in E. lia.
Qed.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  (** L'écriture de [mscratch] côté Sail conserve [rel] : elle ne touche ni les registres entiers ni le pc. *)
  Lemma rel_supd_mscratch st s v s' : rel st s -> sregs s' = sregs s -> spc s' = spc s ->
    rel (supd st mscratch v) s'.
  Proof.
    intros [Hr Hp] E1 E2. unfold rel. unfold sgetr in *. rewrite E1, E2. split.
    - intros i Hi. rewrite supd_other; [apply Hr; exact Hi | apply not_eq_sym, xreg_ne_mscratch; exact Hi].
    - rewrite supd_other; [exact Hp | discriminate].
  Qed.

  Theorem equiv_CSRRW_340 st s rs1 rd : rel st s -> csr_rel csr_tbl st s.(mpcsrs) ->
    st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"340") rs1 rd CSRRW) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (Csrrw (ridx rd) (ridx rs1) 832))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tbl st' s'.(mpcsrs).
  Proof.
    intros Hrel Hcsr Hpriv Hmode.
    rewrite (run_CSRRW_340 rs1 rd st Hpriv), (exec_Csrrw_340 (ridx rd) (ridx rs1) s Hmode).
    pose proof (sget_rel st s Hrel _ (ridx_range rs1)) as G1.
    pose proof (csr_rel_mscratch _ _ _ Hcsr (or_introl eq_refl)) as Hm.
    set (x := MinimalMMIO.getReg (sregs s) (ridx rs1)).
    set (s1 := mkMPrivMachine s.(mpbase) (set_mscratch s.(mpcsrs) (regToZ_unsigned x)) s.(mpmode)).
    assert (Hv : sget st (ridx rs1) = to_mw x) by (rewrite G1; reflexivity).
    assert (Hrel1 : rel (supd st mscratch (sget st (ridx rs1))) s1).
    { exact (rel_supd_mscratch st s _ s1 Hrel eq_refl eq_refl). }
    assert (Hmw : st mscratch = to_mw (ZToReg (r_mscratch s.(mpcsrs)))).
    { apply mw_ext. rewrite uint_to_mw, Hm.
      pose proof (uint_range32 (st mscratch)) as B.
      change (ZToReg (r_mscratch s.(mpcsrs))) with (Zmod.of_Z (2 ^ 32) (r_mscratch s.(mpcsrs))).
      rewrite Zmod.unsigned_of_Z. rewrite Z.mod_small; [reflexivity | lia]. }
    destruct (Z.eqb_spec (ridx rd) 0) as [E0|E0].
    - exists (sset (supd st mscratch (sget st (ridx rs1))) (ridx rd) (st mscratch)), s1.
      rewrite E0. cbn [Z.eqb]. unfold sset at 1. cbn [Z.eqb].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Hrel1|].
      intros e [<-|[]]. cbn. rewrite supd_same. rewrite Hv, uint_to_mw. reflexivity.
    - exists (sset (supd st mscratch (sget st (ridx rs1))) (ridx rd) (st mscratch)),
             (upd_regs s1 (ridx rd) (ZToReg (r_mscratch s.(mpcsrs)))).
      assert (Hne : (ridx rd =? 0) = false) by (apply Z.eqb_neq; exact E0).
      split; [reflexivity|]. split; [reflexivity|]. split.
      + apply rel_upd; [exact Hrel1 | apply ridx_range | exact Hmw].
      + intros e [<-|[]]. cbn. unfold sset. rewrite Hne. rewrite supd_other by (apply xreg_ne_mscratch; pose proof (ridx_range rd); lia).
        rewrite supd_same. rewrite Hv, uint_to_mw. reflexivity.
  Qed.
End T.
