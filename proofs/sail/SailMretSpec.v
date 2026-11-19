(** * MRET côté spécification

    [exec_free] de [Mret] (riscv-coq, patché : [patches/riscv-coq/0006]) en mode Machine : les champs [mie], [mpie], [mpp]
    et [mprv] de [PrivRegs] changent, le mode devient celui de [mpp], le pc suivant vaut [mepc]. *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Aizelin.Sail.SailSpec Aizelin.Sail.SailCsrSpec Aizelin.Sail.SailSpecJump.
Local Open Scope Z_scope.

Definition mret_regs (r: PrivRegs) : PrivRegs :=
  let r1 := if Z.eqb (r_mpp r) 3 then r else set_mprv r 0 in
  let r2 := set_mpp r1 0 in
  let r3 := set_mpie r2 1 in
  set_mie r3 (r_mpie r).

Section T.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Registers: map.map Register (bits 32)}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation sregs := (@sregs Mem Registers).
  Local Notation spc := (@spc Mem Registers).
  Local Notation snpc := (@snpc Mem Registers).

  Lemma ef_getCSRField_MPP s : exec_free (getCSRField MPP) s = ONormal (r_mpp (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_getCSRField_MPIE s : exec_free (getCSRField MPIE) s = ONormal (r_mpie (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_getCSRField_MEPC s : exec_free (getCSRField MEPC) s = ONormal (r_mepc (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma ef_setCSRField_MPRV v s : exec_free (setCSRField MPRV v) s = ONormal tt (mkMPrivMachine (mpbase s) (set_mprv (mpcsrs s) v) (mpmode s)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_setCSRField_MPP v s : exec_free (setCSRField MPP v) s = ONormal tt (mkMPrivMachine (mpbase s) (set_mpp (mpcsrs s) v) (mpmode s)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_setCSRField_MPIE v s : exec_free (setCSRField MPIE v) s = ONormal tt (mkMPrivMachine (mpbase s) (set_mpie (mpcsrs s) v) (mpmode s)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_setCSRField_MIE v s : exec_free (setCSRField MIE v) s = ONormal tt (mkMPrivMachine (mpbase s) (set_mie (mpcsrs s) v) (mpmode s)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_setPrivMode m' s : exec_free (setPrivMode m') s = ONormal tt (mkMPrivMachine (mpbase s) (mpcsrs s) m').
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma exec_setpc2 (v: bits 32) (s: MPrivMachine) :
    exists s', exec_free (setPC v) s = ONormal tt s' /\ spc s' = spc s /\ snpc s' = v /\ sregs s' = sregs s
      /\ mpcsrs s' = mpcsrs s /\ mpmode s' = mpmode s.
  Proof.
    eexists. split.
    - cbv -[exec_free exec_aprim exec_priv exec_action]. cbn [exec_free].
      cbv [exec_aprim exec_priv exec_action lift rewrap]. reflexivity.
    - unfold spc, snpc, sregs. destruct s as [[m met] c md]. destruct m. repeat split; reflexivity.
  Qed.

  Ltac sb L := rewrite exec_free_bind, L; cbv iota beta; cbn [mpcsrs mpbase mpmode].
  Ltac ret1 := rewrite exec_free_bind;
    match goal with |- context [exec_free (Monads.Return tt) ?s] =>
      change (exec_free (Monads.Return tt) s) with (ONormal tt s : outcome unit MPrivMachine) end; cbv iota beta.

  Lemma exec_Mret (s: MPrivMachine) : s.(mpmode) = Spec.Machine.Machine ->
    exists s', exec_free (Execute.execute (CSRInstruction Mret)) s = ONormal tt s'
      /\ mpcsrs s' = mret_regs (mpcsrs s) /\ mpmode s' = decodePrivMode (r_mpp (mpcsrs s))
      /\ spc s' = spc s /\ snpc s' = ZToReg (r_mepc (mpcsrs s)) /\ sregs s' = sregs s.
  Proof.
    intros Hm.
    change (Execute.execute (CSRInstruction Mret)) with (ExecuteCSR.execute Mret).
    cbv [ExecuteCSR.execute].
    rewrite exec_free_bind, ef_getPrivMode, Hm. cbv beta iota.
    cbv [Monads.when].
    match goal with |- context [if ?c then raiseException _ _ else _] => assert (E: c = false) by reflexivity; rewrite E end. cbv iota.
    ret1. sb ef_getCSRField_MPP.
    destruct (Z.eqb (r_mpp (mpcsrs s)) 3) eqn:Ep; cbn [negb]; cbv iota.
    - ret1. sb (ef_setCSRField_MPP (encodePrivMode User)). sb ef_setPrivMode. sb ef_getCSRField_MPIE.
      sb (ef_setCSRField_MPIE 1). sb ef_setCSRField_MIE. sb ef_getCSRField_MEPC.
      match goal with |- context [exec_free (setPC ?v) ?t] => destruct (exec_setpc2 v t) as (s1 & E1 & P & N & R & C & Md); rewrite E1 end.
      exists s1. refine (conj eq_refl _). cbn [mpcsrs mpmode mpbase] in C, Md, P, N, R.
      repeat split.
      + rewrite C. cbv [mret_regs]. rewrite Ep. reflexivity.
      + rewrite Md. apply Z.eqb_eq in Ep. rewrite Ep. reflexivity.
      + rewrite P. reflexivity.
      + rewrite N. reflexivity.
      + rewrite R. reflexivity.
    - sb ef_setCSRField_MPRV. sb (ef_setCSRField_MPP (encodePrivMode User)). sb ef_setPrivMode. sb ef_getCSRField_MPIE.
      sb (ef_setCSRField_MPIE 1). sb ef_setCSRField_MIE. sb ef_getCSRField_MEPC.
      match goal with |- context [exec_free (setPC ?v) ?t] => destruct (exec_setpc2 v t) as (s1 & E1 & P & N & R & C & Md); rewrite E1 end.
      exists s1. refine (conj eq_refl _). cbn [mpcsrs mpmode mpbase] in C, Md, P, N, R.
      repeat split.
      + rewrite C. cbv [mret_regs]. rewrite Ep. reflexivity.
      + rewrite Md. reflexivity.
      + rewrite P. reflexivity.
      + rewrite N. reflexivity.
      + rewrite R. reflexivity.
  Qed.
End T.
