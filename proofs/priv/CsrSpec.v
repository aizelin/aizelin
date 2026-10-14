(** * Zicsr sur la plateforme privilégiée : côté spécification.

    J3b/A1.4b (voir docs/j3b-zicsr-traps.md).  Ce fichier ne dépend pas de Kami : il établit, pour
    la plateforme [MPrivMachine], les lemmes de pas des primitives utilisées par les instructions
    CSR, puis l'effet de [run1] sur chaque forme de Zicsr (en mode M, sur les cinq CSR du cœur). *)

From Coq Require Import ZArith List.
Require Import coqutil.Map.Interface.
Require Import coqutil.Z.bitblast.
Require Import coqutil.Z.Lia.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.Monads.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.CSR.
Require Import riscv.Spec.CSRField.
Require Import riscv.Spec.CSRFile.
Require Import riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Platform.MinimalMMIO.
Require Import Priv.PrivPlatform.
Import ListNotations.

Section CsrSpec.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).

  Lemma interp_action_priv_weaken_post a (post1 post2: _ -> _ -> Prop) :
    (forall r s, post1 r s -> post2 r s) ->
    forall s, interp_action_priv a s post1 -> interp_action_priv a s post2.
  Proof.
    intros H s Hi. cbv [interp_action_priv] in *.
    eapply interpret_priv_weaken_post; [| | exact Hi]; cbn; eauto.
  Qed.

  Lemma mcomp_sat_priv_bind {A B} (m: M A) (k: A -> M B) s post :
    mcomp_sat_priv (Bind m k) s post <->
    mcomp_sat_priv m s (fun a s' => mcomp_sat_priv (k a) s' post).
  Proof.
    cbv [mcomp_sat_priv].
    exact (free.interp_bind interp_action_priv interp_action_priv_weaken_post s post m k).
  Qed.

  Lemma mcomp_sat_priv_ret {A} (x: A) s post :
    mcomp_sat_priv (Return x) s post <-> post x s.
  Proof. reflexivity. Qed.

  Lemma priv_getCSRField f (s: MPrivMachine) post :
    mcomp_sat_priv (getCSRField f) s post <->
    match map.get s.(mpcsrs) f with Some v => post v s | None => False end.
  Proof.
    destruct s as [[b mc] cs md]. cbn [mpcsrs].
    cbv [mcomp_sat_priv getCSRField MetricMaterialize free.interp interp_action_priv].
    cbn. destruct (map.get cs f); reflexivity.
  Qed.

  Lemma priv_setCSRField f v (s: MPrivMachine) post :
    mcomp_sat_priv (setCSRField f v) s post <->
    match map.get s.(mpcsrs) f with
    | Some _ => post tt (mkMPrivMachine s.(mpbase) (map.put s.(mpcsrs) f v) s.(mpmode))
    | None => False end.
  Proof.
    destruct s as [[b mc] cs md]. cbn [mpcsrs mpbase mpmode].
    cbv [mcomp_sat_priv setCSRField MetricMaterialize free.interp interp_action_priv].
    cbn. destruct (map.get cs f); reflexivity.
  Qed.

  Lemma priv_getPrivMode (s: MPrivMachine) post :
    mcomp_sat_priv getPrivMode s post <-> post s.(mpmode) s.
  Proof.
    destruct s as [[b mc] cs md]. cbn [mpmode].
    cbv [mcomp_sat_priv getPrivMode MetricMaterialize free.interp interp_action_priv].
    cbn. reflexivity.
  Qed.

  (** ** Modèle des cinq CSR du cœur *)
  Local Open Scope Z_scope.
  Local Notation cMScratch := (riscv.Spec.CSR.MScratch).
  Local Notation cMTVec := (riscv.Spec.CSR.MTVec).
  Local Notation cMEPC := (riscv.Spec.CSR.MEPC).
  Local Notation cMCause := (riscv.Spec.CSR.MCause).
  Local Notation cMTVal := (riscv.Spec.CSR.MTVal).

  Record Csr5 := mkCsr5 { c_mscratch: Z; c_mtvec: Z; c_mepc: Z; c_mcause: Z; c_mtval: Z }.

  Definition u32 (x: Z) : Prop := 0 <= x < 2 ^ 32.
  Definition csr5_ok (st: Csr5) : Prop :=
    u32 st.(c_mscratch) /\ u32 st.(c_mtvec) /\ u32 st.(c_mepc) /\ u32 st.(c_mcause) /\ u32 st.(c_mtval).

  (** Le fichier de CSR de la spécification contient les champs qui représentent ces cinq CSR
      (et [MXL = 1], utilisé par [getXLEN]). *)
  Definition csr_rel (st: Csr5) (cs: CSRFile) : Prop :=
    map.get cs MXL = Some 1 /\
    map.get cs MScratch = Some st.(c_mscratch) /\
    map.get cs MEPC = Some st.(c_mepc) /\
    map.get cs MTVal = Some st.(c_mtval) /\
    map.get cs MTVecBase = Some (Z.shiftl st.(c_mtvec) (-2)) /\
    map.get cs MTVecMode = Some (bitSlice st.(c_mtvec) 0 2) /\
    map.get cs MCauseCode = Some (bitSlice st.(c_mcause) 0 (32 - 1)) /\
    map.get cs MCauseInterrupt = Some (bitSlice st.(c_mcause) (32 - 1) 32).

  Definition five (c: CSR) : Prop :=
    c = cMScratch \/ c = cMTVec \/ c = cMEPC \/ c = cMCause \/ c = cMTVal.

  Definition csr_get (st: Csr5) (c: CSR) : Z :=
    match c with
    | cMScratch => st.(c_mscratch)
    | cMTVec => st.(c_mtvec)
    | cMEPC => st.(c_mepc)
    | cMCause => st.(c_mcause)
    | cMTVal => st.(c_mtval)
    | _ => 0
    end.

  Definition csr_set (st: Csr5) (c: CSR) (v: Z) : Csr5 :=
    match c with
    | cMScratch => mkCsr5 v st.(c_mtvec) st.(c_mepc) st.(c_mcause) st.(c_mtval)
    | cMTVec => mkCsr5 st.(c_mscratch) v st.(c_mepc) st.(c_mcause) st.(c_mtval)
    | cMEPC => mkCsr5 st.(c_mscratch) st.(c_mtvec) v st.(c_mcause) st.(c_mtval)
    | cMCause => mkCsr5 st.(c_mscratch) st.(c_mtvec) st.(c_mepc) v st.(c_mtval)
    | cMTVal => mkCsr5 st.(c_mscratch) st.(c_mtvec) st.(c_mepc) st.(c_mcause) v
    | _ => st
    end.

  (** Le fichier de CSR après [setCSR c v] (suite de [map.put] exactement comme dans
      [CSRGetSet.setCSR]). *)
  Definition csr_put (cs: CSRFile) (c: CSR) (v: Z) : CSRFile :=
    match c with
    | cMScratch => map.put cs MScratch v
    | cMTVec => map.put (map.put cs MTVecMode (bitSlice v 0 2)) MTVecBase (Z.shiftl v (-2))
    | cMEPC => map.put cs MEPC v
    | cMCause => map.put (map.put cs MCauseCode (bitSlice v 0 (32 - 1))) MCauseInterrupt (bitSlice v (32 - 1) 32)
    | cMTVal => map.put cs MTVal v
    | _ => cs
    end.

  Context {Hw: width = 32}.

  Lemma priv_getCSR c st (s: MPrivMachine) post :
    five c -> csr5_ok st -> csr_rel st s.(mpcsrs) ->
    mcomp_sat_priv (CSRSpec.getCSR c) s post <-> post (ZToReg (csr_get st c)) s.
  Proof.
    intros Hc Hok Hrel.
    destruct Hrel as (Hxl & Hsc & Hepc & Htval & Hbase & Hmode & Hcode & Hint).
    cbv [CSRSpec.getCSR].
    rewrite mcomp_sat_priv_bind.
    destruct Hc as [-> | [-> | [-> | [-> | ->]]]]; cbn [CSRGetSet.getCSR csr_get].
    - rewrite priv_getCSRField, Hsc. rewrite mcomp_sat_priv_ret. reflexivity.
    - rewrite mcomp_sat_priv_bind, priv_getCSRField, Hbase.
      rewrite mcomp_sat_priv_bind, priv_getCSRField, Hmode.
      rewrite mcomp_sat_priv_ret.
      replace (Z.lor (Z.shiftl (Z.shiftl st.(c_mtvec) (-2)) 2) (bitSlice st.(c_mtvec) 0 2)) with st.(c_mtvec).
      + reflexivity.
      + unfold bitSlice. Z.bitblast.
    - rewrite priv_getCSRField, Hepc. rewrite mcomp_sat_priv_ret. reflexivity.
    - rewrite mcomp_sat_priv_bind.
      cbv [Spec.Machine.getXLEN].
      rewrite mcomp_sat_priv_bind, priv_getCSRField, Hxl.
      cbn [Z.eqb Pos.eqb].
      rewrite mcomp_sat_priv_ret, mcomp_sat_priv_bind, priv_getCSRField, Hcode.
      rewrite mcomp_sat_priv_bind, priv_getCSRField, Hint.
      rewrite mcomp_sat_priv_ret.
      replace (Z.lor (Z.shiftl (bitSlice st.(c_mcause) (32 - 1) 32) (32 - 1)) (bitSlice st.(c_mcause) 0 (32 - 1)))
        with st.(c_mcause).
      + reflexivity.
      + assert (Hhi: forall l, 32 <= l -> Z.testbit (c_mcause st) l = false).
        { intros l Hl. destruct Hok as (_ & _ & _ & [Hc0 Hc1] & _).
          destruct (Z.eq_dec (c_mcause st) 0) as [E|E]; [rewrite E; apply Z.testbit_0_l|].
          apply Z.bits_above_log2; [exact Hc0|].
          apply Z.log2_lt_pow2; [lia|].
          eapply Z.lt_le_trans; [exact Hc1|].
          apply Z.pow_le_mono_r; lia. }
        change (32 - 1) with 31. unfold bitSlice. Z.bitblast.
        rewrite Hhi by lia. reflexivity.
    - rewrite priv_getCSRField, Htval. rewrite mcomp_sat_priv_ret. reflexivity.
  Qed.

  Lemma csr_rel_put c st v cs :
    five c -> csr_rel st cs -> csr_rel (csr_set st c v) (csr_put cs c v).
  Proof.
    intros Hc (Hxl & Hsc & Hepc & Htval & Hbase & Hmode & Hcode & Hint).
    destruct Hc as [-> | [-> | [-> | [-> | ->]]]]; cbn [csr_set csr_put];
      repeat split; cbn [c_mscratch c_mtvec c_mepc c_mcause c_mtval];
      rewrite ?map.get_put_diff by (intro Hd; discriminate Hd);
      rewrite ?map.get_put_same; try assumption; try reflexivity.
  Qed.

  Lemma priv_setCSR c st w (s: MPrivMachine) post :
    five c -> csr_rel st s.(mpcsrs) ->
    mcomp_sat_priv (CSRSpec.setCSR c w) s post <->
    post tt (mkMPrivMachine s.(mpbase) (csr_put s.(mpcsrs) c (regToZ_unsigned w)) s.(mpmode)).
  Proof.
    intros Hc Hrel.
    destruct Hrel as (Hxl & Hsc & Hepc & Htval & Hbase & Hmode & Hcode & Hint).
    cbv [CSRSpec.setCSR].
    destruct Hc as [-> | [-> | [-> | [-> | ->]]]]; cbn [CSRGetSet.setCSR csr_put].
    - rewrite priv_setCSRField, Hsc. reflexivity.
    - rewrite mcomp_sat_priv_bind, priv_setCSRField, Hmode.
      rewrite priv_setCSRField. cbn [mpcsrs mpbase mpmode].
      rewrite map.get_put_diff by (intro Hd; discriminate Hd). rewrite Hbase. reflexivity.
    - rewrite priv_setCSRField, Hepc. reflexivity.
    - rewrite mcomp_sat_priv_bind.
      cbv [Spec.Machine.getXLEN].
      rewrite mcomp_sat_priv_bind, priv_getCSRField, Hxl.
      cbn [Z.eqb Pos.eqb].
      rewrite mcomp_sat_priv_ret, mcomp_sat_priv_bind, priv_setCSRField, Hcode.
      rewrite priv_setCSRField. cbn [mpcsrs mpbase mpmode].
      rewrite map.get_put_diff by (intro Hd; discriminate Hd). rewrite Hint. reflexivity.
    - rewrite priv_setCSRField, Htval. reflexivity.
  Qed.

End CsrSpec.
