(** * Décodage : le décodeur [encdec_backwards] du modèle Sail contre [decode] de riscv-coq

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailBits.
Import Defs.
Local Open Scope Z_scope.

Lemma mw_ext_gen {n} (a b: mword n) : uint a = uint b -> a = b.
Proof. rewrite !uint_bv'. intros H. apply bv_eq. exact H. Qed.

Lemma full5 (x: mword 5) : (autocast (T := mword) (subrange_vec_dec x (regidx_bit_width - 1) 0) : mword 5) = x.
Proof.
  apply mw_ext_gen.
  assert (E: regidx_bit_width - 1 - 0 + 1 = 5) by reflexivity.
  rewrite (autocast_eq _ E). rewrite uint_cast_Z. rewrite uint_subrange; [|lia|unfold regidx_bit_width; lia].
  rewrite Z.shiftr_0_r. rewrite E. apply Z.mod_small. pose proof (uint_range x ltac:(lia)) as R. change (2 ^ 5) with 32 in *. lia.
Qed.

Lemma reg_bw (x: mword 5) : encdec_reg_backwards x = returnM (Regidx x).
Proof.
  unfold encdec_reg_backwards. cbv [base_E_enabled]. cbn [negb orb]. cbv iota.
  rewrite full5. reflexivity.
Qed.

Lemma reg_matches (x: mword 5) : encdec_reg_backwards_matches x = true.
Proof. unfold encdec_reg_backwards_matches. cbv [base_E_enabled]. cbn [negb orb]. reflexivity. Qed.

Lemma bind_ret {A B} (a: A) (f: A -> M B) : returnM a >>= f = f a.
Proof. reflexivity. Qed.

Lemma skip_block (M1: M (option instruction)) (K: M instruction) st :
  run M1 st = Some (None, st) ->
  run (M1 >>= (fun r => match r with Some x => returnM x | None => K end)) st = run K st.
Proof. intros H. rewrite run_bind, H. reflexivity. Qed.

Lemma take_block (M1: M (option instruction)) (K: M instruction) st X :
  run M1 st = Some (Some X, st) ->
  run (M1 >>= (fun r => match r with Some x => returnM x | None => K end)) st = Some (X, st).
Proof. intros H. rewrite run_bind, H. reflexivity. Qed.

(** Extensions absentes de la configuration du cœur : [currentlyEnabled X] vaut [returnM false]. *)
Ltac ce_off1 X := let E := fresh "E" in assert (E: currentlyEnabled X = returnM false) by reflexivity; rewrite E; clear E.
Ltac ce_off := repeat multimatch goal with |- context [currentlyEnabled ?X] => ce_off1 X end.

Ltac killeq Hk :=
  repeat multimatch goal with
  | |- context [eq_vec (subrange_vec_dec ?w ?hi ?lo) ?K] =>
      rewrite (slice_false _ _ _ hi lo K Hk ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity))
  | |- context [eq_vec ?w ?K] =>
      rewrite (word_false w _ _ K Hk ltac:(vm_compute; reflexivity))
  end.

Ltac simpb := repeat rewrite ?Bool.andb_false_r, ?Bool.andb_false_l, ?Bool.orb_false_r, ?Bool.orb_false_l.



Ltac bret :=
  repeat match goal with
  | |- context [returnM ?a >>= ?f] => change (returnM a >>= f) with (f a)
  | |- context [returnm ?a >>= ?f] => change (returnm a >>= f) with (f a)
  end.

Lemma bind_retm {A B} (a: A) (f: A -> M B) : returnm a >>= f = f a.
Proof. reflexivity. Qed.

Ltac pre := unfold encdec_backwards; ce_off; unfold and_boolM, or_boolM; bret; cbv iota beta; repeat rewrite bind_retm; cbv iota beta.

(** Prédicats [..._matches] sur une tranche entièrement connue : on remplace la tranche par sa constante et on
    évalue. *)
Ltac killmatch Hk :=
  repeat multimatch goal with
  | |- context [?f (subrange_vec_dec ?w ?hi ?lo)] =>
      rewrite (slice_const w _ _ hi lo Hk ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity))
  end;
  repeat match goal with
  | |- context [?g (@mword_of_int ?n ?k)] =>
      let r := eval vm_compute in (g (@mword_of_int n k)) in
      lazymatch r with true => change (g (@mword_of_int n k)) with true | false => change (g (@mword_of_int n k)) with false end
  end.

Ltac simpb2 := repeat rewrite ?Bool.andb_false_r, ?Bool.andb_false_l, ?Bool.andb_true_r, ?Bool.andb_true_l, ?Bool.orb_false_r, ?Bool.orb_false_l.

Ltac prove_none Hk := killeq Hk; simpb2; try (killmatch Hk; simpb2); reflexivity.

Ltac trueeq Hk :=
  repeat multimatch goal with
  | |- context [eq_vec (subrange_vec_dec ?w ?hi ?lo) ?K] =>
      rewrite (slice_true w _ _ hi lo K Hk ltac:(lia) ltac:(lia) ltac:(vm_compute; reflexivity))
  end.




(** [misa] du cœur : lecture seule, 0x40101100 (MXL = 1, I, M, U). *)
Definition misa_coeur : mword 32 := mword_of_int 1074008320.

Lemma ce_M_run (st: sstate) : st misa = misa_coeur -> run (currentlyEnabled Ext_M) st = Some (true, st).
Proof. intros H. unfold misa_coeur in H. cbv. rewrite H. cbv. reflexivity. Qed.

Ltac prove_some Hk :=
  repeat rewrite reg_matches; trueeq Hk; simpb2; cbv iota beta; repeat rewrite reg_bw; repeat rewrite bind_retm; cbv iota beta;
  try (killmatch Hk; simpb2);
  repeat rewrite run_bind; try (rewrite ce_M_run by assumption); cbv iota beta; try reflexivity.

Ltac dec Hk := pre; repeat (rewrite skip_block; [|prove_none Hk]); erewrite take_block; [|prove_some Hk]; reflexivity.
