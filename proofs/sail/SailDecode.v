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
Definition misa_coeur : mword 32 := mword_of_int 1074794752.

Lemma ce_M_run (st: sstate) : st misa = misa_coeur -> run (currentlyEnabled Ext_M) st = Some (true, st).
Proof. intros H. unfold misa_coeur in H. cbv. rewrite H. cbv. reflexivity. Qed.

(** Bit 25 du champ de décalage (garde de SLLI/SRLI/SRAI en RV32). *)
Lemma uint_access {a} (x: mword a) : uint (access_vec_dec x 5) = Z.shiftr (uint x) 5 mod 2.
Proof.
  unfold access_vec_dec, access_mword_dec, slice. rewrite uint_bv'.
  unfold MachineWord.MachineWord.slice. rewrite bv_extract_unsigned.
  unfold bv_wrap, bv_modulus, MachineWord.MachineWord.Z_idx.
  rewrite uint_bv'. reflexivity.
Qed.

Lemma access25_zero (w: mword 32) M V (K: mword 1) : known w M V -> Z.testbit M 25 = true -> Z.testbit V 25 = false ->
  uint K = 0 -> eq_vec (access_vec_dec (subrange_vec_dec w 25 20) 5) K = true.
Proof.
  intros Hk HM HV HK. apply eq_vec_true_iff. apply bv_eq. rewrite <- !uint_bv'.
  rewrite (uint_access (subrange_vec_dec w 25 20)). rewrite uint_subrange by lia.
  pose proof (known_bit w M V 25 Hk ltac:(lia) HM) as B. rewrite HV in B.
  rewrite HK.
  assert (T: Z.testbit (Z.shiftr (Z.shiftr (uint w) 20 mod 2 ^ (25 - 20 + 1)) 5) 0 = false).
  { rewrite Z.shiftr_spec by lia. rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftr_spec by lia.
    replace (0 + 5) with 5 by lia. replace (5 + 20) with 25 by lia. rewrite <- B. reflexivity. }
  rewrite Z.bit0_odd in T. rewrite Zmod_odd, T. reflexivity.
Qed.

Lemma run_Ret_t {A} (a: A) st : run (Interface.Ret a) st = Some (a, st). Proof. apply run_ret. Qed.
Lemma run_retm_t {A} (a: A) st : run (returnm a) st = Some (a, st). Proof. apply run_ret. Qed.

Ltac prove_some Hk :=
  repeat rewrite reg_matches; trueeq Hk; simpb2; cbv iota beta; repeat rewrite reg_bw; repeat rewrite bind_retm; cbv iota beta;
  try (killmatch Hk; simpb2); cbv iota beta;
  try (match goal with |- context [eq_vec (access_vec_dec (subrange_vec_dec ?w 25 20) 5) ?K] =>
   match goal with |- context [eq_vec ?X K] => let E := fresh "E" in
     assert (E: eq_vec X K = true) by exact (access25_zero w _ _ K Hk ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity));
     rewrite E; clear E end end);
  try (rewrite ?Bool.orb_true_r; cbv iota beta);
  try (match goal with |- context [encdec_mul_op_backwards ?x] => let r := eval vm_compute in (encdec_mul_op_backwards x) in change (encdec_mul_op_backwards x) with r end);
  repeat (first [rewrite run_ret | rewrite run_Ret_t | rewrite run_retm_t | rewrite ce_M_run by assumption | rewrite run_bind]; cbv iota beta);
  try reflexivity.

Lemma if_skip (c: bool) (B: M (option instruction)) st :
  (c = true -> run B st = Some (None, st)) -> run (if c then B else returnM None) st = Some (None, st).
Proof. intros H. destruct c; [apply H; reflexivity | apply run_ret]. Qed.

Lemma ntl_bw st (m: mword 5) :
  encdec_ntl_backwards_matches m = true -> exists op, run (encdec_ntl_backwards m) st = Some (op, st).
Proof.
  unfold encdec_ntl_backwards_matches, encdec_ntl_backwards. intros H.
  destruct (eq_vec m _); [eexists; apply run_ret|].
  destruct (eq_vec m _); [eexists; apply run_ret|].
  destruct (eq_vec m _); [eexists; apply run_ret|].
  destruct (eq_vec m _); [eexists; apply run_ret|].
  discriminate H.
Qed.

(** Clause qui ne rend [None] que parce qu une extension est absente : le prédicat peut rester indécidé. *)
Ltac skip_ntl :=
  lazymatch goal with |- run _ ?s = _ =>
  cbv zeta; apply if_skip; let Hc := fresh "Hc" in intro Hc;
  match type of Hc with context [encdec_ntl_backwards_matches ?m] =>
    let Hm := fresh "Hm" in
    assert (Hm: encdec_ntl_backwards_matches m = true) by (apply Bool.andb_true_iff in Hc; destruct Hc as [Hm0 _]; exact Hm0);
    let Hop := fresh "Hop" in let op := fresh "op" in
    destruct (ntl_bw s m Hm) as [op Hop];
    rewrite run_bind, Hop; cbv beta; rewrite run_bind, run_ret; cbv iota beta; apply run_ret
  end end.

Lemma cbop_bw st (m: mword 5) :
  encdec_cbop_zicbop_backwards_matches m = true -> exists op, run (encdec_cbop_zicbop_backwards m) st = Some (op, st).
Proof.
  unfold encdec_cbop_zicbop_backwards_matches, encdec_cbop_zicbop_backwards. intros H.
  destruct (eq_vec m _); [eexists; apply run_ret|].
  destruct (eq_vec m _); [eexists; apply run_ret|].
  destruct (eq_vec m _); [eexists; apply run_ret|].
  discriminate H.
Qed.

(** Même chose pour PREFETCH (Zicbop absente). *)
Ltac skip_zicbop :=
  lazymatch goal with |- run _ ?s = _ =>
  cbv zeta; apply if_skip; let Hc := fresh "Hc" in intro Hc;
  match type of Hc with context [encdec_cbop_zicbop_backwards_matches ?m] =>
    let Hm := fresh "Hm" in
    assert (Hm: encdec_cbop_zicbop_backwards_matches m = true) by (rewrite !Bool.andb_true_iff in Hc; tauto);
    let Hop := fresh "Hop" in let op := fresh "op" in
    destruct (cbop_bw s m Hm) as [op Hop];
    rewrite run_bind, Hop; cbv beta; rewrite reg_bw; repeat (rewrite run_bind, run_ret; cbv iota beta); apply run_ret
  end end.

Ltac skip_cl := first [skip_ntl | skip_zicbop].

Ltac dec Hk := pre; repeat (rewrite skip_block; [|first [prove_none Hk | skip_cl]]); erewrite take_block; [|prove_some Hk]; reflexivity.
