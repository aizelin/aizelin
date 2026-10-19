(** * J4.2 : lemmes de mémoire pour les piles d'écritures et de lectures de 4 octets.

    - [store4_ok] / [store4_spec] : une écriture de 4 octets réussit exactement quand la lecture
      de 4 octets à la même adresse réussit, et le résultat est [unchecked_store_bytes] ;
    - [load4_store4_same] : relire ce qu'on vient d'écrire ;
    - [load4_store4_far] : une écriture n'altère pas une lecture dans une zone éloignée ([far]) ;
    - [isXAddr4_invalidate_far] : l'invalidation d'une zone éloignée garde un mot exécutable. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import coqutil.Map.Properties.
Require Import coqutil.Map.Memory.
Require Import coqutil.Map.OfListWord.
Require Import coqutil.Word.LittleEndianList.
Require Import coqutil.Datatypes.List.
Require Import coqutil.Z.Lia.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
From Stdlib Require Import Zmod Zmod.Bits.
Require Import coqutil.Word.Properties.

Local Open Scope Z_scope.

Section KernelMem.
  Context {width: Z} {BW: Bitwidth width}.
  Context {Hw: width = 32}.
  Local Notation word := (bits width).
  Add Ring __wring: (Zmod.ring_theory (2 ^ width))
      (preprocess [autorewrite with rew_word_morphism],
       morphism (word.ring_morph (width := width)),
       constants [word_cst]).
  Context {mem: map.map word byte} {mem_ok: map.ok mem}.

  (** Deux mots de 4 octets à ces adresses ne se chevauchent pas. *)
  Definition far (a b: word) : Prop :=
    4 <= Zmod.unsigned (Zmod.sub b a) /\ 4 <= Zmod.unsigned (Zmod.sub a b).

  Lemma far_ne a b i j :
    far a b -> (i < 4)%nat -> (j < 4)%nat ->
    Zmod.add b (bits.of_Z width (Z.of_nat i)) <> Zmod.add a (bits.of_Z width (Z.of_nat j)).
  Proof.
    intros [F1 F2] Hi Hj E.
    assert (E1: Zmod.sub b a = Zmod.sub (bits.of_Z width (Z.of_nat j)) (bits.of_Z width (Z.of_nat i))).
    { replace (Zmod.sub b a) with (Zmod.sub (Zmod.add b (bits.of_Z width (Z.of_nat i)))
                                            (Zmod.add a (bits.of_Z width (Z.of_nat i)))) by ring.
      rewrite E. ring. }
    assert (E2: Zmod.sub a b = Zmod.sub (bits.of_Z width (Z.of_nat i)) (bits.of_Z width (Z.of_nat j))).
    { replace (Zmod.sub a b) with (Zmod.sub (Zmod.add a (bits.of_Z width (Z.of_nat j)))
                                            (Zmod.add b (bits.of_Z width (Z.of_nat j)))) by ring.
      rewrite <-E. ring. }
    rewrite E1 in F1. rewrite E2 in F2.
    rewrite Zmod.unsigned_sub, !bits.unsigned_of_Z_small in F1, F2 by (subst; lia).
    subst width.
    destruct (Z_le_gt_dec (Z.of_nat i) (Z.of_nat j)).
    - rewrite Z.mod_small in F1 by lia. lia.
    - rewrite Z.mod_small in F2 by lia. lia.
  Qed.

  Lemma get_unchecked_store (m: mem) a bs k :
    map.get (Map.Memory.unchecked_store_bytes m a bs) k =
    match nth_error bs (Z.to_nat (Zmod.unsigned (Zmod.sub k a))) with
    | Some b => Some b
    | None => map.get m k
    end.
  Proof.
    cbv [Map.Memory.unchecked_store_bytes].
    rewrite map.get_putmany_dec, (map.get_of_list_word_at width_pos).
    destruct nth_error; reflexivity.
  Qed.

  Lemma load_bytes_store_far (m: mem) a b bs :
    length bs = 4%nat -> far a b ->
    Map.Memory.load_bytes (Map.Memory.unchecked_store_bytes m a bs) b 4 = Map.Memory.load_bytes m b 4.
  Proof.
    intros Hl Hf. cbv [Map.Memory.load_bytes].
    f_equal. apply map_ext_in. intros k Hk.
    apply in_map_iff in Hk as [i [<- Hi]]. apply in_seq in Hi.
    rewrite get_unchecked_store.
    destruct nth_error as [x|] eqn:E; [exfalso|reflexivity].
    apply nth_error_Some_bound_index in E. rewrite Hl in E.
    set (u := Z.to_nat (Zmod.unsigned (Zmod.sub (Zmod.add b (bits.of_Z width (Z.of_nat i))) a))) in *.
    refine (far_ne a b i u Hf _ E _).
    - lia.
    - subst u. rewrite Z2Nat.id by apply bits.unsigned_range, width_nonneg.
      rewrite Zmod.of_Z_unsigned. ring.
  Qed.

  Lemma load_bytes_store_same (m: mem) a bs :
    length bs = 4%nat ->
    Map.Memory.load_bytes (Map.Memory.unchecked_store_bytes m a bs) a 4 = Some bs.
  Proof.
    intros Hl. cbv [Map.Memory.unchecked_store_bytes].
    apply (Map.Memory.load_bytes_of_putmany_bytes_at width_pos); [exact Hl|].
    rewrite Hw. cbv. discriminate.
  Qed.

  Lemma store4_spec (m: mem) a (v: bits (8 * Z.of_nat 4)) m' :
    Memory.store_bytes 4 m a v = Some m' ->
    m' = Map.Memory.unchecked_store_bytes m a (le_split 4 (Zmod.unsigned v)) /\
    exists z, Memory.load_Z m a 4 = Some z.
  Proof.
    cbv [Memory.store_bytes Map.Memory.store_Z Map.Memory.store_bytes Memory.load_Z].
    rewrite length_le_split.
    match goal with |- context [Map.Memory.load_bytes m a ?n] => set (xx := Map.Memory.load_bytes m a n) in * end.
    destruct xx eqn:E; [|discriminate].
    intros H. injection H as <-. split; [reflexivity|].
    eexists. cbv [Map.Memory.load_Z]. rewrite E. reflexivity.
  Qed.

  Lemma store4_ok (m: mem) a z (v: bits (8 * Z.of_nat 4)) :
    Memory.load_Z m a 4 = Some z ->
    Memory.store_bytes 4 m a v = Some (Map.Memory.unchecked_store_bytes m a (le_split 4 (Zmod.unsigned v))).
  Proof.
    intros H. cbv [Memory.load_Z Map.Memory.load_Z] in H.
    destruct (Map.Memory.load_bytes m a 4) eqn:E in H; [|discriminate].
    cbv [Memory.store_bytes Map.Memory.store_Z Map.Memory.store_bytes].
    rewrite length_le_split, E. reflexivity.
  Qed.

  Lemma load4_store4_same (m m': mem) a (v: bits (8 * Z.of_nat 4)) :
    Memory.store_bytes 4 m a v = Some m' ->
    Memory.load_Z m' a 4 = Some (Zmod.unsigned v).
  Proof.
    intros H. destruct (store4_spec _ _ _ _ H) as [-> _].
    cbv [Map.Memory.load_Z].
    rewrite load_bytes_store_same by apply length_le_split.
    rewrite le_combine_split, Z.mod_small; [reflexivity|].
    apply bits.unsigned_range, Z.mul_nonneg_nonneg; lia.
  Qed.

  Lemma far_sym a b : far a b -> far b a.
  Proof. intros [H1 H2]. split; assumption. Qed.

  Lemma load_Z_unchecked_far (m: mem) a b bs :
    length bs = 4%nat -> far a b ->
    Memory.load_Z (Map.Memory.unchecked_store_bytes m a bs) b 4 = Memory.load_Z m b 4.
  Proof.
    intros Hl Hf. cbv [Map.Memory.load_Z].
    rewrite load_bytes_store_far by assumption. reflexivity.
  Qed.

  Lemma load4_store4_far (m m': mem) a b (v: bits (8 * Z.of_nat 4)) :
    far a b ->
    Memory.store_bytes 4 m a v = Some m' ->
    Memory.load_Z m' b 4 = Memory.load_Z m b 4.
  Proof.
    intros Hf H. destruct (store4_spec _ _ _ _ H) as [-> _].
    cbv [Map.Memory.load_Z].
    rewrite load_bytes_store_far by (try assumption; apply length_le_split).
    reflexivity.
  Qed.

  Lemma In_invalidate n a xs x :
    List.In x (invalidateWrittenXAddrs n a xs) <->
    List.In x xs /\ forall j, (j < n)%nat -> x <> Zmod.add a (bits.of_Z width (Z.of_nat j)).
  Proof.
    revert a; induction n as [|n IH]; intros a; cbn [invalidateWrittenXAddrs].
    - split; [intros H; split; [exact H|intros; lia]|intros [H _]; exact H].
    - cbv [removeXAddr]. rewrite filter_In, IH. split.
      + intros [[Hx Hj] Hne]. split; [exact Hx|]. intros [|j] Hlt.
        * intros E. subst x.
          replace (Zmod.add a (bits.of_Z width (Z.of_nat 0))) with a in Hne by (cbn; ring).
          rewrite Zmod.eqb_refl in Hne. discriminate.
        * specialize (Hj j ltac:(lia)). intros E. apply Hj.
          rewrite E. rewrite Nat2Z.inj_succ, <-Z.add_1_l. ring.
      + intros [Hx Hj]. split; [split; [exact Hx|]|].
        * intros j Hlt E. refine (Hj (S j) ltac:(lia) _).
          rewrite E. rewrite Nat2Z.inj_succ, <-Z.add_1_l. ring.
        * apply Bool.negb_true_iff. apply Bool.not_true_iff_false. rewrite Zmod.eqb_eq.
          intros E. refine (Hj O ltac:(lia) _). rewrite <-E. ring.
  Qed.

  Lemma isXAddr4_invalidate_far a pc xs :
    far a pc ->
    isXAddr4 pc xs -> isXAddr4 pc (invalidateWrittenXAddrs 4 a xs).
  Proof.
    intros Hf (H0 & H1 & H2 & H3).
    cbv [isXAddr4 isXAddr1]. rewrite !In_invalidate.
    assert (Hk: forall k, (k < 4)%nat -> forall j, (j < 4)%nat ->
              Zmod.add pc (bits.of_Z width (Z.of_nat k)) <> Zmod.add a (bits.of_Z width (Z.of_nat j))).
    { intros k Hk j Hj. exact (far_ne a pc k j Hf Hk Hj). }
    repeat split; try assumption; intros j Hj.
    - specialize (Hk 0%nat ltac:(lia) j Hj). intros E. apply Hk. rewrite <-E. ring.
    - specialize (Hk 1%nat ltac:(lia) j Hj). intros E. apply Hk. rewrite <-E. ring.
    - specialize (Hk 2%nat ltac:(lia) j Hj). intros E. apply Hk. rewrite <-E. ring.
    - specialize (Hk 3%nat ltac:(lia) j Hj). intros E. apply Hk. rewrite <-E. ring.
  Qed.
End KernelMem.