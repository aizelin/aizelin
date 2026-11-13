(** * Relation entre la mémoire d'octets de [runm] et la mémoire de la spécification

    [mrel mem m] : tout octet présent dans la mémoire [m] de la spécification (table partielle de [bits 32] vers octet)
    vaut l'octet de même adresse de la fonction [mem] de [runm].  Les adresses absentes de [m] ne sont pas contraintes.
    [le_combine_mem], [load_bytes_mem] : si [load_bytes m a n] rend [bs] (tous les octets présents) et que
    [a + n <= 2^32], alors [le_combine bs] (valeur little-endian lue par la spécification) vaut [memval_nat mem a n]
    (valeur lue par [runm]).  [mrel_store] : si [store_bytes m a (le_split 4 v)] réussit en [m2] et [a + 4 <= 2^32],
    alors [mrel (memwrite mem a 4 v) m2] (l'écriture de [runm] et celle de la spécification restent en relation).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From Stdlib Require Import Zmod Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord coqutil.Map.Memory coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Aizelin.Sail.SailRunMem.
Local Open Scope Z_scope.

Section R.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Mem_ok: map.ok Mem}.

  Definition mrel (mem: pmem) (m: Mem) : Prop :=
    forall a b, 0 <= a < 2 ^ 32 -> map.get m (bits.of_Z 32 a) = Some b -> mem a = byte.unsigned b.

  Lemma le_combine_mem (mem: pmem) (bs: list Init.Byte.byte) : forall a,
    (forall i b, nth_error bs i = Some b -> mem (a + Z.of_nat i) = byte.unsigned b) ->
    le_combine bs = memval_nat mem a (length bs).
  Proof.
    induction bs as [|h t IH]; intros a H; cbn [le_combine length memval_nat]; [reflexivity|].
    assert (H0: mem a = byte.unsigned h) by (specialize (H 0%nat h eq_refl); cbn in H; rewrite Z.add_0_r in H; exact H).
    rewrite H0. rewrite (Z.mod_small (byte.unsigned h)) by (pose proof (byte.unsigned_range h); change (2 ^ 8) with 256 in *; lia).
    change (le_combine (h :: t)) with (Z.lor (byte.unsigned h) (Z.shiftl (le_combine t) 8)). f_equal. f_equal. apply IH. intros i b Hi. specialize (H (S i) b Hi). rewrite Nat2Z.inj_succ in H.
    replace (a + 1 + Z.of_nat i) with (a + Z.succ (Z.of_nat i)) by lia. exact H.
  Qed.

  Lemma add_of_Z_unsigned (a: bits 32) (i: Z) : Zmod.add a (bits.of_Z 32 i) = bits.of_Z 32 (Zmod.unsigned a + i).
  Proof.
    apply Zmod.unsigned_inj. rewrite Zmod.unsigned_add, !Zmod.unsigned_of_Z.
    rewrite Z.add_mod_idemp_r by lia. reflexivity.
  Qed.

  Lemma load_bytes_mem (mem: pmem) (m: Mem) (a: bits 32) (bs: list Init.Byte.byte) (n: nat) :
    mrel mem m -> Zmod.unsigned a + Z.of_nat n <= 2 ^ 32 -> Memory.load_bytes m a n = Some bs ->
    le_combine bs = memval_nat mem (Zmod.unsigned a) n.
  Proof.
    intros Hr Hb Hl. pose proof (length_load_bytes m a n bs Hl) as Hn.
    rewrite <- Hn. apply le_combine_mem. intros i b Hi.
    assert (Hlt: (i < n)%nat) by (rewrite <- Hn; apply nth_error_Some; congruence).
    pose proof (nth_error_load_bytes m a n bs Hl i Hlt) as E. rewrite Hi in E. symmetry in E.
    rewrite add_of_Z_unsigned in E.
    pose proof (Zmod.unsigned_range a) as Ra. assert (Hi2: Z.of_nat i < Z.of_nat n) by lia.
    apply (Hr (Zmod.unsigned a + Z.of_nat i) b); [lia | exact E].
  Qed.

  Lemma mrel_store (mem: pmem) (m m2: Mem) (a: bits 32) (v: Z) :
    mrel mem m -> Zmod.unsigned a + 4 <= 2 ^ 32 ->
    Memory.store_bytes m a (le_split 4 v) = Some m2 ->
    mrel (memwrite mem (Zmod.unsigned a) 4 v) m2.
  Proof.
    intros Hr Hb Hs. unfold Memory.store_bytes in Hs.
    destruct (Memory.load_bytes m a (length (le_split 4 v))) as [l|] eqn:El; [|discriminate Hs].
    injection Hs as Hm2. subst m2. unfold Memory.unchecked_store_bytes.
    intros x b Hx Hg. unfold memwrite.
    rewrite map.get_putmany_dec in Hg.
    rewrite map.get_of_list_word_at in Hg by first [lia | exact Mem_ok].
    pose proof (Zmod.unsigned_range a) as Ra.
    assert (Hsub: Zmod.unsigned (Zmod.sub (Zmod.of_Z (2 ^ 32) x) a) = (x - Zmod.unsigned a) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z. rewrite (Z.mod_small x) by lia. reflexivity. }
    rewrite Hsub in Hg.
    destruct (Z_le_dec (Zmod.unsigned a) x) as [L1|L1]; destruct (Z_lt_dec x (Zmod.unsigned a + 4)) as [L2|L2].
    - rewrite (Z.mod_small (x - Zmod.unsigned a)) in Hg by lia.
      assert (Hn: (Z.to_nat (x - Zmod.unsigned a) < 4)%nat) by lia.
      rewrite (nth_error_le_split _ 4 v Hn) in Hg. injection Hg as <-.
      assert (E1: ((Zmod.unsigned a <=? x) && (x <? Zmod.unsigned a + 4))%bool = true) by (rewrite Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
      rewrite E1. rewrite byte.unsigned_of_Z. rewrite Z2Nat.id by lia. rewrite Z.shiftr_div_pow2 by lia.
      unfold byte.wrap. reflexivity.
    - (* x >= A + 4 *)
      assert (Hd: (x - Zmod.unsigned a) mod 2 ^ 32 = x - Zmod.unsigned a) by (apply Z.mod_small; lia).
      rewrite Hd in Hg.
      assert (Hn: (4 <= Z.to_nat (x - Zmod.unsigned a))%nat) by lia.
      rewrite (proj2 (List.nth_error_None (le_split 4 v) _)) in Hg by (rewrite length_le_split; exact Hn).
      assert (E1: ((Zmod.unsigned a <=? x) && (x <? Zmod.unsigned a + 4))%bool = false) by (apply Bool.andb_false_iff; right; apply Z.ltb_ge; lia).
      rewrite E1. exact (Hr x b Hx Hg).
    - (* x < A *)
      assert (Hd: (x - Zmod.unsigned a) mod 2 ^ 32 = x - Zmod.unsigned a + 2 ^ 32).
      { rewrite <- (Z.mod_add (x - Zmod.unsigned a) 1 (2 ^ 32)) by lia. rewrite Z.mul_1_l. apply Z.mod_small. lia. }
      rewrite Hd in Hg.
      assert (Hn: (4 <= Z.to_nat (x - Zmod.unsigned a + 2 ^ 32))%nat) by lia.
      rewrite (proj2 (List.nth_error_None (le_split 4 v) _)) in Hg by (rewrite length_le_split; exact Hn).
      assert (E1: ((Zmod.unsigned a <=? x) && (x <? Zmod.unsigned a + 4))%bool = false) by (apply Bool.andb_false_iff; left; apply Z.leb_gt; lia).
      rewrite E1. exact (Hr x b Hx Hg).
    - exfalso. lia.
  Qed.
End R.
