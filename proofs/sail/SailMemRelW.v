(** * Relation mémoire : rangements d'un et deux octets

    [mrel_store1], [mrel_store2] : comme [SailMemRel.mrel_store] pour [le_split 1] et [le_split 2] (si [store_bytes] réussit,
    [memwrite mem a n v] reste en relation avec la mémoire obtenue).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From Stdlib Require Import Zmod Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord coqutil.Map.Memory coqutil.Byte coqutil.Word.LittleEndianList.
Require Import Aizelin.Sail.SailRunMem.
Local Open Scope Z_scope.
Require Import Aizelin.Sail.SailMemRel.
Local Open Scope Z_scope.
Section R.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Mem_ok: map.ok Mem}.

  Lemma mrel_store1 (mem: pmem) (m m2: Mem) (a: bits 32) (v: Z) :
    mrel mem m -> Zmod.unsigned a + 1 <= 2 ^ 32 ->
    Memory.store_bytes m a (le_split 1 v) = Some m2 ->
    mrel (memwrite mem (Zmod.unsigned a) 1 v) m2.
  Proof.
    intros Hr Hb Hs. unfold Memory.store_bytes in Hs.
    destruct (Memory.load_bytes m a (length (le_split 1 v))) as [l|] eqn:El; [|discriminate Hs].
    injection Hs as Hm2. subst m2. unfold Memory.unchecked_store_bytes.
    intros x b Hx Hg. unfold memwrite.
    rewrite map.get_putmany_dec in Hg.
    rewrite map.get_of_list_word_at in Hg by first [lia | exact Mem_ok].
    pose proof (Zmod.unsigned_range a) as Ra.
    assert (Hsub: Zmod.unsigned (Zmod.sub (Zmod.of_Z (2 ^ 32) x) a) = (x - Zmod.unsigned a) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z. rewrite (Z.mod_small x) by lia. reflexivity. }
    rewrite Hsub in Hg.
    destruct (Z_le_dec (Zmod.unsigned a) x) as [L1|L1]; destruct (Z_lt_dec x (Zmod.unsigned a + 1)) as [L2|L2].
    - rewrite (Z.mod_small (x - Zmod.unsigned a)) in Hg by lia.
      assert (Hn: (Z.to_nat (x - Zmod.unsigned a) < 1)%nat) by lia.
      rewrite (nth_error_le_split _ 1 v Hn) in Hg. injection Hg as <-.
      assert (E1: ((Zmod.unsigned a <=? x) && (x <? Zmod.unsigned a + 1))%bool = true) by (rewrite Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
      rewrite E1. rewrite byte.unsigned_of_Z. rewrite Z2Nat.id by lia. rewrite Z.shiftr_div_pow2 by lia.
      unfold byte.wrap. reflexivity.
    - (* x >= A + 1 *)
      assert (Hd: (x - Zmod.unsigned a) mod 2 ^ 32 = x - Zmod.unsigned a) by (apply Z.mod_small; lia).
      rewrite Hd in Hg.
      assert (Hn: (1 <= Z.to_nat (x - Zmod.unsigned a))%nat) by lia.
      rewrite (proj2 (List.nth_error_None (le_split 1 v) _)) in Hg by (rewrite length_le_split; exact Hn).
      assert (E1: ((Zmod.unsigned a <=? x) && (x <? Zmod.unsigned a + 1))%bool = false) by (apply Bool.andb_false_iff; right; apply Z.ltb_ge; lia).
      rewrite E1. exact (Hr x b Hx Hg).
    - (* x < A *)
      assert (Hd: (x - Zmod.unsigned a) mod 2 ^ 32 = x - Zmod.unsigned a + 2 ^ 32).
      { rewrite <- (Z.mod_add (x - Zmod.unsigned a) 1 (2 ^ 32)) by lia. rewrite Z.mul_1_l. apply Z.mod_small. lia. }
      rewrite Hd in Hg.
      assert (Hn: (1 <= Z.to_nat (x - Zmod.unsigned a + 2 ^ 32))%nat) by lia.
      rewrite (proj2 (List.nth_error_None (le_split 1 v) _)) in Hg by (rewrite length_le_split; exact Hn).
      assert (E1: ((Zmod.unsigned a <=? x) && (x <? Zmod.unsigned a + 1))%bool = false) by (apply Bool.andb_false_iff; left; apply Z.leb_gt; lia).
      rewrite E1. exact (Hr x b Hx Hg).
    - exfalso. lia.
  Qed.
  Lemma mrel_store2 (mem: pmem) (m m2: Mem) (a: bits 32) (v: Z) :
    mrel mem m -> Zmod.unsigned a + 2 <= 2 ^ 32 ->
    Memory.store_bytes m a (le_split 2 v) = Some m2 ->
    mrel (memwrite mem (Zmod.unsigned a) 2 v) m2.
  Proof.
    intros Hr Hb Hs. unfold Memory.store_bytes in Hs.
    destruct (Memory.load_bytes m a (length (le_split 2 v))) as [l|] eqn:El; [|discriminate Hs].
    injection Hs as Hm2. subst m2. unfold Memory.unchecked_store_bytes.
    intros x b Hx Hg. unfold memwrite.
    rewrite map.get_putmany_dec in Hg.
    rewrite map.get_of_list_word_at in Hg by first [lia | exact Mem_ok].
    pose proof (Zmod.unsigned_range a) as Ra.
    assert (Hsub: Zmod.unsigned (Zmod.sub (Zmod.of_Z (2 ^ 32) x) a) = (x - Zmod.unsigned a) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z. rewrite (Z.mod_small x) by lia. reflexivity. }
    rewrite Hsub in Hg.
    destruct (Z_le_dec (Zmod.unsigned a) x) as [L1|L1]; destruct (Z_lt_dec x (Zmod.unsigned a + 2)) as [L2|L2].
    - rewrite (Z.mod_small (x - Zmod.unsigned a)) in Hg by lia.
      assert (Hn: (Z.to_nat (x - Zmod.unsigned a) < 2)%nat) by lia.
      rewrite (nth_error_le_split _ 2 v Hn) in Hg. injection Hg as <-.
      assert (E1: ((Zmod.unsigned a <=? x) && (x <? Zmod.unsigned a + 2))%bool = true) by (rewrite Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia).
      rewrite E1. rewrite byte.unsigned_of_Z. rewrite Z2Nat.id by lia. rewrite Z.shiftr_div_pow2 by lia.
      unfold byte.wrap. reflexivity.
    - (* x >= A + 2 *)
      assert (Hd: (x - Zmod.unsigned a) mod 2 ^ 32 = x - Zmod.unsigned a) by (apply Z.mod_small; lia).
      rewrite Hd in Hg.
      assert (Hn: (2 <= Z.to_nat (x - Zmod.unsigned a))%nat) by lia.
      rewrite (proj2 (List.nth_error_None (le_split 2 v) _)) in Hg by (rewrite length_le_split; exact Hn).
      assert (E1: ((Zmod.unsigned a <=? x) && (x <? Zmod.unsigned a + 2))%bool = false) by (apply Bool.andb_false_iff; right; apply Z.ltb_ge; lia).
      rewrite E1. exact (Hr x b Hx Hg).
    - (* x < A *)
      assert (Hd: (x - Zmod.unsigned a) mod 2 ^ 32 = x - Zmod.unsigned a + 2 ^ 32).
      { rewrite <- (Z.mod_add (x - Zmod.unsigned a) 1 (2 ^ 32)) by lia. rewrite Z.mul_1_l. apply Z.mod_small. lia. }
      rewrite Hd in Hg.
      assert (Hn: (2 <= Z.to_nat (x - Zmod.unsigned a + 2 ^ 32))%nat) by lia.
      rewrite (proj2 (List.nth_error_None (le_split 2 v) _)) in Hg by (rewrite length_le_split; exact Hn).
      assert (E1: ((Zmod.unsigned a <=? x) && (x <? Zmod.unsigned a + 2))%bool = false) by (apply Bool.andb_false_iff; left; apply Z.leb_gt; lia).
      rewrite E1. exact (Hr x b Hx Hg).
    - exfalso. lia.
  Qed.
End R.
