(** * T8 (lot b4) : un écriture de 4 octets ne change pas les octets hors de [x, x+4)

    DÉMONTRÉ.  [store_bytes_other] : si [store_bytes 4 m x v = Some m'], tout octet d'adresse [a] différente de [x + i]
    ([i < 4]) est le même dans [m'] et dans [m].  Sert à conserver les octets du code ([CB]) le long d'un segment : les
    écritures de CompCert visent la pile, hors du code. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.Memory coqutil.Map.OfListWord.
Require Import coqutil.Word.LittleEndianList coqutil.Word.Bitwidth coqutil.Byte coqutil.Word.Properties.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Platform.Memory.
Local Open Scope Z_scope.

Section SO.
  Context {Mem: map.map (Zmod (2^32)) byte} {Mem_ok: map.ok Mem}.

  Lemma store_bytes_other (m m' : Mem) (x v a : Zmod (2^32)) :
    riscv.Platform.Memory.store_bytes 4 m x v = Some m' ->
    (forall i, (i < 4)%nat -> a <> Zmod.add x (bits.of_Z 32 (Z.of_nat i))) ->
    map.get m' a = map.get m a.
  Proof.
    intros HS Hn.
    unfold riscv.Platform.Memory.store_bytes, store_Z, coqutil.Map.Memory.store_bytes in HS.
    match type of HS with context [match ?e with Some _ => _ | None => _ end] => destruct e as [bs|] eqn:L end; cbn in HS; [|discriminate HS].
    injection HS as <-.
    cbv [unchecked_store_bytes]. rewrite map.get_putmany_dec.
    match goal with |- (match ?s with Some _ => _ | None => _ end) = _ => destruct s as [y|] eqn:E end; [exfalso|reflexivity].
    rewrite map.get_of_list_word_at in E; [|lia|exact Mem_ok].
    assert (L0 : forall (l : list Init.Byte.byte) n y, nth_error l n = Some y -> (n < length l)%nat) by (intros l n y0 H; apply nth_error_Some; congruence).
    pose proof (L0 _ _ _ E) as Hlt. rewrite length_le_split in Hlt.
    match type of Hlt with (Z.to_nat ?u < _)%nat =>
      pose proof (Zmod.unsigned_range (Zmod.sub a x)) as Hr0;
      assert (Hu : 0 <= u < 4294967296) by (destruct Hr0 as [[R1 R2]|[R|[R1 R2]]]; [exact (conj R1 R2) | exfalso; revert R; vm_compute; discriminate | exfalso; assert (H0: 0 <= 2^32) by (vm_compute; discriminate); lia]);
      apply (Hn (Z.to_nat u)); [lia|];
      rewrite Znat.Z2Nat.id by lia;
      replace (Zmod.of_Z (2^32) u) with (Zmod.sub a x) by (symmetry; apply Zmod.of_Z_unsigned);
      (ring)
    end.
  Qed.
End SO.
Print Assumptions store_bytes_other.