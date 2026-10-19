(** * J4.2 : programmes en mémoire.

    [decode_fetched] : si le mot lu à [pc] est l'encodage d'une instruction valide, le décodeur de
    riscv-coq rend cette instruction (c'est ce qu'attendent les lemmes [runs_*]). *)

From Coq Require Import ZArith List.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Utility.Encode.
Require Import riscv.Proofs.DecodeEncode.
Require Import riscv.Proofs.EncodeBound.

Local Open Scope Z_scope.

Section KernelProg.
  Context {width: Z} {BW: Bitwidth width}.
  Context {Hw: width = 32}.

  Lemma decode_fetched (i: Instruction) z :
    verify i RV32IM ->
    z = encode i ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = i.
  Proof.
    intros Hv ->.
    pose proof (encode_range i) as R.
    rewrite Zmod.unsigned_of_Z, Z.mod_small.
    - exact (decode_encode i RV32IM Hv).
    - change (2 ^ (8 * Z.of_nat 4)) with 4294967296. exact R.
  Qed.
End KernelProg.
