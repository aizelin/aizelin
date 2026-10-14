(** * Zicsr : décodage et matériel Kami.

    J3b/A1.4b.  Deuxième moitié de T-priv : le décodage de riscv-coq pour les instructions CSR,
    puis le lien entre les fonctions Kami [rv32Priv*] (IsaRv32.v, patch kami/0006) et le modèle de
    [CsrSpec.v]. *)

From Coq Require Import ZArith List String.
Require Import coqutil.Z.Lia.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import processor.KamiRiscvStep.

Local Open Scope Z_scope.

Section DecodeCsr.

  Lemma ite_same {A} (b: bool) (x: A) : (if b then x else x) = x.
  Proof. destruct b; reflexivity. Qed.

  (** L'instruction CSR désignée par [funct3] (les champs rd, rs1 ou zimm, csr12 viennent du mot). *)
  Definition mk_csr (f3 rd r1 c12: Z) : InstructionCSR :=
    match f3 with
    | 1 => Csrrw rd r1 c12
    | 2 => Csrrs rd r1 c12
    | 3 => Csrrc rd r1 c12
    | 5 => Csrrwi rd r1 c12
    | 6 => Csrrsi rd r1 c12
    | 7 => Csrrci rd r1 c12
    | _ => InvalidCSR
    end.

  Lemma decode_csr (w f3: Z) :
    bitSlice w 0 7 = 115 -> bitSlice w 12 15 = f3 ->
    (f3 = 1 \/ f3 = 2 \/ f3 = 3 \/ f3 = 5 \/ f3 = 6 \/ f3 = 7) ->
    decode iset w =
    CSRInstruction (mk_csr f3 (bitSlice w 7 12) (bitSlice w 15 20) (bitSlice w 20 32)).
  Proof.
    intros Hop Hf3 Hf.
    destruct Hf as [-> | [-> | [-> | [-> | [-> | ->]]]]];
      cbv beta iota delta [decode iset];
      rewrite ?Hop, ?Hf3;
      cbv -[bitSlice]; repeat rewrite ite_same; reflexivity.
  Qed.

End DecodeCsr.
