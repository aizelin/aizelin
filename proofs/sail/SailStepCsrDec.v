(** * Décodage de riscv-coq : CSRRW

    Pour tout entier [inst] connu par le masque 0x707F et la valeur 0x1073 (SYSTEM, funct3 = 1), [decode RV32IM inst] est [Csrrw] avec les registres et le numéro de CSR lus par [bitSlice].

    Axiomes : aucun. *)

Set Default Timeout 600.
From Stdlib Require Import ZArith Lia List.
Require Import riscv.Utility.BitSlice riscv.Utility.Utility riscv.Spec.Decode.
Require Import Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailDecodeZ.
Local Open Scope Z_scope.

Lemma rdec_CSRRW (inst: Z) : knownz inst 0x707F 0x1073 -> decode RV32IM inst = CSRInstruction (Csrrw (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 32)).
Proof. rdec. Qed.
