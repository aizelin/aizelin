(** * Décodage de riscv-coq : CSRRW, CSRRS, CSRRC et leurs variantes immédiates

    Pour tout entier [inst] connu par le masque 0x707F et la valeur 0x1073 (SYSTEM, funct3 = 1), [decode RV32IM inst] est [Csrrw] avec les registres et le numéro de CSR lus par [bitSlice].

    Axiomes : aucun. *)

Set Default Timeout 600.
From Stdlib Require Import ZArith Lia List.
Require Import riscv.Utility.BitSlice riscv.Utility.Utility riscv.Spec.Decode.
Require Import Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailDecodeZ.
Local Open Scope Z_scope.

Lemma rdec_CSRRW (inst: Z) : knownz inst 0x707F 0x1073 -> decode RV32IM inst = CSRInstruction (Csrrw (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 32)).
Proof. rdec. Qed.

Lemma rdec_CSRRS (inst: Z) : knownz inst 0x707F 0x2073 -> decode RV32IM inst = CSRInstruction (Csrrs (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 32)).
Proof. rdec. Qed.

Lemma rdec_CSRRC (inst: Z) : knownz inst 0x707F 0x3073 -> decode RV32IM inst = CSRInstruction (Csrrc (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 32)).
Proof. rdec. Qed.

Lemma rdec_CSRRWI (inst: Z) : knownz inst 0x707F 0x5073 -> decode RV32IM inst = CSRInstruction (Csrrwi (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 32)).
Proof. rdec. Qed.

Lemma rdec_CSRRSI (inst: Z) : knownz inst 0x707F 0x6073 -> decode RV32IM inst = CSRInstruction (Csrrsi (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 32)).
Proof. rdec. Qed.

Lemma rdec_CSRRCI (inst: Z) : knownz inst 0x707F 0x7073 -> decode RV32IM inst = CSRInstruction (Csrrci (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 32)).
Proof. rdec. Qed.
