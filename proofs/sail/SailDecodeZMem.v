(** * Décodage de riscv-coq : les huit accès mémoire de RV32I (engendré par scripts/sail-gen-decode-mem-z.py)

    Pour chaque instruction (LB, LH, LW, LBU, LHU, SB, SH, SW), sur tout entier [inst] connu par un masque et une valeur,
    [decode RV32IM inst] rend l'instruction (registres et immédiats lus dans les tranches de [inst]).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia List.
Require Import riscv.Utility.BitSlice riscv.Utility.Utility riscv.Spec.Decode.
Require Import Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailDecodeZ.
Local Open Scope Z_scope.

Lemma rdec_LB (inst: Z) : knownz inst 0x707F 0x3 -> decode RV32IM inst = IInstruction (Lb (bitSlice inst 7 12) (bitSlice inst 15 20) (signExtend 12 (bitSlice inst 20 32))).
Proof. rdec. Qed.

Lemma rdec_LH (inst: Z) : knownz inst 0x707F 0x1003 -> decode RV32IM inst = IInstruction (Lh (bitSlice inst 7 12) (bitSlice inst 15 20) (signExtend 12 (bitSlice inst 20 32))).
Proof. rdec. Qed.

Lemma rdec_LW (inst: Z) : knownz inst 0x707F 0x2003 -> decode RV32IM inst = IInstruction (Lw (bitSlice inst 7 12) (bitSlice inst 15 20) (signExtend 12 (bitSlice inst 20 32))).
Proof. rdec. Qed.

Lemma rdec_LBU (inst: Z) : knownz inst 0x707F 0x4003 -> decode RV32IM inst = IInstruction (Lbu (bitSlice inst 7 12) (bitSlice inst 15 20) (signExtend 12 (bitSlice inst 20 32))).
Proof. rdec. Qed.

Lemma rdec_LHU (inst: Z) : knownz inst 0x707F 0x5003 -> decode RV32IM inst = IInstruction (Lhu (bitSlice inst 7 12) (bitSlice inst 15 20) (signExtend 12 (bitSlice inst 20 32))).
Proof. rdec. Qed.

Lemma rdec_SB (inst: Z) : knownz inst 0x707F 0x23 -> decode RV32IM inst = IInstruction (Sb (bitSlice inst 15 20) (bitSlice inst 20 25) (signExtend 12 (Z.lor (Z.shiftl (bitSlice inst 25 32) 5) (bitSlice inst 7 12)))).
Proof. rdec. Qed.

Lemma rdec_SH (inst: Z) : knownz inst 0x707F 0x1023 -> decode RV32IM inst = IInstruction (Sh (bitSlice inst 15 20) (bitSlice inst 20 25) (signExtend 12 (Z.lor (Z.shiftl (bitSlice inst 25 32) 5) (bitSlice inst 7 12)))).
Proof. rdec. Qed.

Lemma rdec_SW (inst: Z) : knownz inst 0x707F 0x2023 -> decode RV32IM inst = IInstruction (Sw (bitSlice inst 15 20) (bitSlice inst 20 25) (signExtend 12 (Z.lor (Z.shiftl (bitSlice inst 25 32) 5) (bitSlice inst 7 12)))).
Proof. rdec. Qed.

