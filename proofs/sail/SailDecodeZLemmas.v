(** * Décodage de riscv-coq : les 29 instructions de calcul (engendré par scripts/sail-gen-decode-z.py)

    Pour chaque instruction, sur tout entier [inst] connu par un masque et une valeur, [decode RV32IM inst] rend
    l'instruction (registres et immédiats lus dans les tranches de [inst]).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia List.
Require Import riscv.Utility.BitSlice riscv.Utility.Utility riscv.Spec.Decode.
Require Import Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailDecodeZ.
Local Open Scope Z_scope.

Lemma rdec_ADD (inst: Z) : knownz inst 0xFE00707F 0x33 -> decode RV32IM inst = IInstruction (Add (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_SUB (inst: Z) : knownz inst 0xFE00707F 0x40000033 -> decode RV32IM inst = IInstruction (Sub (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_SLL (inst: Z) : knownz inst 0xFE00707F 0x1033 -> decode RV32IM inst = IInstruction (Sll (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_SLT (inst: Z) : knownz inst 0xFE00707F 0x2033 -> decode RV32IM inst = IInstruction (Slt (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_SLTU (inst: Z) : knownz inst 0xFE00707F 0x3033 -> decode RV32IM inst = IInstruction (Sltu (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_XOR (inst: Z) : knownz inst 0xFE00707F 0x4033 -> decode RV32IM inst = IInstruction (Xor (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_SRL (inst: Z) : knownz inst 0xFE00707F 0x5033 -> decode RV32IM inst = IInstruction (Srl (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_SRA (inst: Z) : knownz inst 0xFE00707F 0x40005033 -> decode RV32IM inst = IInstruction (Sra (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_OR (inst: Z) : knownz inst 0xFE00707F 0x6033 -> decode RV32IM inst = IInstruction (Or (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_AND (inst: Z) : knownz inst 0xFE00707F 0x7033 -> decode RV32IM inst = IInstruction (And (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_ADDI (inst: Z) : knownz inst 0x707F 0x13 -> decode RV32IM inst = IInstruction (Addi (bitSlice inst 7 12) (bitSlice inst 15 20) (signExtend 12 (bitSlice inst 20 32))).
Proof. rdec. Qed.

Lemma rdec_SLTI (inst: Z) : knownz inst 0x707F 0x2013 -> decode RV32IM inst = IInstruction (Slti (bitSlice inst 7 12) (bitSlice inst 15 20) (signExtend 12 (bitSlice inst 20 32))).
Proof. rdec. Qed.

Lemma rdec_SLTIU (inst: Z) : knownz inst 0x707F 0x3013 -> decode RV32IM inst = IInstruction (Sltiu (bitSlice inst 7 12) (bitSlice inst 15 20) (signExtend 12 (bitSlice inst 20 32))).
Proof. rdec. Qed.

Lemma rdec_XORI (inst: Z) : knownz inst 0x707F 0x4013 -> decode RV32IM inst = IInstruction (Xori (bitSlice inst 7 12) (bitSlice inst 15 20) (signExtend 12 (bitSlice inst 20 32))).
Proof. rdec. Qed.

Lemma rdec_ORI (inst: Z) : knownz inst 0x707F 0x6013 -> decode RV32IM inst = IInstruction (Ori (bitSlice inst 7 12) (bitSlice inst 15 20) (signExtend 12 (bitSlice inst 20 32))).
Proof. rdec. Qed.

Lemma rdec_ANDI (inst: Z) : knownz inst 0x707F 0x7013 -> decode RV32IM inst = IInstruction (Andi (bitSlice inst 7 12) (bitSlice inst 15 20) (signExtend 12 (bitSlice inst 20 32))).
Proof. rdec. Qed.

Lemma rdec_SLLI (inst: Z) : knownz inst 0xFE00707F 0x1013 -> decode RV32IM inst = IInstruction (Slli (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 26)).
Proof. rdec. Qed.

Lemma rdec_SRLI (inst: Z) : knownz inst 0xFE00707F 0x5013 -> decode RV32IM inst = IInstruction (Srli (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 26)).
Proof. rdec. Qed.

Lemma rdec_SRAI (inst: Z) : knownz inst 0xFE00707F 0x40005013 -> decode RV32IM inst = IInstruction (Srai (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 26)).
Proof. rdec. Qed.

Lemma rdec_LUI (inst: Z) : knownz inst 0x7F 0x37 -> decode RV32IM inst = IInstruction (Lui (bitSlice inst 7 12) (signExtend 32 (Z.shiftl (bitSlice inst 12 32) 12))).
Proof. rdec. Qed.

Lemma rdec_AUIPC (inst: Z) : knownz inst 0x7F 0x17 -> decode RV32IM inst = IInstruction (Auipc (bitSlice inst 7 12) (signExtend 32 (Z.shiftl (bitSlice inst 12 32) 12))).
Proof. rdec. Qed.

Lemma rdec_MUL (inst: Z) : knownz inst 0xFE00707F 0x2000033 -> decode RV32IM inst = MInstruction (Mul (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_MULH (inst: Z) : knownz inst 0xFE00707F 0x2001033 -> decode RV32IM inst = MInstruction (Mulh (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_MULHSU (inst: Z) : knownz inst 0xFE00707F 0x2002033 -> decode RV32IM inst = MInstruction (Mulhsu (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_MULHU (inst: Z) : knownz inst 0xFE00707F 0x2003033 -> decode RV32IM inst = MInstruction (Mulhu (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_DIV (inst: Z) : knownz inst 0xFE00707F 0x2004033 -> decode RV32IM inst = MInstruction (Div (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_DIVU (inst: Z) : knownz inst 0xFE00707F 0x2005033 -> decode RV32IM inst = MInstruction (Divu (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_REM (inst: Z) : knownz inst 0xFE00707F 0x2006033 -> decode RV32IM inst = MInstruction (Rem (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

Lemma rdec_REMU (inst: Z) : knownz inst 0xFE00707F 0x2007033 -> decode RV32IM inst = MInstruction (Remu (bitSlice inst 7 12) (bitSlice inst 15 20) (bitSlice inst 20 25)).
Proof. rdec. Qed.

