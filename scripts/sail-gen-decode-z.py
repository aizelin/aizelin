#!/usr/bin/env python3
"""Engendre proofs/sail/SailDecodeZLemmas.v : pour chacune des 37 instructions de RV32IM (calcul, branchements, sauts), le décodeur
[decode RV32IM] de riscv-coq rend l'instruction attendue sur tout mot connu par (masque, valeur).
Usage : sail-gen-decode-z.py > proofs/sail/SailDecodeZLemmas.v"""

RD, RS1, RS2 = "(bitSlice inst 7 12)", "(bitSlice inst 15 20)", "(bitSlice inst 20 25)"
IMM12 = "(signExtend 12 (bitSlice inst 20 32))"
SH6 = "(bitSlice inst 20 26)"
IMM20 = "(signExtend 32 (Z.shiftl (bitSlice inst 12 32) 12))"

instrs = []  # (nom Sail, masque, valeur, texte de l'instruction riscv-coq)
cap = lambda n: n[0] + n[1:].lower()
for n, v in [("ADD", 0x00000033), ("SUB", 0x40000033), ("SLL", 0x00001033), ("SLT", 0x00002033), ("SLTU", 0x00003033),
             ("XOR", 0x00004033), ("SRL", 0x00005033), ("SRA", 0x40005033), ("OR", 0x00006033), ("AND", 0x00007033)]:
    instrs.append((n, 0xFE00707F, v, "IInstruction (%s %s %s %s)" % (cap(n), RD, RS1, RS2)))
for n, v in [("ADDI", 0x00000013), ("SLTI", 0x00002013), ("SLTIU", 0x00003013), ("XORI", 0x00004013),
             ("ORI", 0x00006013), ("ANDI", 0x00007013)]:
    instrs.append((n, 0x0000707F, v, "IInstruction (%s %s %s %s)" % (cap(n), RD, RS1, IMM12)))
for n, v in [("SLLI", 0x00001013), ("SRLI", 0x00005013), ("SRAI", 0x40005013)]:
    instrs.append((n, 0xFE00707F, v, "IInstruction (%s %s %s %s)" % (cap(n), RD, RS1, SH6)))
for n, v in [("LUI", 0x00000037), ("AUIPC", 0x00000017)]:
    instrs.append((n, 0x0000007F, v, "IInstruction (%s %s %s)" % (cap(n), RD, IMM20)))
for i, n in enumerate(["MUL", "MULH", "MULHSU", "MULHU", "DIV", "DIVU", "REM", "REMU"]):
    instrs.append((n, 0xFE00707F, 0x02000033 | (i << 12), "MInstruction (%s %s %s %s)" % (cap(n), RD, RS1, RS2)))

SBIMM = "(signExtend 13 (Z.lor (Z.lor (Z.lor (Z.shiftl (bitSlice inst 31 32) 12) (Z.shiftl (bitSlice inst 25 31) 5)) (Z.shiftl (bitSlice inst 8 12) 1)) (Z.shiftl (bitSlice inst 7 8) 11)))"
JIMM = "(signExtend 21 (Z.lor (Z.lor (Z.lor (Z.shiftl (bitSlice inst 31 32) 20) (Z.shiftl (bitSlice inst 21 31) 1)) (Z.shiftl (bitSlice inst 20 21) 11)) (Z.shiftl (bitSlice inst 12 20) 12)))"
for i, n in enumerate(["BEQ", "BNE", "", "", "BLT", "BGE", "BLTU", "BGEU"]):
    if n:
        instrs.append((n, 0x0000707F, 0x63 | (i << 12), "IInstruction (%s %s %s %s)" % (cap(n), RS1, RS2, SBIMM)))
instrs.append(("JAL", 0x0000007F, 0x6F, "IInstruction (Jal %s %s)" % (RD, JIMM)))
instrs.append(("JALR", 0x0000707F, 0x67, "IInstruction (Jalr %s %s %s)" % (RD, RS1, IMM12)))

print("""(** * Décodage de riscv-coq : les 29 instructions de calcul (engendré par scripts/sail-gen-decode-z.py)

    Pour chaque instruction, sur tout entier [inst] connu par un masque et une valeur, [decode RV32IM inst] rend
    l'instruction (registres et immédiats lus dans les tranches de [inst]).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia List.
Require Import riscv.Utility.BitSlice riscv.Utility.Utility riscv.Spec.Decode.
Require Import Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailDecodeZ.
Local Open Scope Z_scope.
""")
for n, m, v, ins in instrs:
    print("""Lemma rdec_%s (inst: Z) : knownz inst 0x%X 0x%X -> decode RV32IM inst = %s.
Proof. rdec. Qed.
""" % (n, m, v, ins))
