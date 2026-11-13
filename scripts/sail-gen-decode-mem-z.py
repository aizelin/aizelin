#!/usr/bin/env python3
"""Engendre proofs/sail/SailDecodeZMem.v (sur stdout) : décodage de riscv-coq pour les huit accès mémoire."""
LD = "bitSlice inst 7 12) (bitSlice inst 15 20) (signExtend 12 (bitSlice inst 20 32))"
ST = "bitSlice inst 15 20) (bitSlice inst 20 25) (signExtend 12 (Z.lor (Z.shiftl (bitSlice inst 25 32) 5) (bitSlice inst 7 12)))"
rows = [("LB", 0x0003, "Lb", LD), ("LH", 0x1003, "Lh", LD), ("LW", 0x2003, "Lw", LD), ("LBU", 0x4003, "Lbu", LD), ("LHU", 0x5003, "Lhu", LD),
        ("SB", 0x0023, "Sb", ST), ("SH", 0x1023, "Sh", ST), ("SW", 0x2023, "Sw", ST)]
s = """(** * Décodage de riscv-coq : les huit accès mémoire de RV32I (engendré par scripts/sail-gen-decode-mem-z.py)

    Pour chaque instruction (LB, LH, LW, LBU, LHU, SB, SH, SW), sur tout entier [inst] connu par un masque et une valeur,
    [decode RV32IM inst] rend l'instruction (registres et immédiats lus dans les tranches de [inst]).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia List.
Require Import riscv.Utility.BitSlice riscv.Utility.Utility riscv.Spec.Decode.
Require Import Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailDecodeZ.
Local Open Scope Z_scope.

"""
for n, v, c, args in rows:
    s += "Lemma rdec_%s (inst: Z) : knownz inst 0x707F 0x%X -> decode RV32IM inst = IInstruction (%s (%s).\nProof. rdec. Qed.\n\n" % (n, v, c, args)
print(s, end="")
