#!/usr/bin/env python3
"""Engendre proofs/sail/SailDec_<NOM>.v : pour chacune des 37 instructions de RV32IM (calcul, branchements, sauts), le décodeur
encdec_backwards du modèle Sail rend l'instruction attendue sur tout mot connu par (masque, valeur).
Usage : sail-gen-decode.py          liste des noms
        sail-gen-decode.py NOM      > proofs/sail/SailDec_NOM.v (un fichier par instruction)"""

R = "Regidx (subrange_vec_dec w %d %d)"
rs2, rs1, rd = R % (24, 20), R % (19, 15), R % (11, 7)

# (nom, masque, valeur, instruction Sail, utilise misa)
instrs = []
for n, v in [("ADD", 0x00000033), ("SUB", 0x40000033), ("SLL", 0x00001033), ("SLT", 0x00002033), ("SLTU", 0x00003033),
             ("XOR", 0x00004033), ("SRL", 0x00005033), ("SRA", 0x40005033), ("OR", 0x00006033), ("AND", 0x00007033)]:
    instrs.append((n, 0xFE00707F, v, "RTYPE (%s, %s, %s, %s)" % (rs2, rs1, rd, n), False))
for n, v in [("ADDI", 0x00000013), ("SLTI", 0x00002013), ("SLTIU", 0x00003013), ("XORI", 0x00004013),
             ("ORI", 0x00006013), ("ANDI", 0x00007013)]:
    instrs.append((n, 0x0000707F, v, "ITYPE (subrange_vec_dec w 31 20, %s, %s, %s)" % (rs1, rd, n), False))
for n, v in [("SLLI", 0x00001013), ("SRLI", 0x00005013), ("SRAI", 0x40005013)]:
    instrs.append((n, 0xFE00707F, v, "SHIFTIOP (subrange_vec_dec w 25 20, %s, %s, %s)" % (rs1, rd, n), False))
for n, v in [("LUI", 0x00000037), ("AUIPC", 0x00000017)]:
    instrs.append((n, 0x0000007F, v, "UTYPE (subrange_vec_dec w 31 12, %s, %s)" % (rd, n), False))
mo = {"MUL": "Low Signed Signed", "MULH": "High Signed Signed", "MULHSU": "High Signed Unsigned",
      "MULHU": "High Unsigned Unsigned"}
for i, n in enumerate(["MUL", "MULH", "MULHSU", "MULHU"]):
    instrs.append((n, 0xFE00707F, 0x02000033 | (i << 12),
                   "MUL (%s, %s, %s, Build_mul_op %s)" % (rs2, rs1, rd, mo[n]), True))
for n, v, u in [("DIV", 4, "false"), ("DIVU", 5, "true")]:
    instrs.append((n, 0xFE00707F, 0x02000033 | (v << 12), "DIV (%s, %s, %s, %s)" % (rs2, rs1, rd, u), True))
for n, v, u in [("REM", 6, "false"), ("REMU", 7, "true")]:
    instrs.append((n, 0xFE00707F, 0x02000033 | (v << 12), "REM (%s, %s, %s, %s)" % (rs2, rs1, rd, u), True))

IMM13 = "concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b\"0\" : mword 1)"
IMM21 = "concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 19 12)) (subrange_vec_dec w 20 20)) (subrange_vec_dec w 30 21)) ('b\"0\" : mword 1)"
for n, f3 in [("BEQ", 0), ("BNE", 1), ("BLT", 4), ("BGE", 5), ("BLTU", 6), ("BGEU", 7)]:
    instrs.append((n, 0x0000707F, 0x63 | (f3 << 12), "BTYPE (%s, %s, %s, %s)" % (IMM13, rs2, rs1, n), False))
instrs.append(("JAL", 0x0000007F, 0x6F, "JAL (%s, %s)" % (IMM21, rd), False))
instrs.append(("JALR", 0x0000707F, 0x67, "JALR (subrange_vec_dec w 31 20, %s, %s)" % (rs1, rd), False))

instrs.append(("LW", 0x0000707F, 0x2003, "LOAD (subrange_vec_dec w 31 20, %s, %s, false, 4)" % (rs1, rd), False))
instrs.append(("SW", 0x0000707F, 0x2023, "STORE (concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7), %s, %s, 4)" % (rs2, rs1), False))

for n, v, u, wd in [("LB", 0x0003, "false", 1), ("LH", 0x1003, "false", 2), ("LBU", 0x4003, "true", 1), ("LHU", 0x5003, "true", 2)]:
    instrs.append((n, 0x0000707F, v, "LOAD (subrange_vec_dec w 31 20, %s, %s, %s, %d)" % (rs1, rd, u, wd), False))
for n, v, wd in [("SB", 0x0023, 1), ("SH", 0x1023, 2)]:
    instrs.append((n, 0x0000707F, v, "STORE (concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7), %s, %s, %d)" % (rs2, rs1, wd), False))

import sys

HEADER = """(** * Décodage de Sail : %s (engendré par scripts/sail-gen-decode.py)

    Sur tout mot [w] connu par un masque et une valeur, [encdec_backwards] du modèle Sail rend l'instruction
    (champs de registres et d'immédiat = tranches de [w]), et ne change pas l'état.  Les instructions de M
    supposent que [misa] vaut la valeur du cœur.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailDecode.
Import Defs.
Local Open Scope Z_scope.
"""

MEM = ("LW", "SW", "LB", "LH", "LBU", "LHU", "SB", "SH")   # accès mémoire : décodage seul ici ; leur exécution est dans SailMemAccess*.v
if len(sys.argv) == 1:
    print(" ".join(r[0] for r in instrs if r[0] not in MEM))
    sys.exit(0)
if sys.argv[1] == "--mem":
    print(" ".join(MEM))
    sys.exit(0)
for n, m, v, ast, usem in instrs:
    if n != sys.argv[1]:
        continue
    hyp = "st misa = misa_coeur -> " if usem else ""
    intro = "intros Hk Hm." if usem else "intros Hk."
    print(HEADER % ("l'instruction " + n))
    print("""Lemma dec_%s (w: mword 32) (st: sstate) : known w 0x%X 0x%X -> %srun (encdec_backwards w) st = Some (%s, st).
Proof. %s dec Hk. Qed.
""" % (n, m, v, hyp, ast, intro))
