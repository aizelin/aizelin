#!/usr/bin/env python3
"""Engendre proofs/sail/SailStepFrameA.v : [nextPC], [minstret_increment] et [minstret] conservés par [encdec_backwards] puis [execute] pour les 29 instructions de calcul.

Même liste d'instructions que scripts/sail-gen-decexec.py A (famille [fam_compute] de SailDecExecA).
Usage : sail-gen-step-frame.py > proofs/sail/SailStepFrameA.v
        sail-gen-step-frame.py --names   (noms des théorèmes, pour sail-proof.sh)
"""
import sys

rows = []
for n, v in [("ADD", 0x00000033), ("SUB", 0x40000033), ("SLL", 0x00001033), ("SLT", 0x00002033), ("SLTU", 0x00003033),
             ("XOR", 0x00004033), ("SRL", 0x00005033), ("SRA", 0x40005033), ("OR", 0x00006033), ("AND", 0x00007033)]:
    rows.append((n, 0xFE00707F, v, "RTYPE", False))
for n, v in [("ADDI", 0x00000013), ("SLTI", 0x00002013), ("SLTIU", 0x00003013), ("XORI", 0x00004013),
             ("ORI", 0x00006013), ("ANDI", 0x00007013)]:
    rows.append((n, 0x0000707F, v, "ITYPE", False))
for n, v in [("SLLI", 0x00001013), ("SRLI", 0x00005013), ("SRAI", 0x40005013)]:
    rows.append((n, 0xFE00707F, v, "SHIFTIOP", False))
for n, v in [("LUI", 0x00000037), ("AUIPC", 0x00000017)]:
    rows.append((n, 0x0000007F, v, "UTYPE", False))
for i, n in enumerate(["MUL", "MULH", "MULHSU", "MULHU"]):
    rows.append((n, 0xFE00707F, 0x02000033 | (i << 12), "MUL", True))
for n, v in [("DIV", 4), ("DIVU", 5)]:
    rows.append((n, 0xFE00707F, 0x02000033 | (v << 12), "DIV", True))
for n, v in [("REM", 6), ("REMU", 7)]:
    rows.append((n, 0xFE00707F, 0x02000033 | (v << 12), "REM", True))

NW = {"RTYPE": "nwn_RTYPE _ _ _ _", "ITYPE": "nwn_ITYPE _ _ _ _", "SHIFTIOP": "nwn_SHIFTIOP _ _ _ _", "UTYPE": "nwn_UTYPE _ _ _",
      "MUL": "nwn_MUL _ _ _ _", "DIV": "nwn_DIV _ _ _ _", "REM": "nwn_REM _ _ _ _"}

if len(sys.argv) > 1 and sys.argv[1] == "--names":
    print(" ".join(["frz_decexec_%s" % r[0] for r in rows] + ["frz_decexec_compute", "dec_compute"]))
    sys.exit(0)

reqs = " ".join("Aizelin.Sail.SailDec_%s" % r[0] for r in rows)
out = ['''(** * [nextPC], [minstret_increment] et [minstret] conservés par le décodage puis l'exécution des 29 instructions de calcul (engendré par scripts/sail-gen-step-frame.py)

    [dec_compute] : pour tout mot de [fam_compute], il existe une instruction [ast], qui n'est pas [LPAD] ([is_lpad_instruction ast = false]), que [encdec_backwards w] rend sans changer l'état, de tout état dont [misa] est celui du cœur.

    [frz_decexec_<I>] : si [run (encdec_backwards w >>= execute) st = Some (RETIRE_SUCCESS, st')] pour un mot [w] de motif [<I>], alors [forall r, frz r -> st' r = st r]
    (les sept classes de calcul n'écrivent que des registres entiers : [SailStepFrame]) ; [frz r] : [r] est [nextPC], [minstret_increment] ou [minstret].  [frz_decexec_compute] : même énoncé pour [fam_compute w].
    Sert à [SailStepA] : le [nextPC] écrit avant [execute] est celui que [tick_pc] lit après.

    Axiomes : ceux des [dec_<I>]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Utility.Utility.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeZLemmas
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvNoncsr Aizelin.Sail.SailStepFrame Aizelin.Sail.SailDecExecA
  %s.
Import Defs.
Local Open Scope Z_scope.
''' % reqs]
for n, m, v, f, usem in rows:
    hm = " -> st misa = misa_coeur" if usem else ""
    deccall = "dec_%s w st %s" % (n, "Hk Hm" if usem else "Hk")
    intro = "intros Hk Hm R." if usem else "intros Hk R."
    out.append('''
Theorem frz_decexec_%(n)s (w: mword 32) (st st': sstate) : known w 0x%(m)X 0x%(v)X%(hm)s ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  %(intro)s
  rewrite run_bind, (%(deccall)s) in R. cbv iota beta in R.
  rewrite execute_%(f)s_dispatch in R. exact (nwn_run _ st st' _ (%(nw)s) R).
Qed.
''' % dict(n=n, m=m, v=v, hm=hm, intro=intro, deccall=deccall, f=f, nw=NW[f]))

k = len(rows)
pat = "Hk"
for _ in range(k - 1):
    pat = "[Hk|" + pat + "]"
out.append('''
Theorem frz_decexec_compute (w: mword 32) (st st': sstate) : fam_compute w -> st misa = misa_coeur ->
  run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st') -> forall r, frz r -> st' r = st r.
Proof.
  intros Hw Hm R. unfold fam_compute in Hw.
  destruct Hw as %s.
''' % pat)
for n, m, v, f, usem in rows:
    out.append("  - exact (frz_decexec_%s w st st' Hk%s R).\n" % (n, " Hm" if usem else ""))
out.append("Qed.\n")
out.append('''
Theorem dec_compute (w: mword 32) : fam_compute w ->
  exists ast, is_lpad_instruction ast = false /\\ forall st: sstate, st misa = misa_coeur -> run (encdec_backwards w) st = Some (ast, st).
Proof.
  intros Hw. unfold fam_compute in Hw.
  destruct Hw as %s.
''' % pat)
for n, m, v, f, usem in rows:
    out.append("  - eexists; split; [ | intros st Hm; exact (dec_%s w st Hk%s)]; reflexivity.\n" % (n, " Hm" if usem else ""))
out.append("Qed.\n")
sys.stdout.write("".join(out))
