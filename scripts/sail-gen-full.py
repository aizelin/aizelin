#!/usr/bin/env python3
"""Engendre proofs/sail/SailFull_<NOM>.v : pour chacune des 37 instructions de RV32IM (calcul, branchements, sauts), sur tout mot [w] connu
par (masque, valeur), le décodage et l'exécution du modèle Sail (encdec_backwards puis execute) et le décodage et
l'exécution de la spécification des théorèmes (decode RV32IM puis exec_free) réussissent et laissent des états en
relation.  Usage : sail-gen-full.py            liste des noms
        sail-gen-full.py NOM        > proofs/sail/SailFull_NOM.v (un fichier par instruction)"""

# (nom, masque, valeur, famille, argument de famille, utilise misa)
rows = []
for n, v in [("ADD", 0x00000033), ("SUB", 0x40000033), ("SLL", 0x00001033), ("SLT", 0x00002033), ("SLTU", 0x00003033),
             ("XOR", 0x00004033), ("SRL", 0x00005033), ("SRA", 0x40005033), ("OR", 0x00006033), ("AND", 0x00007033)]:
    rows.append((n, 0xFE00707F, v, "RTYPE", n, False))
for n, v in [("ADDI", 0x00000013), ("SLTI", 0x00002013), ("SLTIU", 0x00003013), ("XORI", 0x00004013),
             ("ORI", 0x00006013), ("ANDI", 0x00007013)]:
    rows.append((n, 0x0000707F, v, "ITYPE", n, False))
for n, v in [("SLLI", 0x00001013), ("SRLI", 0x00005013), ("SRAI", 0x40005013)]:
    rows.append((n, 0xFE00707F, v, "SHIFTIOP", n, False))
for n, v in [("LUI", 0x00000037), ("AUIPC", 0x00000017)]:
    rows.append((n, 0x0000007F, v, "UTYPE", n, False))
for i, (n, k) in enumerate([("MUL", "KMul"), ("MULH", "KMulh"), ("MULHSU", "KMulhsu"), ("MULHU", "KMulhu")]):
    rows.append((n, 0xFE00707F, 0x02000033 | (i << 12), "MUL", k, True))
for n, v, u in [("DIV", 4, "false"), ("DIVU", 5, "true")]:
    rows.append((n, 0xFE00707F, 0x02000033 | (v << 12), "DIV", u, True))
for n, v, u in [("REM", 6, "false"), ("REMU", 7, "true")]:
    rows.append((n, 0xFE00707F, 0x02000033 | (v << 12), "REM", u, True))

for n, f3 in [("BEQ", 0), ("BNE", 1), ("BLT", 4), ("BGE", 5), ("BLTU", 6), ("BGEU", 7)]:
    rows.append((n, 0x0000707F, 0x63 | (f3 << 12), "BTYPE", n, False))
rows.append(("JAL", 0x0000007F, 0x6F, "JAL", "", False))
rows.append(("JALR", 0x0000707F, 0x67, "JALR", "", False))

R = "Regidx (subrange_vec_dec w %d %d)"
rs2, rs1, rd = R % (24, 20), R % (19, 15), R % (11, 7)

import sys
HEADER = """(** * Décodage puis exécution : modèle Sail et spécification (engendré par scripts/sail-gen-full.py)

    Pour chacune des 29 instructions de calcul de RV32IM et tout mot [w] dont les bits fixes valent ceux de
    l'instruction : [encdec_backwards] puis [execute] du modèle Sail, et [decode RV32IM] puis [exec_free] de la
    spécification des théorèmes, réussissent, avec des états finaux en relation ([rel]).  Les instructions de M
    supposent que [misa] vaut la valeur du cœur.

    Axiomes : [functional_extensionality_dep] (celui d'[exec_free]) et les 68 fonctions non interprétées du modèle
    ([rv32d.*], liste exacte dans [proofs/sail/axiomes-modele.txt]) : elles n'entrent dans l'énoncé que par le corps de
    [execute] (ses autres branches) ; la preuve n'en ajoute aucune ([scripts/sail-check-stmt-assump.py] le contrôle). *)

From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Spec.Decode riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailExec
  Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode
  Aizelin.Sail.SailDec_%s Aizelin.Sail.SailDecodeZLemmas Aizelin.Sail.SailDecodeBridge
  Aizelin.Sail.SailJump Aizelin.Sail.SailSpecJump Aizelin.Sail.SailSpecJump2 Aizelin.Sail.SailEquivJump Aizelin.Sail.SailEquivJump2
  Aizelin.Sail.SailJalrBits Aizelin.Sail.SailJumpBridge Aizelin.Sail.SailRegs.
Import Defs.
Local Open Scope Z_scope.

Section Full.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
"""

if len(sys.argv) == 1:
    print(" ".join(r[0] for r in rows))
    sys.exit(0)
for n, m, v, fam, arg, usem in rows:
    if n != sys.argv[1]:
        continue
    print(HEADER % n)
    if fam in ("BTYPE", "JAL", "JALR"):
        IMM13 = "concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b\"0\" : mword 1)"
        IMM21 = "concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 19 12)) (subrange_vec_dec w 20 20)) (subrange_vec_dec w 30 21)) ('b\"0\" : mword 1)"
        FLD = "repeat (first [rewrite <- f_rd | rewrite <- f_rs1 | rewrite <- f_rs2 | rewrite <- f_sh])"
        if fam == "BTYPE":
            hyp = "(sail_bop %s (sget st (ridx (%s))) (sget st (ridx (%s))) = true -> uint (add_vec (st PC) (sign_extend' 32 (%s))) mod 4 = 0) ->" % (n, rs1, rs2, IMM13)
            hyp0 = "rel2 st s ->"
            intro = "intros Hk Hrel Hal."
            eq = "equiv_BTYPE st s (%s) (%s) (%s) %s Hrel Hal" % (IMM13, rs2, rs1, n)
            post = "cbv beta iota delta [spec_btype ridx] in E; rewrite <- sint_imm13; %s; exact E." % FLD
            disp = "BTYPE"
        elif fam == "JAL":
            hyp = "snpc s = Zmod.add (spc s) (ZToReg 4) -> uint (add_vec (st PC) (sign_extend' 32 (%s))) mod 4 = 0 ->" % IMM21
            hyp0 = "rel2 st s ->"
            intro = "intros Hk Hrel Hinv Hal."
            eq = "equiv_JAL st s (%s) (%s) Hrel Hinv Hal" % (IMM21, rd)
            post = "rewrite <- sint_imm21; %s; exact E." % FLD
            disp = "JAL"
        else:
            hyp = "snpc s = Zmod.add (spc s) (ZToReg 4) -> uint (jalr_target (sget st (ridx (%s))) (subrange_vec_dec w 31 20)) mod 4 = 0 ->" % rs1
            hyp0 = "rel2 st s ->"
            intro = "intros Hk Hrel Hinv Hal."
            eq = "equiv_JALR st s (subrange_vec_dec w 31 20) (%s) (%s) Hrel Hinv Hal" % (rs1, rd)
            post = "rewrite <- sint_slice12; %s; exact E." % FLD
            disp = "JALR"
        print("""  Theorem full_%s (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x%X 0x%X -> %s
        %s
        exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
          /\\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s' /\\ rel2 st' s'.
      Proof.
        %s rewrite run_bind, (dec_%s w st Hk). cbv iota beta.
        rewrite execute_%s_dispatch.
        destruct (%s) as (st' & s' & R & E & Rel). exists st', s'. split; [exact R|]. split; [|exact Rel].
        rewrite (rdec_%s (uint w) Hk). %s
      Qed.
    """ % (n, m, v, hyp0, hyp, intro, n, disp, eq, n, post))
        print("End Full.")
        continue
    if True:
        hyp = "st misa = misa_coeur -> " if usem else ""
        intro = "intros Hk Hm Hrel." if usem else "intros Hk Hrel."
        decargs = "Hk Hm" if usem else "Hk"
        if fam == "RTYPE":
            eq = "equiv_RTYPE st s (%s) (%s) (%s) %s Hrel" % (rs2, rs1, rd, arg)
            post = "cbv beta iota delta [spec_rtype ridx] in E; repeat (first [rewrite <- f_rd | rewrite <- f_rs1 | rewrite <- f_rs2 | rewrite <- f_sh]); exact E."
        elif fam == "ITYPE":
            eq = "equiv_ITYPE st s (subrange_vec_dec w 31 20) (%s) (%s) %s Hrel" % (rs1, rd, arg)
            post = "cbv beta iota delta [spec_itype ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1 | rewrite <- f_rs2 | rewrite <- f_sh]); exact E."
        elif fam == "SHIFTIOP":
            eq = "equiv_SHIFTIOP st s (subrange_vec_dec w 25 20) (%s) (%s) %s Hrel (shamt_lt w _ _ Hk ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity))" % (rs1, rd, arg)
            post = "cbv beta iota delta [spec_stype ridx] in E; repeat (first [rewrite <- f_rd | rewrite <- f_rs1 | rewrite <- f_rs2 | rewrite <- f_sh]); exact E."
        elif fam == "UTYPE":
            eq = "equiv_UTYPE st s (subrange_vec_dec w 31 12) (%s) %s Hrel" % (rd, arg)
            post = "cbv beta iota delta [spec_utype ridx] in E; unfold uimm in E; rewrite <- sint_uimm; repeat (first [rewrite <- f_rd | rewrite <- f_rs1 | rewrite <- f_rs2 | rewrite <- f_sh]); exact E."
        elif fam == "MUL":
            eq = "equiv_MUL st s (%s) (%s) (%s) %s Hrel" % (rs2, rs1, rd, arg)
            post = "cbv beta iota delta [spec_mul ridx] in E; repeat (first [rewrite <- f_rd | rewrite <- f_rs1 | rewrite <- f_rs2 | rewrite <- f_sh]); exact E."
        elif fam == "DIV":
            eq = "equiv_DIV st s (%s) (%s) (%s) %s Hrel" % (rs2, rs1, rd, arg)
            post = "cbv beta iota delta [spec_div_i ridx] in E; repeat (first [rewrite <- f_rd | rewrite <- f_rs1 | rewrite <- f_rs2 | rewrite <- f_sh]); exact E."
        else:
            eq = "equiv_REM st s (%s) (%s) (%s) %s Hrel" % (rs2, rs1, rd, arg)
            post = "cbv beta iota delta [spec_rem_i ridx] in E; repeat (first [rewrite <- f_rd | rewrite <- f_rs1 | rewrite <- f_rs2 | rewrite <- f_sh]); exact E."
        print("""  Theorem full_%s (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x%X 0x%X -> %srel st s ->
        exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
          /\\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s' /\\ rel st' s'.
      Proof.
        %s rewrite run_bind, (dec_%s w st %s). cbv iota beta.
        first [rewrite execute_%s_dispatch | fail "dispatch"].
        destruct (%s) as (st' & s' & R & E & Rel). exists st', s'. split; [exact R|]. split; [|exact Rel].
        rewrite (rdec_%s (uint w) Hk). %s
      Qed.
    """ % (n, m, v, hyp, intro, n, decargs, fam, eq, n, post))
    print("End Full.")
