#!/usr/bin/env python3
"""Engendre proofs/sail/SailFullMem.v (sur stdout) à partir des énoncés des SailEquiv* des accès mémoire."""
import re
import os
d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "proofs", "sail") + "/"
src = {"LW": "SailEquivMem.v", "SW": "SailEquivMem.v", "LB": "SailEquivLoad1.v", "LBU": "SailEquivLoad1.v",
       "LH": "SailEquivLoad2.v", "LHU": "SailEquivLoad2.v", "SB": "SailEquivStore1.v", "SH": "SailEquivStore2.v"}
info = {  # nom: (valeur, nom spec, genre)
    "LB": (0x0003, "Lb"), "LH": (0x1003, "Lh"), "LW": (0x2003, "Lw"), "LBU": (0x4003, "Lbu"), "LHU": (0x5003, "Lhu"),
    "SB": (0x0023, "Sb"), "SH": (0x1023, "Sh"), "SW": (0x2023, "Sw")}
R = "Regidx (subrange_vec_dec w %d %d)"
imm_ld = "subrange_vec_dec w 31 20"
imm_st = "concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7)"
hdr = """(** * Décodage puis exécution des accès mémoire : modèle Sail et spécification (engendré par scripts/sail-gen-full-mem.py)

    Pour chacun des huit accès mémoire de RV32I (LB, LH, LW, LBU, LHU, SB, SH, SW) et tout mot [w] dont les bits fixes
    valent ceux de l'instruction : [encdec_backwards] puis [execute] du modèle Sail (dans [runm]) et [decode RV32IM] puis
    [exec_free] de la spécification réussissent, avec des états finaux en relation ([rel]) et des mémoires en relation
    ([mrel]).  Les hypothèses sont exactement celles des [equiv_*] correspondants (mode M, [MPRV] = 0, seize [pmpcfg] à
    A = OFF, adresse alignée sur la largeur, région PMA lisible ou inscriptible, [htif_tohost_base = None], [pmp_gate]
    accepté, [load_Z] ou [store_bytes] défini côté spécification) ; ni mode U, ni PMP active, ni accès mal aligné.
    [rel] ne relie pas les CSR : la PMP de Sail et [pmp_gate] sont deux hypothèses indépendantes.

    Axiomes : [functional_extensionality_dep] et des fonctions du modèle ([rv32d.*], liste [axiomes-modele.txt]). *)

From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine.
Require Import riscv.Platform.Memory riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailExec Aizelin.Sail.SailArith
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeZLemmas Aizelin.Sail.SailDecodeBridge
  Aizelin.Sail.SailDecodeZMem Aizelin.Sail.SailRegs Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailMemAccess
  Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailMemLoad1 Aizelin.Sail.SailMemLoad2
  Aizelin.Sail.SailEquivMem Aizelin.Sail.SailEquivLoad1 Aizelin.Sail.SailEquivLoad2 Aizelin.Sail.SailEquivStore1 Aizelin.Sail.SailEquivStore2
  Aizelin.Sail.SailDec_LW Aizelin.Sail.SailDec_LB Aizelin.Sail.SailDec_LH Aizelin.Sail.SailDec_LBU Aizelin.Sail.SailDec_LHU
  Aizelin.Sail.SailDec_SW Aizelin.Sail.SailDec_SB Aizelin.Sail.SailDec_SH.
Import Defs.
Local Open Scope Z_scope.

Lemma execute_LOAD_dispatch imm rs1 rd u w : execute (LOAD (imm, rs1, rd, u, w)) = execute_LOAD imm rs1 rd u w.
Proof. reflexivity. Qed.

Lemma execute_STORE_dispatch imm rs2 rs1 w : execute (STORE (imm, rs2, rs1, w)) = execute_STORE imm rs2 rs1 w.
Proof. reflexivity. Qed.

Lemma sint_st12 (w: mword 32) : sint (concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7)) =
  signExtend 12 (Z.lor (Z.shiftl (bitSlice (uint w) 25 32) 5) (bitSlice (uint w) 7 12)).
Proof.
  rewrite (sint_smod (concat_vec (subrange_vec_dec w 31 25) (subrange_vec_dec w 11 7))) by lia.
  rewrite uint_concat by lia. rewrite !uint_slice by lia. unfold signExtend. reflexivity.
Qed.

Section Full.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

"""
out = hdr
for n in ["LB", "LH", "LW", "LBU", "LHU", "SB", "SH", "SW"]:
    v, c = info[n]
    s = open(d + src[n], encoding="utf-8").read()
    a = s.index("  Theorem equiv_%s " % n)
    b = s.index("  Proof.", a)
    t = s[a:b]
    # en-tête : binders
    k = t.index("\n")
    head, body = t[:k], t[k + 1:]
    is_load = n[0] == "L"
    extra = "(z: Z)" if is_load else "(m2: Mem)"
    lets = ("    let imm := %s in\n    let rs1 := %s in\n" % (imm_ld if is_load else imm_st, R % (19, 15)))
    lets += ("    let rd := %s in\n" % (R % (11, 7))) if is_load else ("    let rs2 := %s in\n" % (R % (24, 20)))
    newhead = "  Theorem full_%s (w: mword 32) st mem (s: MPrivMachine) (reg: PMA_Region) %s :" % (n, extra)
    body = body.replace("    rel st s ->", "    known w 0x707F 0x%X -> rel st s ->" % v, 1)
    if is_load:
        body = re.sub(r"runm \(execute_LOAD imm rs1 rd \w+ \d\) \(st, mem\)", "runm (encdec_backwards w >>= fun i => execute i) (st, mem)", body)
    else:
        body = re.sub(r"runm \(execute_STORE imm rs2 rs1 \d\) \(st, mem\)", "runm (encdec_backwards w >>= fun i => execute i) (st, mem)", body)
    body = re.sub(r"exec_free \(Execute\.execute \(IInstruction \(\w+ \(ridx rd\) \(ridx rs1\) \(sint imm\)\)\)\) s", "exec_free (Execute.execute (decode RV32IM (uint w))) s", body)
    body = re.sub(r"exec_free \(Execute\.execute \(IInstruction \(\w+ \(ridx rs1\) \(ridx rs2\) \(sint imm\)\)\)\) s", "exec_free (Execute.execute (decode RV32IM (uint w))) s", body)
    # let off / va / addr restent ; on met imm/rs1/rd/rs2 avant
    nlet = 4 if not is_load else 3
    hyps = 12  # nombre de hypothèses sans Hk (rel .. Hl/Hs) = a recompter
    # noms d'hypothèses : Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl
    names = "Hk Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl"
    call_args = "Hrel Hmr Hc Hmp Hal Hp Hm Hr Hpal Hh Hg Hl"
    if is_load:
        pr = ("    intros imm rs1 rd off va addr %s.\n"
              "    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_%s w st Hk)). cbv iota beta.\n"
              "    rewrite execute_LOAD_dispatch.\n"
              "    destruct (equiv_%s st mem s imm rs1 rd reg z %s) as (st' & s' & R & E & Rel & M).\n"
              "    exists st', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].\n"
              "    rewrite (rdec_%s (uint w) Hk). cbv beta iota delta [imm rs1 rd ridx] in E; rewrite <- sint_slice12; repeat (first [rewrite <- f_rd | rewrite <- f_rs1]); exact E.\n"
              "  Qed.\n\n") % (names, n, n, call_args, n)
    else:
        pr = ("    intros imm rs1 rs2 off va addr %s.\n"
              "    rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_%s w st Hk)). cbv iota beta.\n"
              "    rewrite execute_STORE_dispatch.\n"
              "    destruct (equiv_%s st mem s imm rs2 rs1 reg m2 %s) as (mem' & s' & R & E & Rel & M).\n"
              "    exists mem', s'. split; [exact R|]. split; [|split; [exact Rel|exact M]].\n"
              "    rewrite (rdec_%s (uint w) Hk). cbv beta iota delta [imm rs1 rs2 ridx] in E; rewrite <- sint_st12; repeat (first [rewrite <- f_rs1 | rewrite <- f_rs2]); exact E.\n"
              "  Qed.\n\n") % (names, n, n, call_args, n)
    # insérer les let de champs avant "let off"
    body = body.replace("    let off :=", lets + "    let off :=", 1)
    out += newhead + "\n" + body + "  Proof.\n" + pr
out += "End Full.\n"
print(out, end="")
