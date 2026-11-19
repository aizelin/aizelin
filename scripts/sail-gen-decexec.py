#!/usr/bin/env python3
"""Engendre proofs/sail/SailDecExec<F>.v : décodage + exécution d'une famille d'instructions, [InvM] conservé.

Pour une famille F, tout mot [w] dont les bits fixes valent ceux d'une instruction de la famille (disjonction [fam_<f> w] de motifs [known w masque valeur]) :
[encdec_backwards] puis [execute] du modèle Sail, et [decode RV32IM] puis [exec_free] de la spécification, réussissent, avec des états finaux en relation et
[InvM] conservé.  Ce n'est pas un pas complet : ni fetch, ni avance du PC, ni retrait (voir docs/sail-theoremes-tete.md).
Usage : sail-gen-decexec.py A > proofs/sail/SailDecExecA.v     (A : les 29 instructions de calcul)
"""
import sys

R = "Regidx (subrange_vec_dec w %d %d)"

# (nom, masque, valeur, famille Sail, instruction de la spécification pour le mot de valeur [valeur], type de l'instruction (I ou M), utilise misa)
rows = []
for n, v in [("ADD", 0x00000033), ("SUB", 0x40000033), ("SLL", 0x00001033), ("SLT", 0x00002033), ("SLTU", 0x00003033),
             ("XOR", 0x00004033), ("SRL", 0x00005033), ("SRA", 0x40005033), ("OR", 0x00006033), ("AND", 0x00007033)]:
    rows.append((n, 0xFE00707F, v, "RTYPE", "%s 0 0 0" % n.capitalize(), "I", False))
for n, v in [("ADDI", 0x00000013), ("SLTI", 0x00002013), ("SLTIU", 0x00003013), ("XORI", 0x00004013),
             ("ORI", 0x00006013), ("ANDI", 0x00007013)]:
    rows.append((n, 0x0000707F, v, "ITYPE", "%s 0 0 0" % n.capitalize(), "I", False))
for n, v in [("SLLI", 0x00001013), ("SRLI", 0x00005013), ("SRAI", 0x40005013)]:
    rows.append((n, 0xFE00707F, v, "SHIFTIOP", "%s 0 0 0" % n.capitalize(), "I", False))
for n, v in [("LUI", 0x00000037), ("AUIPC", 0x00000017)]:
    rows.append((n, 0x0000007F, v, "UTYPE", "%s 0 0" % n.capitalize(), "I", False))
for i, n in enumerate(["MUL", "MULH", "MULHSU", "MULHU"]):
    rows.append((n, 0xFE00707F, 0x02000033 | (i << 12), "MUL", "%s 0 0 0" % n.capitalize(), "M", True))
for n, v in [("DIV", 4), ("DIVU", 5)]:
    rows.append((n, 0xFE00707F, 0x02000033 | (v << 12), "DIV", "%s 0 0 0" % n.capitalize(), "M", True))
for n, v in [("REM", 6), ("REMU", 7)]:
    rows.append((n, 0xFE00707F, 0x02000033 | (v << 12), "REM", "%s 0 0 0" % n.capitalize(), "M", True))

def gen_c():
    hdr = '''(** * Décodage puis exécution de FENCE, FENCE.TSO et FENCE.I : [InvM] conservé (engendré par scripts/sail-gen-decexec.py C)

    [InvM_decexec_FENCE], [InvM_decexec_FENCE_TSO], [InvM_decexec_FENCEI] et [InvM_decexec_fence] pour la disjonction [fam_fence w] : pour tout mot [w] de la famille,
    [encdec_backwards] puis [execute] du modèle Sail, sous [runB] (la barrière est sans effet sur l'état, comme dans la spécification : [SailFence]), et
    [decode RV32IM] puis [exec_free] de la spécification réussissent sans changer l'état, les états finaux sont en relation ([rel]) et [InvM] est conservé.
    Aucune autre hypothèse que [InvM] et [rel].

    Ce n'est pas un pas complet : ni fetch, ni avance du PC et retrait ne sont dans l'énoncé.

    [fam_fence_spec] : tout mot de [fam_fence] est décodé par la spécification en [Fence] ou [Fence_i].  [wit_fence_<I>] : un mot concret de la famille décodé en
    l'instruction attendue.  Réciproque non démontrée : un mot que la spécification décode en [Fence] ou [Fence_i] est dans [fam_fence].

    Axiomes : ceux de [SailFence] (aucun hors [functional_extensionality_dep]). *)

From Stdlib Require Import ZArith List Lia.
From SailStdpp Require Import Base.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv
  Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeZLemmas Aizelin.Sail.SailFence Aizelin.Sail.SailDecFence Aizelin.Sail.SailFullFence
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs.
Import Defs.
Local Open Scope Z_scope.

Definition fam_fence (w: mword 32) : Prop :=
  (known w 0x707F 0xF /\\ eq_vec w (Ox"8330000F" : mword 32) = false) \\/ known w 0xFFFFFFFF 0x8330000F \\/ known w 0x707F 0x100F.

Definition spec_fence_inst (i: Instruction) : Prop :=
  match i with IInstruction (Fence _ _) | IInstruction Fence_i => True | _ => False end.

Lemma known_tso (w: mword 32) : known w 0xFFFFFFFF 0x8330000F -> knownz (uint w) 0x707F 0xF.
Proof.
  intros Hk.
  assert (Hu : uint w = 0x8330000F).
  { pose proof (uint_range32 w) as B. unfold known in Hk. rewrite <- Hk.
    change 0xFFFFFFFF with (Z.ones 32). rewrite Z.land_ones by lia. symmetry. apply Z.mod_small. lia. }
  unfold knownz. rewrite Hu. vm_compute. reflexivity.
Qed.

Section C.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  Theorem InvM_decexec_FENCE (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0xF -> eq_vec w (Ox"8330000F" : mword 32) = false ->
    InvM st (mpcsrs s) -> rel st s ->
    exists st' s', runB (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\\ rel st' s' /\\ InvM st' (mpcsrs s').
  Proof.
    intros Hk Hne HI Hrel. exists st, s. refine (conj _ (conj _ (conj Hrel HI))).
    - rewrite runB_bind, (run_runB _ _ _ (dec_FENCE w st Hk Hne)). cbv iota beta. rewrite execute_FENCE_dispatch. apply runB_execute_FENCE.
    - rewrite (rdec_FENCE (uint w) Hk). reflexivity.
  Qed.

  Theorem InvM_decexec_FENCE_TSO (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFFFFFFFF 0x8330000F ->
    InvM st (mpcsrs s) -> rel st s ->
    exists st' s', runB (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\\ rel st' s' /\\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel. exists st, s. refine (conj _ (conj _ (conj Hrel HI))).
    - rewrite runB_bind, (run_runB _ _ _ (dec_FENCE_TSO w st Hk)). cbv iota beta. rewrite execute_FENCE_TSO_dispatch. apply runB_execute_FENCE_TSO.
    - rewrite (rdec_FENCE (uint w) (known_tso w Hk)). reflexivity.
  Qed.

  Theorem InvM_decexec_FENCEI (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x100F ->
    InvM st (mpcsrs s) -> rel st s ->
    exists st' s', runB (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\\ rel st' s' /\\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel. exists st, s. refine (conj _ (conj _ (conj Hrel HI))).
    - rewrite runB_bind, (run_runB _ _ _ (dec_FENCEI w st Hk)). cbv iota beta. rewrite execute_FENCEI_dispatch. apply runB_execute_FENCEI.
    - rewrite (rdec_FENCEI (uint w) Hk). reflexivity.
  Qed.

  Theorem InvM_decexec_fence (w: mword 32) (st: sstate) (s: MPrivMachine) : fam_fence w -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', runB (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\\ rel st' s' /\\ InvM st' (mpcsrs s').
  Proof.
    intros Hw HI Hrel. destruct Hw as [[Hk Hne]|[Hk|Hk]].
    - exact (InvM_decexec_FENCE w st s Hk Hne HI Hrel).
    - exact (InvM_decexec_FENCE_TSO w st s Hk HI Hrel).
    - exact (InvM_decexec_FENCEI w st s Hk HI Hrel).
  Qed.
End C.

Lemma fam_fence_spec (w: mword 32) : fam_fence w -> spec_fence_inst (decode RV32IM (uint w)).
Proof.
  intros Hw. destruct Hw as [[Hk Hne]|[Hk|Hk]].
  - rewrite (rdec_FENCE (uint w) Hk). exact I.
  - rewrite (rdec_FENCE (uint w) (known_tso w Hk)). exact I.
  - rewrite (rdec_FENCEI (uint w) Hk). exact I.
Qed.

Lemma wit_fence_FENCE : fam_fence (Ox"0000000F" : mword 32) /\\ decode RV32IM (uint (Ox"0000000F" : mword 32)) = IInstruction (Fence 0 0).
Proof.
  split.
  - left. split; vm_compute; reflexivity.
  - vm_compute. reflexivity.
Qed.

Lemma wit_fence_FENCE_TSO : fam_fence (Ox"8330000F" : mword 32) /\\ decode RV32IM (uint (Ox"8330000F" : mword 32)) = IInstruction (Fence 3 3).
Proof.
  split.
  - right; left. vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.

Lemma wit_fence_FENCEI : fam_fence (Ox"0000100F" : mword 32) /\\ decode RV32IM (uint (Ox"0000100F" : mword 32)) = IInstruction Fence_i.
Proof.
  split.
  - right; right. vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
'''
    sys.stdout.write(hdr.replace('\\\\', '\\'))

def gen_b():
    IMM13 = "concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b\"0\" : mword 1)"
    IMM21 = "concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 19 12)) (subrange_vec_dec w 20 20)) (subrange_vec_dec w 30 21)) ('b\"0\" : mword 1)"
    rs2, rs1, rd = R % (24, 20), R % (19, 15), R % (11, 7)
    br = [("BEQ", 0), ("BNE", 1), ("BLT", 4), ("BGE", 5), ("BLTU", 6), ("BGEU", 7)]
    reqs = " ".join("Aizelin.Sail.SailDec_%s Aizelin.Sail.SailFull_%s" % (n, n) for n, _ in br + [("JAL", 0), ("JALR", 0)])
    hdr = '''(** * Décodage puis exécution des branchements conditionnels, de JAL et de JALR : [InvM] conservé (engendré par scripts/sail-gen-decexec.py B)

    [InvM_decexec_<I>] pour BEQ, BNE, BLT, BGE, BLTU, BGEU, JAL et JALR, [InvM_decexec_branch] pour la disjonction [fam_branch w] des six branchements conditionnels :
    pour tout mot [w] de la famille, [encdec_backwards] puis [execute] du modèle Sail et [decode RV32IM] puis [exec_free] de la spécification réussissent, les états
    finaux sont en relation ([rel2] : [rel] et [nextPC] = [snpc]) et [InvM] est conservé.  Hypothèses explicites, celles de [full_<I>] : cible alignée sur 4 quand le saut
    est pris (branchements : [branch_hyp w st], un conjoint par instruction) ; JAL et JALR : [snpc s = spc s + 4] et cible alignée.  Un saut désaligné n'est pas couvert
    (le modèle Sail lève alors une exception d'adresse non alignée).

    Ce n'est pas un pas complet : ni fetch, ni retrait, ni entrée en trap ne sont dans l'énoncé.

    [fam_branch_spec], [fam_jal_spec], [fam_jalr_spec] : tout mot de la famille est décodé par la spécification en une instruction de la classe.  [wit_branch_<I>] : un
    mot concret de la famille décodé en l'instruction attendue.  Réciproque non démontrée : un mot que la spécification décode dans la classe est dans la famille.

    Axiomes : ceux des [full_<I>] et de [SailInvNoncsr]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Spec.Decode riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailExec
  Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeZLemmas
  Aizelin.Sail.SailJump Aizelin.Sail.SailSpecJump Aizelin.Sail.SailSpecJump2 Aizelin.Sail.SailEquivJump Aizelin.Sail.SailEquivJump2
  Aizelin.Sail.SailJalrBits Aizelin.Sail.SailJumpBridge Aizelin.Sail.SailRegs
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvNoncsr
  %s.
Import Defs.
Local Open Scope Z_scope.
''' % reqs
    out = [hdr]
    out.append("Definition fam_branch (w: mword 32) : Prop :=\n  " + " \\/\n  ".join("known w 0x707F 0x%X" % (0x63 | (f3 << 12)) for _, f3 in br) + ".\n")
    out.append("Definition fam_jal (w: mword 32) : Prop := known w 0x7F 0x6F.\nDefinition fam_jalr (w: mword 32) : Prop := known w 0x707F 0x67.\n")
    out.append('''Definition spec_branch_inst (i: Instruction) : Prop :=
  match i with IInstruction (Beq _ _ _) | IInstruction (Bne _ _ _) | IInstruction (Blt _ _ _) | IInstruction (Bge _ _ _) | IInstruction (Bltu _ _ _) | IInstruction (Bgeu _ _ _) => True | _ => False end.
Definition spec_jal_inst (i: Instruction) : Prop := match i with IInstruction (Jal _ _) => True | _ => False end.
Definition spec_jalr_inst (i: Instruction) : Prop := match i with IInstruction (Jalr _ _ _) => True | _ => False end.
''')
    hyps = []
    for n, f3 in br:
        hyps.append("(known w 0x707F 0x%X -> (sail_bop %s (sget st (ridx (%s))) (sget st (ridx (%s))) = true -> uint (add_vec (st PC) (sign_extend' 32 (%s))) mod 4 = 0))"
                    % (0x63 | (f3 << 12), n, rs1, rs2, IMM13))
    out.append("Definition branch_hyp (w: mword 32) (st: sstate) : Prop :=\n  " + " /\\\n  ".join(hyps) + ".\n")
    out.append("Section B.\n  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.\n  Context {Regs_ok: map.ok Registers}.\n  Local Notation rel2 := (@rel2 Mem Registers).\n")
    for n, f3 in br:
        m, v = 0x707F, 0x63 | (f3 << 12)
        hyp = "(sail_bop %s (sget st (ridx (%s))) (sget st (ridx (%s))) = true -> uint (add_vec (st PC) (sign_extend' 32 (%s))) mod 4 = 0)" % (n, rs1, rs2, IMM13)
        out.append('''  Theorem InvM_decexec_%(n)s (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x%(m)X 0x%(v)X -> InvM st (mpcsrs s) -> rel2 st s ->
    %(hyp)s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\\ rel2 st' s' /\\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel Hal.
    destruct (full_%(n)s w st s Hk Hrel Hal) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_%(n)s w st Hk) in R. cbv iota beta in R.
      rewrite execute_BTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_BTYPE _ _ _ _) R). }
    rewrite (rdec_%(n)s (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.
''' % dict(n=n, m=m, v=v, hyp=hyp))
    hj = "snpc s = Zmod.add (spc s) (ZToReg 4) -> uint (add_vec (st PC) (sign_extend' 32 (%s))) mod 4 = 0" % IMM21
    hjr = "snpc s = Zmod.add (spc s) (ZToReg 4) -> uint (jalr_target (sget st (ridx (%s))) (subrange_vec_dec w 31 20)) mod 4 = 0" % rs1
    for n, m, v, hh, disp, nwc in [("JAL", 0x7F, 0x6F, hj, "JAL", "nw_JAL _ _"), ("JALR", 0x707F, 0x67, hjr, "JALR", "nw_JALR _ _ _")]:
        out.append('''  Theorem InvM_decexec_%(n)s (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x%(m)X 0x%(v)X -> InvM st (mpcsrs s) -> rel2 st s ->
    %(hh)s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\\ rel2 st' s' /\\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel Hinv Hal.
    destruct (full_%(n)s w st s Hk Hrel Hinv Hal) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_%(n)s w st Hk) in R. cbv iota beta in R.
      rewrite execute_%(disp)s_dispatch in R. exact (nw_run _ st st' _ (%(nwc)s) R). }
    rewrite (rdec_%(n)s (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.
''' % dict(n=n, m=m, v=v, hh=hh, disp=disp, nwc=nwc))
    out.append('''  Theorem InvM_decexec_branch (w: mword 32) (st: sstate) (s: MPrivMachine) : fam_branch w -> InvM st (mpcsrs s) -> rel2 st s -> branch_hyp w st ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\\ rel2 st' s' /\\ InvM st' (mpcsrs s').
  Proof.
    intros Hw HI Hrel Hh. unfold fam_branch in Hw. unfold branch_hyp in Hh.
    destruct Hh as (H1 & H2 & H3 & H4 & H5 & H6).
''')
    pat = "Hk"
    for _ in range(5):
        pat = "[Hk|" + pat + "]"
    out.append("    destruct Hw as %s.\n" % pat)
    for i, (n, _) in enumerate(br):
        out.append("    - exact (InvM_decexec_%s w st s Hk HI Hrel (H%d Hk)).\n" % (n, i + 1))
    out.append("  Qed.\nEnd B.\n")
    # sens direct : la famille est décodée dans la classe
    out.append("\nLemma fam_branch_spec (w: mword 32) : fam_branch w -> spec_branch_inst (decode RV32IM (uint w)).\nProof.\n  intros Hw. unfold fam_branch in Hw.\n")
    out.append("  destruct Hw as %s.\n" % pat)
    for n, _ in br:
        out.append("  - rewrite (rdec_%s (uint w) Hk). exact I.\n" % n)
    out.append("Qed.\n")
    out.append("Lemma fam_jal_spec (w: mword 32) : fam_jal w -> spec_jal_inst (decode RV32IM (uint w)).\nProof. intros Hk. rewrite (rdec_JAL (uint w) Hk). exact I. Qed.\n")
    out.append("Lemma fam_jalr_spec (w: mword 32) : fam_jalr w -> spec_jalr_inst (decode RV32IM (uint w)).\nProof. intros Hk. rewrite (rdec_JALR (uint w) Hk). exact I. Qed.\n")
    out.append("\n(** Témoins : un mot concret de la famille (champs nuls), décodé par la spécification en l'instruction attendue. *)\n")
    for n, f3 in br:
        v = 0x63 | (f3 << 12)
        out.append('''Lemma wit_branch_%(n)s : fam_branch (Ox"%(v)08X" : mword 32) /\\ decode RV32IM (uint (Ox"%(v)08X" : mword 32)) = IInstruction (%(c)s 0 0 0).
Proof.
  split.
  - unfold fam_branch, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.
''' % dict(n=n, v=v, c=n.capitalize()))
    out.append('''Lemma wit_branch_JAL : fam_jal (Ox"0000006F" : mword 32) /\\ decode RV32IM (uint (Ox"0000006F" : mword 32)) = IInstruction (Jal 0 0).
Proof. split; [unfold fam_jal, known; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Lemma wit_branch_JALR : fam_jalr (Ox"00000067" : mword 32) /\\ decode RV32IM (uint (Ox"00000067" : mword 32)) = IInstruction (Jalr 0 0 0).
Proof. split; [unfold fam_jalr, known; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
''')
    sys.stdout.write("\n".join(out))


def gen_d():
    import os, re
    d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "proofs", "sail") + "/"
    fp = open(d + "SailFullMemP.v", encoding="utf-8").read()
    fu = open(d + "SailFullMemU.v", encoding="utf-8").read()
    MEMN = ["LW", "LB", "LH", "LBU", "LHU", "SW", "SB", "SH"]
    hdr = fp[fp.index("(** * "):fp.index("Section Full.")]
    imports = hdr[hdr.index("From Stdlib Require Import"):]
    old = "Aizelin.Sail.SailEquivMemPn2.\nImport Defs."
    assert old in imports
    imports = imports.replace(old, "Aizelin.Sail.SailEquivMemPn2\n  Aizelin.Sail.SailFullMemP Aizelin.Sail.SailFullMemU Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailInvMem Aizelin.Sail.SailInvMemP Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs.\nImport Defs.")
    imports = imports.rstrip() + "\n"
    doc = '''(** * Décodage puis exécution des huit accès mémoire : [InvM] conservé (engendré par scripts/sail-gen-decexec.py D)

    [InvM_decexec_<I>_M] (mode Machine, PMP quelconque : [pmp_hi_off st] et non plus [pmpCheck]) et [InvM_decexec_<I>_U] (mode User) pour LW, LB, LH, LBU, LHU, SW, SB, SH :
    pour tout mot [w] dont les bits fixes sont ceux de l'instruction, [encdec_backwards] puis [execute] du modèle Sail et [decode RV32IM] puis [exec_free] de la spécification
    réussissent, les états finaux sont en relation, la mémoire de la spécification est celle des théorèmes d'accès ([getMem] pour un chargement, [mrel] pour un rangement)
    et [InvM] est conservé.  Hypothèses explicites, celles de [full_<I>_P] / [full_<I>_U2] à ceci près que [pmpCheck] est remplacé par [pmp_hi_off st] (mode M) et que
    [pmp_csr_rel] est supprimée (mode U : elle vient d'[InvM]) : adresse alignée, [MPRV] = 0, [pmp_gate] côté spécification, région PMA lisible ou inscriptible,
    [is_aligned_paddr], [st htif_tohost_base = None], [mrel], [load_Z] ou [store_bytes], privilège et mode.  Un accès refusé ou non aligné n'est pas couvert.

    Ce n'est pas un pas complet : ni fetch, ni avance du PC et retrait, ni entrée en trap ne sont dans l'énoncé.  Il n'y a pas de théorème de famille : les hypothèses
    dépendent de l'instruction (largeur, lecture ou écriture).

    [fam_mem_spec] : tout mot de [fam_mem] est décodé par la spécification en un accès mémoire.  [wit_mem_<I>] : un mot concret de la famille décodé en l'instruction attendue.
    Réciproque non démontrée.

    Axiomes : ceux de [SailInvMemP], [SailInvMem] et des [full_<I>]. *)

'''
    out = [doc + imports + "\nSection D.\n  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.\n  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.\n"]
    def blocks(src, kind):
        res = {}
        for n in MEMN:
            m = re.search(r"  Theorem full_%s_%s .*?  Qed\." % (n, kind), src, re.S)
            assert m, (n, kind)
            res[n] = m.group(0)
        return res
    for kind, src in (("P", fp), ("U2", fu)):
        for n, t in blocks(src, kind).items():
            store = n.startswith("S")
            t = t.replace("Theorem full_%s_%s " % (n, kind), "Theorem InvM_decexec_%s_%s " % (n, "M" if kind == "P" else "U"), 1)
            if kind == "P":
                t, k1 = re.subn(r"run \(pmpCheck [^\n]*? Machine\) st = Some \(None, st\) ->", "pmp_hi_off st ->", t, count=1)
                assert k1 == 1, (n, kind, "pmpCheck")
            else:
                t, k1 = re.subn(r"    pmp_csr_rel st \(r_pmpcfg0[^\n]*?\) ->\n", "", t, count=1)
                assert k1 == 1, (n, kind, "pmp_csr_rel")
                t = t.replace("Hal Hp Hm", "Hal Hm")
            a = t.index("\n    exists ")
            t = t[:a] + "\n    InvM st (mpcsrs s) ->" + t[a:]
            ins = " /\\ InvM st (mpcsrs s')" if store else " /\\ InvM st' (mpcsrs s')"
            t, k2 = re.subn(r"\.\n  Proof\.", ins + ".\n  Proof.", t, count=1)
            assert k2 == 1
            t, k3 = re.subn(r"(intros [^\n]*?) Hl\.", r"\1 Hl HI.", t, count=1)
            assert k3 == 1, (n, kind, "intros")
            t, k4 = re.subn(r"equiv_%s_%s " % (n, kind), "InvM_%s_%s " % (n, "P2" if kind == "P" else "U2"), t, count=1)
            assert k4 == 1, (n, kind, "equiv")
            t, k5 = re.subn(r" Hl\) as \(([\w']+) & s' & R & E & Rel & M\)", r" Hl HI) as (\1 & s' & R & E & Rel & M & HI')", t, count=1)
            assert k5 == 1, (n, kind, "destruct")
            t, k6 = re.subn(r"split; \[\|split; \[exact Rel\|exact M\]\]\.", "split; [|split; [exact Rel|split; [exact M|exact HI']]].", t, count=1)
            assert k6 == 1, (n, kind, "split")
            out.append(t + "\n")
    out.append("End D.\n")
    out.append('''
Definition fam_mem (w: mword 32) : Prop :=
''' + " \\/\n".join("  known w 0x707F 0x%X" % v for v in [0x2003, 0x0003, 0x1003, 0x4003, 0x5003, 0x2023, 0x0023, 0x1023]) + ".\n")
    out.append('''
Definition spec_mem_inst (i: Instruction) : Prop :=
  match i with IInstruction (Lw _ _ _) | IInstruction (Lb _ _ _) | IInstruction (Lh _ _ _) | IInstruction (Lbu _ _ _) | IInstruction (Lhu _ _ _)
             | IInstruction (Sw _ _ _) | IInstruction (Sb _ _ _) | IInstruction (Sh _ _ _) => True | _ => False end.

Lemma fam_mem_spec (w: mword 32) : fam_mem w -> spec_mem_inst (decode RV32IM (uint w)).
Proof.
  intros Hw. unfold fam_mem in Hw.
''')
    pat = "Hk"
    for _ in range(7):
        pat = "[Hk|" + pat + "]"
    out.append("  destruct Hw as %s.\n" % pat)
    for n in ["LW", "LB", "LH", "LBU", "LHU", "SW", "SB", "SH"]:
        out.append("  - rewrite (rdec_%s (uint w) Hk). exact I.\n" % n)
    out.append("Qed.\n")
    out.append("\n(** Témoins : un mot concret de la famille (champs nuls), décodé par la spécification en l'instruction attendue. *)\n")
    for n, v in [("LW", 0x2003), ("LB", 0x0003), ("LH", 0x1003), ("LBU", 0x4003), ("LHU", 0x5003), ("SW", 0x2023), ("SB", 0x0023), ("SH", 0x1023)]:
        out.append('''Lemma wit_mem_%(n)s : fam_mem (Ox"%(v)08X" : mword 32) /\\ decode RV32IM (uint (Ox"%(v)08X" : mword 32)) = IInstruction (%(c)s 0 0 0).
Proof.
  split.
  - unfold fam_mem, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.
''' % dict(n=n, v=v, c=n.capitalize()))
    sys.stdout.write("\n".join(out))


fam = sys.argv[1] if len(sys.argv) > 1 else ""
if fam == "D":
    gen_d()
    sys.exit(0)
if fam == "B":
    gen_b()
    sys.exit(0)
if fam == "--names":
    ns = ["InvM_decexec_%s" % r[0] for r in rows] + ["InvM_decexec_compute", "fam_compute_spec"] + ["wit_compute_%s" % r[0] for r in rows]
    ns += ["InvM_decexec_FENCE", "InvM_decexec_FENCE_TSO", "InvM_decexec_FENCEI", "InvM_decexec_fence", "fam_fence_spec",
           "wit_fence_FENCE", "wit_fence_FENCE_TSO", "wit_fence_FENCEI"]
    bn = ["BEQ", "BNE", "BLT", "BGE", "BLTU", "BGEU"]
    ns += ["InvM_decexec_%s" % n for n in bn + ["JAL", "JALR"]] + ["InvM_decexec_branch", "fam_branch_spec", "fam_jal_spec", "fam_jalr_spec"]
    ns += ["wit_branch_%s" % n for n in bn + ["JAL", "JALR"]]
    mn = ["LW", "LB", "LH", "LBU", "LHU", "SW", "SB", "SH"]
    ns += ["InvM_decexec_%s_%s" % (n, k) for n in mn for k in ("M", "U")] + ["fam_mem_spec"] + ["wit_mem_%s" % n for n in mn]
    print(" ".join(ns))
    sys.exit(0)
if fam == "C":
    gen_c()
    sys.exit(0)
if fam != "A":
    sys.stderr.write(__doc__)
    sys.exit(2)

names = [r[0] for r in rows]
reqs = " ".join("Aizelin.Sail.SailDec_%s Aizelin.Sail.SailFull_%s" % (n, n) for n in names)

hdr = '''(** * Décodage puis exécution des 29 instructions de calcul : [InvM] conservé (engendré par scripts/sail-gen-decexec.py A)

    [InvM_decexec_<I>] pour chacune des 29 instructions de calcul de RV32IM (RTYPE, ITYPE, SHIFTIOP, UTYPE, MUL, DIV, REM) et [InvM_decexec_compute] pour la
    disjonction [fam_compute w] de leurs motifs : pour tout mot [w] de la famille, [encdec_backwards] puis [execute] du modèle Sail et [decode RV32IM] puis
    [exec_free] de la spécification réussissent, les états finaux sont en relation ([rel]) et [InvM] est conservé.  Aucune autre hypothèse que [InvM] et [rel]
    ([misa] vaut la valeur du cœur : c'est un composant d'[InvM]).

    Ce n'est pas un pas complet : ni fetch (lecture de l'instruction sous la PMP), ni avance du PC et retrait, ni entrée en trap ne sont dans l'énoncé.

    [fam_compute_spec] : tout mot de [fam_compute] est décodé par la spécification en une instruction de calcul.  [wit_compute_<I>] : un mot concret de
    [fam_compute] que la spécification décode en l'instruction attendue (chaque instruction de la liste a un mot dans la famille).  Réciproque non démontrée :
    un mot que la spécification décode en instruction de calcul est dans [fam_compute].

    Axiomes : ceux des [full_<I>] et de [SailInvNoncsr]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Spec.Decode riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailExec
  Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeZLemmas
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvNoncsr
  %s.
Import Defs.
Local Open Scope Z_scope.
''' % reqs

out = [hdr]
out.append("Definition fam_compute (w: mword 32) : Prop :=\n  " + " \\/\n  ".join("known w 0x%X 0x%X" % (m, v) for _, m, v, _, _, _, _ in rows) + ".\n")

out.append('''Definition spec_compute_inst (i: Instruction) : Prop :=
  match i with
  | IInstruction (Add _ _ _) | IInstruction (Sub _ _ _) | IInstruction (Sll _ _ _) | IInstruction (Slt _ _ _) | IInstruction (Sltu _ _ _)
  | IInstruction (Xor _ _ _) | IInstruction (Srl _ _ _) | IInstruction (Sra _ _ _) | IInstruction (Or _ _ _) | IInstruction (And _ _ _)
  | IInstruction (Addi _ _ _) | IInstruction (Slti _ _ _) | IInstruction (Sltiu _ _ _) | IInstruction (Xori _ _ _) | IInstruction (Ori _ _ _) | IInstruction (Andi _ _ _)
  | IInstruction (Slli _ _ _) | IInstruction (Srli _ _ _) | IInstruction (Srai _ _ _) | IInstruction (Lui _ _) | IInstruction (Auipc _ _)
  | MInstruction (Mul _ _ _) | MInstruction (Mulh _ _ _) | MInstruction (Mulhsu _ _ _) | MInstruction (Mulhu _ _ _)
  | MInstruction (Div _ _ _) | MInstruction (Divu _ _ _) | MInstruction (Rem _ _ _) | MInstruction (Remu _ _ _) => True
  | _ => False
  end.
''')

out.append("Lemma InvM_misa (st: sstate) (cs: PrivRegs) : InvM st cs -> st misa = misa_coeur.\nProof. intros ((H1 & H2 & H3 & H4 & H5 & H6) & _ & _). exact H6. Qed.\n")

out.append("Section A.\n  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.\n  Context {Regs_ok: map.ok Registers}.\n  Local Notation rel := (@rel Mem Registers).\n")
for n, m, v, f, wit, ty, usem in rows:
    hm = "st misa = misa_coeur" if usem else ""
    # full_X, dec_X
    fargs = "Hk Hm" if usem else "Hk"
    fullcall = "full_%s w st s %s Hrel" % (n, fargs)
    deccall = "dec_%s w st %s" % (n, fargs)
    nwcall = {"RTYPE": "nw_RTYPE _ _ _ _", "ITYPE": "nw_ITYPE _ _ _ _", "SHIFTIOP": "nw_SHIFTIOP _ _ _ _", "UTYPE": "nw_UTYPE _ _ _",
              "MUL": "nw_MUL _ _ _ _", "DIV": "nw_DIV _ _ _ _", "REM": "nw_REM _ _ _ _"}[f]
    fin = "finish_I" if ty == "I" else "finish_M"
    intro = "intros Hk HI Hrel. pose proof (InvM_misa _ _ HI) as Hm." if usem else "intros Hk HI Hrel."
    out.append('''  Theorem InvM_decexec_%(n)s (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x%(m)X 0x%(v)X -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\\ rel st' s' /\\ InvM st' (mpcsrs s').
  Proof.
    %(intro)s
    destruct (%(fullcall)s) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (%(deccall)s) in R. cbv iota beta in R.
      rewrite execute_%(f)s_dispatch in R. exact (nw_run _ st st' _ (%(nwcall)s) R). }
    rewrite (rdec_%(n)s (uint w) Hk) in E.
    exact (%(fin)s _ st st' s s' Hs HI E).
  Qed.
''' % dict(n=n, m=m, v=v, intro=intro, fullcall=fullcall, deccall=deccall, f=f, nwcall=nwcall, fin=fin))

out.append('''  Theorem InvM_decexec_compute (w: mword 32) (st: sstate) (s: MPrivMachine) : fam_compute w -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\\ rel st' s' /\\ InvM st' (mpcsrs s').
  Proof.
    intros Hw HI Hrel. unfold fam_compute in Hw.
''')
# destruction de la disjonction droite-imbriquée
k = len(rows)
pat = "[" + "|[".join("Hk" for _ in range(k - 1)) + "|Hk" + "]" * (k - 1) + "]"
# Hw : A1 \/ (A2 \/ ... \/ Ak) : motif [Hk|[Hk|...[Hk|Hk]]]
pat = "Hk"
for _ in range(k - 1):
    pat = "[Hk|" + pat + "]"
out.append("    destruct Hw as %s.\n" % pat)
for n, *_ in rows:
    out.append("    - exact (InvM_decexec_%s w st s Hk HI Hrel).\n" % n)
out.append("  Qed.\nEnd A.\n")

out.append('''
Lemma fam_compute_spec (w: mword 32) : fam_compute w -> spec_compute_inst (decode RV32IM (uint w)).
Proof.
  intros Hw. unfold fam_compute in Hw.
''')
out.append("  destruct Hw as %s.\n" % pat)
for n, *_ in rows:
    out.append("  - rewrite (rdec_%s (uint w) Hk). exact I.\n" % n)
out.append("Qed.\n")

out.append("\n(** Témoins : un mot concret de la famille, décodé par la spécification en l'instruction attendue. *)\n")
for n, m, v, f, wit, ty, usem in rows:
    ctor = ("IInstruction (%s)" if ty == "I" else "MInstruction (%s)") % wit
    out.append('''Lemma wit_compute_%(n)s : fam_compute (Ox"%(v)08X" : mword 32) /\\ decode RV32IM (uint (Ox"%(v)08X" : mword 32)) = %(c)s.
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.
''' % dict(n=n, v=v, c=ctor))
sys.stdout.write("\n".join(out))
