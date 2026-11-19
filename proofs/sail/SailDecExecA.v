(** * Décodage puis exécution des 29 instructions de calcul : [InvM] conservé (engendré par scripts/sail-gen-decexec.py A)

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
  Aizelin.Sail.SailDec_ADD Aizelin.Sail.SailFull_ADD Aizelin.Sail.SailDec_SUB Aizelin.Sail.SailFull_SUB Aizelin.Sail.SailDec_SLL Aizelin.Sail.SailFull_SLL Aizelin.Sail.SailDec_SLT Aizelin.Sail.SailFull_SLT Aizelin.Sail.SailDec_SLTU Aizelin.Sail.SailFull_SLTU Aizelin.Sail.SailDec_XOR Aizelin.Sail.SailFull_XOR Aizelin.Sail.SailDec_SRL Aizelin.Sail.SailFull_SRL Aizelin.Sail.SailDec_SRA Aizelin.Sail.SailFull_SRA Aizelin.Sail.SailDec_OR Aizelin.Sail.SailFull_OR Aizelin.Sail.SailDec_AND Aizelin.Sail.SailFull_AND Aizelin.Sail.SailDec_ADDI Aizelin.Sail.SailFull_ADDI Aizelin.Sail.SailDec_SLTI Aizelin.Sail.SailFull_SLTI Aizelin.Sail.SailDec_SLTIU Aizelin.Sail.SailFull_SLTIU Aizelin.Sail.SailDec_XORI Aizelin.Sail.SailFull_XORI Aizelin.Sail.SailDec_ORI Aizelin.Sail.SailFull_ORI Aizelin.Sail.SailDec_ANDI Aizelin.Sail.SailFull_ANDI Aizelin.Sail.SailDec_SLLI Aizelin.Sail.SailFull_SLLI Aizelin.Sail.SailDec_SRLI Aizelin.Sail.SailFull_SRLI Aizelin.Sail.SailDec_SRAI Aizelin.Sail.SailFull_SRAI Aizelin.Sail.SailDec_LUI Aizelin.Sail.SailFull_LUI Aizelin.Sail.SailDec_AUIPC Aizelin.Sail.SailFull_AUIPC Aizelin.Sail.SailDec_MUL Aizelin.Sail.SailFull_MUL Aizelin.Sail.SailDec_MULH Aizelin.Sail.SailFull_MULH Aizelin.Sail.SailDec_MULHSU Aizelin.Sail.SailFull_MULHSU Aizelin.Sail.SailDec_MULHU Aizelin.Sail.SailFull_MULHU Aizelin.Sail.SailDec_DIV Aizelin.Sail.SailFull_DIV Aizelin.Sail.SailDec_DIVU Aizelin.Sail.SailFull_DIVU Aizelin.Sail.SailDec_REM Aizelin.Sail.SailFull_REM Aizelin.Sail.SailDec_REMU Aizelin.Sail.SailFull_REMU.
Import Defs.
Local Open Scope Z_scope.

Definition fam_compute (w: mword 32) : Prop :=
  known w 0xFE00707F 0x33 \/
  known w 0xFE00707F 0x40000033 \/
  known w 0xFE00707F 0x1033 \/
  known w 0xFE00707F 0x2033 \/
  known w 0xFE00707F 0x3033 \/
  known w 0xFE00707F 0x4033 \/
  known w 0xFE00707F 0x5033 \/
  known w 0xFE00707F 0x40005033 \/
  known w 0xFE00707F 0x6033 \/
  known w 0xFE00707F 0x7033 \/
  known w 0x707F 0x13 \/
  known w 0x707F 0x2013 \/
  known w 0x707F 0x3013 \/
  known w 0x707F 0x4013 \/
  known w 0x707F 0x6013 \/
  known w 0x707F 0x7013 \/
  known w 0xFE00707F 0x1013 \/
  known w 0xFE00707F 0x5013 \/
  known w 0xFE00707F 0x40005013 \/
  known w 0x7F 0x37 \/
  known w 0x7F 0x17 \/
  known w 0xFE00707F 0x2000033 \/
  known w 0xFE00707F 0x2001033 \/
  known w 0xFE00707F 0x2002033 \/
  known w 0xFE00707F 0x2003033 \/
  known w 0xFE00707F 0x2004033 \/
  known w 0xFE00707F 0x2005033 \/
  known w 0xFE00707F 0x2006033 \/
  known w 0xFE00707F 0x2007033.

Definition spec_compute_inst (i: Instruction) : Prop :=
  match i with
  | IInstruction (Add _ _ _) | IInstruction (Sub _ _ _) | IInstruction (Sll _ _ _) | IInstruction (Slt _ _ _) | IInstruction (Sltu _ _ _)
  | IInstruction (Xor _ _ _) | IInstruction (Srl _ _ _) | IInstruction (Sra _ _ _) | IInstruction (Or _ _ _) | IInstruction (And _ _ _)
  | IInstruction (Addi _ _ _) | IInstruction (Slti _ _ _) | IInstruction (Sltiu _ _ _) | IInstruction (Xori _ _ _) | IInstruction (Ori _ _ _) | IInstruction (Andi _ _ _)
  | IInstruction (Slli _ _ _) | IInstruction (Srli _ _ _) | IInstruction (Srai _ _ _) | IInstruction (Lui _ _) | IInstruction (Auipc _ _)
  | MInstruction (Mul _ _ _) | MInstruction (Mulh _ _ _) | MInstruction (Mulhsu _ _ _) | MInstruction (Mulhu _ _ _)
  | MInstruction (Div _ _ _) | MInstruction (Divu _ _ _) | MInstruction (Rem _ _ _) | MInstruction (Remu _ _ _) => True
  | _ => False
  end.

Lemma InvM_misa (st: sstate) (cs: PrivRegs) : InvM st cs -> st misa = misa_coeur.
Proof. intros ((H1 & H2 & H3 & H4 & H5 & H6) & _ & _). exact H6. Qed.

Section A.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  Theorem InvM_decexec_ADD (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x33 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_ADD w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_ADD w st Hk) in R. cbv iota beta in R.
      rewrite execute_RTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_RTYPE _ _ _ _) R). }
    rewrite (rdec_ADD (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_SUB (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x40000033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_SUB w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_SUB w st Hk) in R. cbv iota beta in R.
      rewrite execute_RTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_RTYPE _ _ _ _) R). }
    rewrite (rdec_SUB (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_SLL (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x1033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_SLL w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_SLL w st Hk) in R. cbv iota beta in R.
      rewrite execute_RTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_RTYPE _ _ _ _) R). }
    rewrite (rdec_SLL (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_SLT (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x2033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_SLT w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_SLT w st Hk) in R. cbv iota beta in R.
      rewrite execute_RTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_RTYPE _ _ _ _) R). }
    rewrite (rdec_SLT (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_SLTU (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x3033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_SLTU w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_SLTU w st Hk) in R. cbv iota beta in R.
      rewrite execute_RTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_RTYPE _ _ _ _) R). }
    rewrite (rdec_SLTU (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_XOR (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x4033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_XOR w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_XOR w st Hk) in R. cbv iota beta in R.
      rewrite execute_RTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_RTYPE _ _ _ _) R). }
    rewrite (rdec_XOR (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_SRL (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x5033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_SRL w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_SRL w st Hk) in R. cbv iota beta in R.
      rewrite execute_RTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_RTYPE _ _ _ _) R). }
    rewrite (rdec_SRL (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_SRA (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x40005033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_SRA w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_SRA w st Hk) in R. cbv iota beta in R.
      rewrite execute_RTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_RTYPE _ _ _ _) R). }
    rewrite (rdec_SRA (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_OR (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x6033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_OR w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_OR w st Hk) in R. cbv iota beta in R.
      rewrite execute_RTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_RTYPE _ _ _ _) R). }
    rewrite (rdec_OR (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_AND (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x7033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_AND w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_AND w st Hk) in R. cbv iota beta in R.
      rewrite execute_RTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_RTYPE _ _ _ _) R). }
    rewrite (rdec_AND (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_ADDI (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x13 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_ADDI w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_ADDI w st Hk) in R. cbv iota beta in R.
      rewrite execute_ITYPE_dispatch in R. exact (nw_run _ st st' _ (nw_ITYPE _ _ _ _) R). }
    rewrite (rdec_ADDI (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_SLTI (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x2013 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_SLTI w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_SLTI w st Hk) in R. cbv iota beta in R.
      rewrite execute_ITYPE_dispatch in R. exact (nw_run _ st st' _ (nw_ITYPE _ _ _ _) R). }
    rewrite (rdec_SLTI (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_SLTIU (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x3013 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_SLTIU w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_SLTIU w st Hk) in R. cbv iota beta in R.
      rewrite execute_ITYPE_dispatch in R. exact (nw_run _ st st' _ (nw_ITYPE _ _ _ _) R). }
    rewrite (rdec_SLTIU (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_XORI (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x4013 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_XORI w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_XORI w st Hk) in R. cbv iota beta in R.
      rewrite execute_ITYPE_dispatch in R. exact (nw_run _ st st' _ (nw_ITYPE _ _ _ _) R). }
    rewrite (rdec_XORI (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_ORI (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x6013 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_ORI w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_ORI w st Hk) in R. cbv iota beta in R.
      rewrite execute_ITYPE_dispatch in R. exact (nw_run _ st st' _ (nw_ITYPE _ _ _ _) R). }
    rewrite (rdec_ORI (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_ANDI (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x7013 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_ANDI w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_ANDI w st Hk) in R. cbv iota beta in R.
      rewrite execute_ITYPE_dispatch in R. exact (nw_run _ st st' _ (nw_ITYPE _ _ _ _) R). }
    rewrite (rdec_ANDI (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_SLLI (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x1013 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_SLLI w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_SLLI w st Hk) in R. cbv iota beta in R.
      rewrite execute_SHIFTIOP_dispatch in R. exact (nw_run _ st st' _ (nw_SHIFTIOP _ _ _ _) R). }
    rewrite (rdec_SLLI (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_SRLI (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x5013 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_SRLI w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_SRLI w st Hk) in R. cbv iota beta in R.
      rewrite execute_SHIFTIOP_dispatch in R. exact (nw_run _ st st' _ (nw_SHIFTIOP _ _ _ _) R). }
    rewrite (rdec_SRLI (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_SRAI (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x40005013 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_SRAI w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_SRAI w st Hk) in R. cbv iota beta in R.
      rewrite execute_SHIFTIOP_dispatch in R. exact (nw_run _ st st' _ (nw_SHIFTIOP _ _ _ _) R). }
    rewrite (rdec_SRAI (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_LUI (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x7F 0x37 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_LUI w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_LUI w st Hk) in R. cbv iota beta in R.
      rewrite execute_UTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_UTYPE _ _ _) R). }
    rewrite (rdec_LUI (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_AUIPC (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x7F 0x17 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel.
    destruct (full_AUIPC w st s Hk Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_AUIPC w st Hk) in R. cbv iota beta in R.
      rewrite execute_UTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_UTYPE _ _ _) R). }
    rewrite (rdec_AUIPC (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_MUL (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x2000033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel. pose proof (InvM_misa _ _ HI) as Hm.
    destruct (full_MUL w st s Hk Hm Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_MUL w st Hk Hm) in R. cbv iota beta in R.
      rewrite execute_MUL_dispatch in R. exact (nw_run _ st st' _ (nw_MUL _ _ _ _) R). }
    rewrite (rdec_MUL (uint w) Hk) in E.
    exact (finish_M _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_MULH (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x2001033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel. pose proof (InvM_misa _ _ HI) as Hm.
    destruct (full_MULH w st s Hk Hm Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_MULH w st Hk Hm) in R. cbv iota beta in R.
      rewrite execute_MUL_dispatch in R. exact (nw_run _ st st' _ (nw_MUL _ _ _ _) R). }
    rewrite (rdec_MULH (uint w) Hk) in E.
    exact (finish_M _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_MULHSU (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x2002033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel. pose proof (InvM_misa _ _ HI) as Hm.
    destruct (full_MULHSU w st s Hk Hm Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_MULHSU w st Hk Hm) in R. cbv iota beta in R.
      rewrite execute_MUL_dispatch in R. exact (nw_run _ st st' _ (nw_MUL _ _ _ _) R). }
    rewrite (rdec_MULHSU (uint w) Hk) in E.
    exact (finish_M _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_MULHU (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x2003033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel. pose proof (InvM_misa _ _ HI) as Hm.
    destruct (full_MULHU w st s Hk Hm Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_MULHU w st Hk Hm) in R. cbv iota beta in R.
      rewrite execute_MUL_dispatch in R. exact (nw_run _ st st' _ (nw_MUL _ _ _ _) R). }
    rewrite (rdec_MULHU (uint w) Hk) in E.
    exact (finish_M _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_DIV (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x2004033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel. pose proof (InvM_misa _ _ HI) as Hm.
    destruct (full_DIV w st s Hk Hm Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_DIV w st Hk Hm) in R. cbv iota beta in R.
      rewrite execute_DIV_dispatch in R. exact (nw_run _ st st' _ (nw_DIV _ _ _ _) R). }
    rewrite (rdec_DIV (uint w) Hk) in E.
    exact (finish_M _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_DIVU (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x2005033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel. pose proof (InvM_misa _ _ HI) as Hm.
    destruct (full_DIVU w st s Hk Hm Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_DIVU w st Hk Hm) in R. cbv iota beta in R.
      rewrite execute_DIV_dispatch in R. exact (nw_run _ st st' _ (nw_DIV _ _ _ _) R). }
    rewrite (rdec_DIVU (uint w) Hk) in E.
    exact (finish_M _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_REM (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x2006033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel. pose proof (InvM_misa _ _ HI) as Hm.
    destruct (full_REM w st s Hk Hm Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_REM w st Hk Hm) in R. cbv iota beta in R.
      rewrite execute_REM_dispatch in R. exact (nw_run _ st st' _ (nw_REM _ _ _ _) R). }
    rewrite (rdec_REM (uint w) Hk) in E.
    exact (finish_M _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_REMU (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0xFE00707F 0x2007033 -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel. pose proof (InvM_misa _ _ HI) as Hm.
    destruct (full_REMU w st s Hk Hm Hrel) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_REMU w st Hk Hm) in R. cbv iota beta in R.
      rewrite execute_REM_dispatch in R. exact (nw_run _ st st' _ (nw_REM _ _ _ _) R). }
    rewrite (rdec_REMU (uint w) Hk) in E.
    exact (finish_M _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_compute (w: mword 32) (st: sstate) (s: MPrivMachine) : fam_compute w -> InvM st (mpcsrs s) -> rel st s ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hw HI Hrel. unfold fam_compute in Hw.

    destruct Hw as [Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|Hk]]]]]]]]]]]]]]]]]]]]]]]]]]]].

    - exact (InvM_decexec_ADD w st s Hk HI Hrel).

    - exact (InvM_decexec_SUB w st s Hk HI Hrel).

    - exact (InvM_decexec_SLL w st s Hk HI Hrel).

    - exact (InvM_decexec_SLT w st s Hk HI Hrel).

    - exact (InvM_decexec_SLTU w st s Hk HI Hrel).

    - exact (InvM_decexec_XOR w st s Hk HI Hrel).

    - exact (InvM_decexec_SRL w st s Hk HI Hrel).

    - exact (InvM_decexec_SRA w st s Hk HI Hrel).

    - exact (InvM_decexec_OR w st s Hk HI Hrel).

    - exact (InvM_decexec_AND w st s Hk HI Hrel).

    - exact (InvM_decexec_ADDI w st s Hk HI Hrel).

    - exact (InvM_decexec_SLTI w st s Hk HI Hrel).

    - exact (InvM_decexec_SLTIU w st s Hk HI Hrel).

    - exact (InvM_decexec_XORI w st s Hk HI Hrel).

    - exact (InvM_decexec_ORI w st s Hk HI Hrel).

    - exact (InvM_decexec_ANDI w st s Hk HI Hrel).

    - exact (InvM_decexec_SLLI w st s Hk HI Hrel).

    - exact (InvM_decexec_SRLI w st s Hk HI Hrel).

    - exact (InvM_decexec_SRAI w st s Hk HI Hrel).

    - exact (InvM_decexec_LUI w st s Hk HI Hrel).

    - exact (InvM_decexec_AUIPC w st s Hk HI Hrel).

    - exact (InvM_decexec_MUL w st s Hk HI Hrel).

    - exact (InvM_decexec_MULH w st s Hk HI Hrel).

    - exact (InvM_decexec_MULHSU w st s Hk HI Hrel).

    - exact (InvM_decexec_MULHU w st s Hk HI Hrel).

    - exact (InvM_decexec_DIV w st s Hk HI Hrel).

    - exact (InvM_decexec_DIVU w st s Hk HI Hrel).

    - exact (InvM_decexec_REM w st s Hk HI Hrel).

    - exact (InvM_decexec_REMU w st s Hk HI Hrel).

  Qed.
End A.


Lemma fam_compute_spec (w: mword 32) : fam_compute w -> spec_compute_inst (decode RV32IM (uint w)).
Proof.
  intros Hw. unfold fam_compute in Hw.

  destruct Hw as [Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|[Hk|Hk]]]]]]]]]]]]]]]]]]]]]]]]]]]].

  - rewrite (rdec_ADD (uint w) Hk). exact I.

  - rewrite (rdec_SUB (uint w) Hk). exact I.

  - rewrite (rdec_SLL (uint w) Hk). exact I.

  - rewrite (rdec_SLT (uint w) Hk). exact I.

  - rewrite (rdec_SLTU (uint w) Hk). exact I.

  - rewrite (rdec_XOR (uint w) Hk). exact I.

  - rewrite (rdec_SRL (uint w) Hk). exact I.

  - rewrite (rdec_SRA (uint w) Hk). exact I.

  - rewrite (rdec_OR (uint w) Hk). exact I.

  - rewrite (rdec_AND (uint w) Hk). exact I.

  - rewrite (rdec_ADDI (uint w) Hk). exact I.

  - rewrite (rdec_SLTI (uint w) Hk). exact I.

  - rewrite (rdec_SLTIU (uint w) Hk). exact I.

  - rewrite (rdec_XORI (uint w) Hk). exact I.

  - rewrite (rdec_ORI (uint w) Hk). exact I.

  - rewrite (rdec_ANDI (uint w) Hk). exact I.

  - rewrite (rdec_SLLI (uint w) Hk). exact I.

  - rewrite (rdec_SRLI (uint w) Hk). exact I.

  - rewrite (rdec_SRAI (uint w) Hk). exact I.

  - rewrite (rdec_LUI (uint w) Hk). exact I.

  - rewrite (rdec_AUIPC (uint w) Hk). exact I.

  - rewrite (rdec_MUL (uint w) Hk). exact I.

  - rewrite (rdec_MULH (uint w) Hk). exact I.

  - rewrite (rdec_MULHSU (uint w) Hk). exact I.

  - rewrite (rdec_MULHU (uint w) Hk). exact I.

  - rewrite (rdec_DIV (uint w) Hk). exact I.

  - rewrite (rdec_DIVU (uint w) Hk). exact I.

  - rewrite (rdec_REM (uint w) Hk). exact I.

  - rewrite (rdec_REMU (uint w) Hk). exact I.

Qed.


(** Témoins : un mot concret de la famille, décodé par la spécification en l'instruction attendue. *)

Lemma wit_compute_ADD : fam_compute (Ox"00000033" : mword 32) /\ decode RV32IM (uint (Ox"00000033" : mword 32)) = IInstruction (Add 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_SUB : fam_compute (Ox"40000033" : mword 32) /\ decode RV32IM (uint (Ox"40000033" : mword 32)) = IInstruction (Sub 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_SLL : fam_compute (Ox"00001033" : mword 32) /\ decode RV32IM (uint (Ox"00001033" : mword 32)) = IInstruction (Sll 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_SLT : fam_compute (Ox"00002033" : mword 32) /\ decode RV32IM (uint (Ox"00002033" : mword 32)) = IInstruction (Slt 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_SLTU : fam_compute (Ox"00003033" : mword 32) /\ decode RV32IM (uint (Ox"00003033" : mword 32)) = IInstruction (Sltu 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_XOR : fam_compute (Ox"00004033" : mword 32) /\ decode RV32IM (uint (Ox"00004033" : mword 32)) = IInstruction (Xor 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_SRL : fam_compute (Ox"00005033" : mword 32) /\ decode RV32IM (uint (Ox"00005033" : mword 32)) = IInstruction (Srl 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_SRA : fam_compute (Ox"40005033" : mword 32) /\ decode RV32IM (uint (Ox"40005033" : mword 32)) = IInstruction (Sra 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_OR : fam_compute (Ox"00006033" : mword 32) /\ decode RV32IM (uint (Ox"00006033" : mword 32)) = IInstruction (Or 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_AND : fam_compute (Ox"00007033" : mword 32) /\ decode RV32IM (uint (Ox"00007033" : mword 32)) = IInstruction (And 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_ADDI : fam_compute (Ox"00000013" : mword 32) /\ decode RV32IM (uint (Ox"00000013" : mword 32)) = IInstruction (Addi 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_SLTI : fam_compute (Ox"00002013" : mword 32) /\ decode RV32IM (uint (Ox"00002013" : mword 32)) = IInstruction (Slti 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_SLTIU : fam_compute (Ox"00003013" : mword 32) /\ decode RV32IM (uint (Ox"00003013" : mword 32)) = IInstruction (Sltiu 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_XORI : fam_compute (Ox"00004013" : mword 32) /\ decode RV32IM (uint (Ox"00004013" : mword 32)) = IInstruction (Xori 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_ORI : fam_compute (Ox"00006013" : mword 32) /\ decode RV32IM (uint (Ox"00006013" : mword 32)) = IInstruction (Ori 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_ANDI : fam_compute (Ox"00007013" : mword 32) /\ decode RV32IM (uint (Ox"00007013" : mword 32)) = IInstruction (Andi 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_SLLI : fam_compute (Ox"00001013" : mword 32) /\ decode RV32IM (uint (Ox"00001013" : mword 32)) = IInstruction (Slli 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_SRLI : fam_compute (Ox"00005013" : mword 32) /\ decode RV32IM (uint (Ox"00005013" : mword 32)) = IInstruction (Srli 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_SRAI : fam_compute (Ox"40005013" : mword 32) /\ decode RV32IM (uint (Ox"40005013" : mword 32)) = IInstruction (Srai 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_LUI : fam_compute (Ox"00000037" : mword 32) /\ decode RV32IM (uint (Ox"00000037" : mword 32)) = IInstruction (Lui 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_AUIPC : fam_compute (Ox"00000017" : mword 32) /\ decode RV32IM (uint (Ox"00000017" : mword 32)) = IInstruction (Auipc 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_MUL : fam_compute (Ox"02000033" : mword 32) /\ decode RV32IM (uint (Ox"02000033" : mword 32)) = MInstruction (Mul 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_MULH : fam_compute (Ox"02001033" : mword 32) /\ decode RV32IM (uint (Ox"02001033" : mword 32)) = MInstruction (Mulh 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_MULHSU : fam_compute (Ox"02002033" : mword 32) /\ decode RV32IM (uint (Ox"02002033" : mword 32)) = MInstruction (Mulhsu 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_MULHU : fam_compute (Ox"02003033" : mword 32) /\ decode RV32IM (uint (Ox"02003033" : mword 32)) = MInstruction (Mulhu 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_DIV : fam_compute (Ox"02004033" : mword 32) /\ decode RV32IM (uint (Ox"02004033" : mword 32)) = MInstruction (Div 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_DIVU : fam_compute (Ox"02005033" : mword 32) /\ decode RV32IM (uint (Ox"02005033" : mword 32)) = MInstruction (Divu 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_REM : fam_compute (Ox"02006033" : mword 32) /\ decode RV32IM (uint (Ox"02006033" : mword 32)) = MInstruction (Rem 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_compute_REMU : fam_compute (Ox"02007033" : mword 32) /\ decode RV32IM (uint (Ox"02007033" : mword 32)) = MInstruction (Remu 0 0 0).
Proof.
  split.
  - unfold fam_compute, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.
