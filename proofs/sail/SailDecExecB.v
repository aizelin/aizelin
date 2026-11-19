(** * Décodage puis exécution des branchements conditionnels, de JAL et de JALR : [InvM] conservé (engendré par scripts/sail-gen-decexec.py B)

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
  Aizelin.Sail.SailDec_BEQ Aizelin.Sail.SailFull_BEQ Aizelin.Sail.SailDec_BNE Aizelin.Sail.SailFull_BNE Aizelin.Sail.SailDec_BLT Aizelin.Sail.SailFull_BLT Aizelin.Sail.SailDec_BGE Aizelin.Sail.SailFull_BGE Aizelin.Sail.SailDec_BLTU Aizelin.Sail.SailFull_BLTU Aizelin.Sail.SailDec_BGEU Aizelin.Sail.SailFull_BGEU Aizelin.Sail.SailDec_JAL Aizelin.Sail.SailFull_JAL Aizelin.Sail.SailDec_JALR Aizelin.Sail.SailFull_JALR.
Import Defs.
Local Open Scope Z_scope.

Definition fam_branch (w: mword 32) : Prop :=
  known w 0x707F 0x63 \/
  known w 0x707F 0x1063 \/
  known w 0x707F 0x4063 \/
  known w 0x707F 0x5063 \/
  known w 0x707F 0x6063 \/
  known w 0x707F 0x7063.

Definition fam_jal (w: mword 32) : Prop := known w 0x7F 0x6F.
Definition fam_jalr (w: mword 32) : Prop := known w 0x707F 0x67.

Definition spec_branch_inst (i: Instruction) : Prop :=
  match i with IInstruction (Beq _ _ _) | IInstruction (Bne _ _ _) | IInstruction (Blt _ _ _) | IInstruction (Bge _ _ _) | IInstruction (Bltu _ _ _) | IInstruction (Bgeu _ _ _) => True | _ => False end.
Definition spec_jal_inst (i: Instruction) : Prop := match i with IInstruction (Jal _ _) => True | _ => False end.
Definition spec_jalr_inst (i: Instruction) : Prop := match i with IInstruction (Jalr _ _ _) => True | _ => False end.

Definition branch_hyp (w: mword 32) (st: sstate) : Prop :=
  (known w 0x707F 0x63 -> (sail_bop BEQ (sget st (ridx (Regidx (subrange_vec_dec w 19 15)))) (sget st (ridx (Regidx (subrange_vec_dec w 24 20)))) = true -> uint (add_vec (st PC) (sign_extend' 32 (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b"0" : mword 1)))) mod 4 = 0)) /\
  (known w 0x707F 0x1063 -> (sail_bop BNE (sget st (ridx (Regidx (subrange_vec_dec w 19 15)))) (sget st (ridx (Regidx (subrange_vec_dec w 24 20)))) = true -> uint (add_vec (st PC) (sign_extend' 32 (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b"0" : mword 1)))) mod 4 = 0)) /\
  (known w 0x707F 0x4063 -> (sail_bop BLT (sget st (ridx (Regidx (subrange_vec_dec w 19 15)))) (sget st (ridx (Regidx (subrange_vec_dec w 24 20)))) = true -> uint (add_vec (st PC) (sign_extend' 32 (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b"0" : mword 1)))) mod 4 = 0)) /\
  (known w 0x707F 0x5063 -> (sail_bop BGE (sget st (ridx (Regidx (subrange_vec_dec w 19 15)))) (sget st (ridx (Regidx (subrange_vec_dec w 24 20)))) = true -> uint (add_vec (st PC) (sign_extend' 32 (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b"0" : mword 1)))) mod 4 = 0)) /\
  (known w 0x707F 0x6063 -> (sail_bop BLTU (sget st (ridx (Regidx (subrange_vec_dec w 19 15)))) (sget st (ridx (Regidx (subrange_vec_dec w 24 20)))) = true -> uint (add_vec (st PC) (sign_extend' 32 (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b"0" : mword 1)))) mod 4 = 0)) /\
  (known w 0x707F 0x7063 -> (sail_bop BGEU (sget st (ridx (Regidx (subrange_vec_dec w 19 15)))) (sget st (ridx (Regidx (subrange_vec_dec w 24 20)))) = true -> uint (add_vec (st PC) (sign_extend' 32 (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b"0" : mword 1)))) mod 4 = 0)).

Section B.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel2 := (@rel2 Mem Registers).

  Theorem InvM_decexec_BEQ (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x63 -> InvM st (mpcsrs s) -> rel2 st s ->
    (sail_bop BEQ (sget st (ridx (Regidx (subrange_vec_dec w 19 15)))) (sget st (ridx (Regidx (subrange_vec_dec w 24 20)))) = true -> uint (add_vec (st PC) (sign_extend' 32 (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b"0" : mword 1)))) mod 4 = 0) ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel Hal.
    destruct (full_BEQ w st s Hk Hrel Hal) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_BEQ w st Hk) in R. cbv iota beta in R.
      rewrite execute_BTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_BTYPE _ _ _ _) R). }
    rewrite (rdec_BEQ (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_BNE (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x1063 -> InvM st (mpcsrs s) -> rel2 st s ->
    (sail_bop BNE (sget st (ridx (Regidx (subrange_vec_dec w 19 15)))) (sget st (ridx (Regidx (subrange_vec_dec w 24 20)))) = true -> uint (add_vec (st PC) (sign_extend' 32 (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b"0" : mword 1)))) mod 4 = 0) ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel Hal.
    destruct (full_BNE w st s Hk Hrel Hal) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_BNE w st Hk) in R. cbv iota beta in R.
      rewrite execute_BTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_BTYPE _ _ _ _) R). }
    rewrite (rdec_BNE (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_BLT (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x4063 -> InvM st (mpcsrs s) -> rel2 st s ->
    (sail_bop BLT (sget st (ridx (Regidx (subrange_vec_dec w 19 15)))) (sget st (ridx (Regidx (subrange_vec_dec w 24 20)))) = true -> uint (add_vec (st PC) (sign_extend' 32 (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b"0" : mword 1)))) mod 4 = 0) ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel Hal.
    destruct (full_BLT w st s Hk Hrel Hal) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_BLT w st Hk) in R. cbv iota beta in R.
      rewrite execute_BTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_BTYPE _ _ _ _) R). }
    rewrite (rdec_BLT (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_BGE (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x5063 -> InvM st (mpcsrs s) -> rel2 st s ->
    (sail_bop BGE (sget st (ridx (Regidx (subrange_vec_dec w 19 15)))) (sget st (ridx (Regidx (subrange_vec_dec w 24 20)))) = true -> uint (add_vec (st PC) (sign_extend' 32 (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b"0" : mword 1)))) mod 4 = 0) ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel Hal.
    destruct (full_BGE w st s Hk Hrel Hal) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_BGE w st Hk) in R. cbv iota beta in R.
      rewrite execute_BTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_BTYPE _ _ _ _) R). }
    rewrite (rdec_BGE (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_BLTU (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x6063 -> InvM st (mpcsrs s) -> rel2 st s ->
    (sail_bop BLTU (sget st (ridx (Regidx (subrange_vec_dec w 19 15)))) (sget st (ridx (Regidx (subrange_vec_dec w 24 20)))) = true -> uint (add_vec (st PC) (sign_extend' 32 (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b"0" : mword 1)))) mod 4 = 0) ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel Hal.
    destruct (full_BLTU w st s Hk Hrel Hal) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_BLTU w st Hk) in R. cbv iota beta in R.
      rewrite execute_BTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_BTYPE _ _ _ _) R). }
    rewrite (rdec_BLTU (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_BGEU (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x7063 -> InvM st (mpcsrs s) -> rel2 st s ->
    (sail_bop BGEU (sget st (ridx (Regidx (subrange_vec_dec w 19 15)))) (sget st (ridx (Regidx (subrange_vec_dec w 24 20)))) = true -> uint (add_vec (st PC) (sign_extend' 32 (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 7 7)) (subrange_vec_dec w 30 25)) (subrange_vec_dec w 11 8)) ('b"0" : mword 1)))) mod 4 = 0) ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel Hal.
    destruct (full_BGEU w st s Hk Hrel Hal) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_BGEU w st Hk) in R. cbv iota beta in R.
      rewrite execute_BTYPE_dispatch in R. exact (nw_run _ st st' _ (nw_BTYPE _ _ _ _) R). }
    rewrite (rdec_BGEU (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_JAL (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x7F 0x6F -> InvM st (mpcsrs s) -> rel2 st s ->
    snpc s = Zmod.add (spc s) (ZToReg 4) -> uint (add_vec (st PC) (sign_extend' 32 (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 19 12)) (subrange_vec_dec w 20 20)) (subrange_vec_dec w 30 21)) ('b"0" : mword 1)))) mod 4 = 0 ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel Hinv Hal.
    destruct (full_JAL w st s Hk Hrel Hinv Hal) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_JAL w st Hk) in R. cbv iota beta in R.
      rewrite execute_JAL_dispatch in R. exact (nw_run _ st st' _ (nw_JAL _ _) R). }
    rewrite (rdec_JAL (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_JALR (w: mword 32) (st: sstate) (s: MPrivMachine) : known w 0x707F 0x67 -> InvM st (mpcsrs s) -> rel2 st s ->
    snpc s = Zmod.add (spc s) (ZToReg 4) -> uint (jalr_target (sget st (ridx (Regidx (subrange_vec_dec w 19 15)))) (subrange_vec_dec w 31 20)) mod 4 = 0 ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hk HI Hrel Hinv Hal.
    destruct (full_JALR w st s Hk Hrel Hinv Hal) as (st' & s' & R & E & Rel).
    exists st', s'. refine (conj R (conj E (conj Rel _))).
    assert (Hs : prot_same st st').
    { rewrite run_bind, (dec_JALR w st Hk) in R. cbv iota beta in R.
      rewrite execute_JALR_dispatch in R. exact (nw_run _ st st' _ (nw_JALR _ _ _) R). }
    rewrite (rdec_JALR (uint w) Hk) in E.
    exact (finish_I _ st st' s s' Hs HI E).
  Qed.

  Theorem InvM_decexec_branch (w: mword 32) (st: sstate) (s: MPrivMachine) : fam_branch w -> InvM st (mpcsrs s) -> rel2 st s -> branch_hyp w st ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hw HI Hrel Hh. unfold fam_branch in Hw. unfold branch_hyp in Hh.
    destruct Hh as (H1 & H2 & H3 & H4 & H5 & H6).

    destruct Hw as [Hk|[Hk|[Hk|[Hk|[Hk|Hk]]]]].

    - exact (InvM_decexec_BEQ w st s Hk HI Hrel (H1 Hk)).

    - exact (InvM_decexec_BNE w st s Hk HI Hrel (H2 Hk)).

    - exact (InvM_decexec_BLT w st s Hk HI Hrel (H3 Hk)).

    - exact (InvM_decexec_BGE w st s Hk HI Hrel (H4 Hk)).

    - exact (InvM_decexec_BLTU w st s Hk HI Hrel (H5 Hk)).

    - exact (InvM_decexec_BGEU w st s Hk HI Hrel (H6 Hk)).

  Qed.
End B.


Lemma fam_branch_spec (w: mword 32) : fam_branch w -> spec_branch_inst (decode RV32IM (uint w)).
Proof.
  intros Hw. unfold fam_branch in Hw.

  destruct Hw as [Hk|[Hk|[Hk|[Hk|[Hk|Hk]]]]].

  - rewrite (rdec_BEQ (uint w) Hk). exact I.

  - rewrite (rdec_BNE (uint w) Hk). exact I.

  - rewrite (rdec_BLT (uint w) Hk). exact I.

  - rewrite (rdec_BGE (uint w) Hk). exact I.

  - rewrite (rdec_BLTU (uint w) Hk). exact I.

  - rewrite (rdec_BGEU (uint w) Hk). exact I.

Qed.

Lemma fam_jal_spec (w: mword 32) : fam_jal w -> spec_jal_inst (decode RV32IM (uint w)).
Proof. intros Hk. rewrite (rdec_JAL (uint w) Hk). exact I. Qed.

Lemma fam_jalr_spec (w: mword 32) : fam_jalr w -> spec_jalr_inst (decode RV32IM (uint w)).
Proof. intros Hk. rewrite (rdec_JALR (uint w) Hk). exact I. Qed.


(** Témoins : un mot concret de la famille (champs nuls), décodé par la spécification en l'instruction attendue. *)

Lemma wit_branch_BEQ : fam_branch (Ox"00000063" : mword 32) /\ decode RV32IM (uint (Ox"00000063" : mword 32)) = IInstruction (Beq 0 0 0).
Proof.
  split.
  - unfold fam_branch, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_branch_BNE : fam_branch (Ox"00001063" : mword 32) /\ decode RV32IM (uint (Ox"00001063" : mword 32)) = IInstruction (Bne 0 0 0).
Proof.
  split.
  - unfold fam_branch, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_branch_BLT : fam_branch (Ox"00004063" : mword 32) /\ decode RV32IM (uint (Ox"00004063" : mword 32)) = IInstruction (Blt 0 0 0).
Proof.
  split.
  - unfold fam_branch, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_branch_BGE : fam_branch (Ox"00005063" : mword 32) /\ decode RV32IM (uint (Ox"00005063" : mword 32)) = IInstruction (Bge 0 0 0).
Proof.
  split.
  - unfold fam_branch, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_branch_BLTU : fam_branch (Ox"00006063" : mword 32) /\ decode RV32IM (uint (Ox"00006063" : mword 32)) = IInstruction (Bltu 0 0 0).
Proof.
  split.
  - unfold fam_branch, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_branch_BGEU : fam_branch (Ox"00007063" : mword 32) /\ decode RV32IM (uint (Ox"00007063" : mword 32)) = IInstruction (Bgeu 0 0 0).
Proof.
  split.
  - unfold fam_branch, known. vm_compute. repeat first [reflexivity | (left; reflexivity) | right].
  - vm_compute. reflexivity.
Qed.

Lemma wit_branch_JAL : fam_jal (Ox"0000006F" : mword 32) /\ decode RV32IM (uint (Ox"0000006F" : mword 32)) = IInstruction (Jal 0 0).
Proof. split; [unfold fam_jal, known; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
Lemma wit_branch_JALR : fam_jalr (Ox"00000067" : mword 32) /\ decode RV32IM (uint (Ox"00000067" : mword 32)) = IInstruction (Jalr 0 0 0).
Proof. split; [unfold fam_jalr, known; vm_compute; reflexivity | vm_compute; reflexivity]. Qed.
