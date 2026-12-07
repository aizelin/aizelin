(** * Interruptions, phase 2, lot L4 (b1) : la région accessible de [p0] après une phase d'un autre processus et un cycle.

    Assemblage de [KFrameL4] (au-dessus de [pr_lo P]), [KFrameL4b] (au-dessous, hors programme) et [KProgBytes]
    (octets de programme) pour l'image :
    - [acc_after_cycle_img] : phase de [curp <> p0] puis cycle du noyau de l'image (depuis l'état d'arrêt [t] de la phase) :
      la mémoire d'arrivée [sf] et la mémoire de départ [m0] ont les mêmes octets sur toute [Acc (of_hw hu)] ;
    - [pendingB_mem_step] : la clause mémoire de [PendingB] passe de [m0] à la mémoire d'arrivée. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import Kernel KCompile KChain4 KChain6 KChain8 KReset KUCon KAccReg KSafeGI KSafeGOI KCfgInj KFrameL4.
Require KHwMie.
Require Import processor.PrivPlatform processor.CsrSpec processor.PmpSpec processor.KernelConf processor.KernelUserNI
  processor.KernelUProd processor.KernelPmpProc processor.KernelPmpSnip processor.KernelUSysR processor.KernelPhase
  processor.KernelSaves processor.KernelProgs.
Require Import riscv.Platform.FE310ExtSpec.
Require Import coqutil.Map.Interface.
Require Import KImageStat KFootFine KFrameL4b KProgBytes.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).

(** [S_fine] est décidable (comparaisons d'entiers). *)
Lemma S_fine_dec (x : word) : {S_fine x} + {~ S_fine x}.
Proof.
  unfold S_fine.
  destruct (Z_lt_dec (Zmod.unsigned x) 0x1820) as [H1|H1]; [ left; lia | ].
  destruct (Z_lt_dec (Zmod.unsigned x) 0x1C00) as [H2|H2]; [ right; lia | ].
  destruct (Z_lt_dec (Zmod.unsigned x) 0x1C28) as [H3|H3]; [ left; lia | ].
  destruct (Z_lt_dec (Zmod.unsigned x) 0x2000) as [H4|H4]; [ right; lia | ].
  destruct (Z_lt_dec (Zmod.unsigned x) 0x209C) as [H5|H5]; [ left; lia | ].
  destruct (Z_lt_dec (Zmod.unsigned x) 0x20A0) as [H6|H6]; [ right; lia | ].
  destruct (Z_lt_dec (Zmod.unsigned x) 0x20B5) as [H7|H7]; [ left; lia | ].
  destruct (Z_lt_dec (Zmod.unsigned x) 0x3000) as [H8|H8]; [ right; lia | ].
  destruct (Z_lt_dec (Zmod.unsigned x) 0x307C) as [H9|H9]; [ left; lia | right; lia ].
Qed.

(** La région accessible ne dépend que des registres PMP. *)
Lemma Acc_pmpsame (c c0 : PrivRegs) (x : word) : pmpsame c c0 -> Acc c0 x -> Acc c x.
Proof.
  intros Hs (at_ & a & n & Hn & Hok & Hw). exists at_, a, n. split; [ exact Hn | ]. split; [ | exact Hw ].
  rewrite (pmpsame_okR _ _ _ _ _ Hs). exact Hok.
Qed.

Section FrameL4c.
  Context {UC : UCon}.
  Local Notation Mm t := (RiscvMachine.getMem (getMachine (mpbase t))).

  (** Phase de [curp <> p0] puis cycle du noyau de l'image : la mémoire d'arrivée et la mémoire de départ ont les
      mêmes octets sur la région accessible de [p0]. *)
  Lemma acc_after_cycle_img p0 curp ctxs qs R (m0 : RiscvMachine.RiscvMachine) mc0 h0 (t sf : MPrivMachine) (hu : HW) :
    Stat2 imgP -> Dyn imgP curp ctxs qs R m0 mc0 h0 -> UHi (RiscvMachine.getMem m0) ->
    CfgInj (pr_npn imgP) ctxs -> (p0 < pr_npn imgP)%nat -> W2N curp <> p0 ->
    PmpC (cfg_of_snip (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0)))) hu ->
    TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t ->
    CycPostI imgP p0 curp ctxs qs (Mm t) sf ->
    forall x : word, Acc (of_hw hu) x -> map.get (Mm sf) x = map.get (RiscvMachine.getMem m0) x.
  Proof.
    intros HS2 HD Hhi HI Hp0 Hne Hp HT HC x Hacc.
    destruct (Dyn_cfg_ne imgP curp ctxs qs R m0 mc0 h0 p0 HD HI Hp0 Hne) as (Hne' & Hc).
    pose proof (acc_ge_1C00 hu _ x Hp Hc Hacc) as Hge.
    destruct (Z_le_dec (pr_lo imgP) (Zmod.unsigned x)) as [Hhigh | Hlow].
    - exact (acc_hi_after_cycle_inj imgP p0 curp ctxs qs R m0 mc0 h0 t sf hu HS2 HD HI Hp0 Hne Hp HT HC x Hacc Hhigh).
    - destruct (S_fine_dec x) as [Hs | Hs].
      + pose proof HC as HC1.
        destruct HC1 as (curp' & ctxs' & qs' & R' & m' & mc' & h2 & Hsf & HD' & _ & Hhi2 & _).
        assert (Hm : Mm sf = RiscvMachine.getMem m') by (rewrite Hsf; reflexivity).
        rewrite Hm.
        exact (eq_sym (UEnv_bytes_agree _ _ _ _ _ _ _ _
                 (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi)
                 (UEnv_of_Dyn imgP curp' ctxs' qs' R' m' mc' h2 HS2 HD' Hhi2) x Hge Hs)).
      + exact (acc_low_nonprog p0 curp ctxs qs R m0 mc0 h0 t sf hu _ HD HT HC Hp Hc Hne' x Hacc Hs).
  Qed.

  (** La clause mémoire de [PendingB] : l'état interrompu [u] et la mémoire d'arrivée [sf] ont les mêmes octets sur
      [Acc cs0], quand [u] et la mémoire de départ [m0] les avaient. *)
  Lemma pendingB_mem_step p0 curp ctxs qs R (m0 : RiscvMachine.RiscvMachine) mc0 h0 (t sf u : MPrivMachine) (hu : HW)
    (cs0 : PrivRegs) :
    Stat2 imgP -> Dyn imgP curp ctxs qs R m0 mc0 h0 -> UHi (RiscvMachine.getMem m0) ->
    CfgInj (pr_npn imgP) ctxs -> (p0 < pr_npn imgP)%nat -> W2N curp <> p0 ->
    PmpC (cfg_of_snip (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0)))) hu ->
    TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t ->
    CycPostI imgP p0 curp ctxs qs (Mm t) sf ->
    mpcsrs u = of_hw hu -> pmpsame (mpcsrs u) cs0 ->
    (forall x, Acc cs0 x -> map.get (Mm u) x = map.get (RiscvMachine.getMem m0) x) ->
    forall x, Acc cs0 x -> map.get (Mm u) x = map.get (Mm sf) x.
  Proof.
    intros HS2 HD Hhi HI Hp0 Hne Hp HT HC Hu Hs Hmem x Hacc.
    assert (Hs' : pmpsame (of_hw hu) cs0) by (rewrite <- Hu; exact Hs).
    assert (Hacc' : Acc (of_hw hu) x) by exact (Acc_pmpsame _ _ x Hs' Hacc).
    exact (eq_trans (Hmem x Hacc)
                    (eq_sym (acc_after_cycle_img p0 curp ctxs qs R m0 mc0 h0 t sf hu HS2 HD Hhi HI Hp0 Hne Hp HT HC x Hacc'))).
  Qed.
End FrameL4c.

Print Assumptions S_fine_dec.
Print Assumptions acc_after_cycle_img.
Print Assumptions pendingB_mem_step.
