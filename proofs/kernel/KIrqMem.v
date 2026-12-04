(** * Interruptions, phase 2, lot L4 (c-3), (H2) : cadre mémoire du processus interrompu lui-même.

    [PendingB] exige, pour le nœud interrompu [u] (CSR [of_hw h0]) et la mémoire [m] d'arrivée du cycle du noyau, que
    [u] et [m] aient les mêmes octets sur [Acc (of_hw h0)].  [irq_acc_mem] le démontre sur le modèle de
    [KFrameL4c.acc_after_cycle_img] :
    - au-dessus de [pr_lo imgP] ([kfoot_hi_not]) et hors de [S_fine] ([KFoot_img_fine]) : aucune empreinte du noyau,
      le cadre de [IrqPostG] (octet défini de [u] conservé) s'applique, le domaine est l'hypothèse [Hdom] ;
    - sur les octets de programme ([S_fine], de 0x1C00 à [pr_lo]) : [UEnv_bytes_agree] entre la mémoire de départ [m0]
      et [m] (toutes deux sous [Dyn]), plus l'hypothèse [Hprog] : le nœud interrompu [u] n'a pas modifié les octets de
      programme de sa région accessible.

    Restent donc deux entrées à fournir par l'appelant : [Hdom] (le cycle du noyau ne crée aucun octet défini hors de
    l'empreinte : à ajouter à [IrqPostG] depuis le [Hdom] de [CycPostI]) et [Hprog] (invariant de nœud « UEnv » pour
    [u], ou [Unch] sur les octets exécutables plus la non-inscriptibilité des octets de programme). *)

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
Require Import KImageStat KFootFine KFrameL4b KProgBytes KFrameL4c.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).

Section IrqMem.
  Context {UC : UCon}.
  Local Notation Mm t := (RiscvMachine.getMem (getMachine (mpbase t))).

  (** Le nœud interrompu [u] et la mémoire [m] d'arrivée du cycle ont les mêmes octets sur [Acc (of_hw h0)]. *)
  Lemma irq_acc_mem curp ctxs qs R (m0 : RiscvMachine.RiscvMachine) mc0 h0
    curp' ctxs' qs' R' (m : RiscvMachine.RiscvMachine) mc h2 (u : MPrivMachine) :
    Stat2 imgP -> Dyn imgP curp ctxs qs R m0 mc0 h0 -> UHi (RiscvMachine.getMem m0) -> PmpAny h0 ->
    Dyn imgP curp' ctxs' qs' R' m mc h2 -> UHi (RiscvMachine.getMem m) ->
    (forall x, ~ KFoot imgP curp ctxs qs x -> map.get (Mm u) x <> None ->
       map.get (RiscvMachine.getMem m) x = map.get (Mm u) x) ->
    (forall x, Acc (of_hw h0) x -> map.get (RiscvMachine.getMem m) x <> None -> map.get (Mm u) x <> None) ->
    (forall x, Acc (of_hw h0) x -> S_fine x -> map.get (Mm u) x = map.get (RiscvMachine.getMem m0) x) ->
    forall x, Acc (of_hw h0) x -> map.get (Mm u) x = map.get (RiscvMachine.getMem m) x.
  Proof.
    intros HS2 HD Hhi HPmp HD' Hhi2 Hfr Hdom Hprog x Hacc.
    assert (Hge : 0x1C00 <= Zmod.unsigned x).
    { destruct HPmp as [H | [H | H]].
      - exact (acc_ge_1C00 h0 cfgP0 x H (or_introl eq_refl) Hacc).
      - exact (acc_ge_1C00 h0 cfgP1 x H (or_intror (or_introl eq_refl)) Hacc).
      - exact (acc_ge_1C00 h0 cfgP2 x H (or_intror (or_intror eq_refl)) Hacc). }
    assert (Hcase : ~ KFoot imgP curp ctxs qs x -> map.get (Mm u) x = map.get (RiscvMachine.getMem m) x).
    { intros Hnk.
      destruct (map.get (Mm u) x) as [v|] eqn:Eu.
      - pose proof (Hfr x Hnk ltac:(rewrite Eu; discriminate)) as H. rewrite Eu in H. exact (eq_sym H).
      - destruct (map.get (RiscvMachine.getMem m) x) as [w|] eqn:Em; [ | reflexivity ].
        exfalso. refine (Hdom x Hacc _ Eu). rewrite Em. discriminate. }
    pose proof HD as HD0.
    cbv [Dyn] in HD. destruct HD as (Hl1 & Hl2 & Hcur & Hinv & _).
    destruct (Z_le_dec (pr_lo imgP) (Zmod.unsigned x)) as [Hhigh | Hlow].
    - exact (Hcase (kfoot_hi_not imgP HS2 curp ctxs qs x Hl1 Hl2 Hinv Hhigh)).
    - destruct (S_fine_dec x) as [Hs | Hs].
      + rewrite (Hprog x Hacc Hs).
        exact (UEnv_bytes_agree _ _ _ _ _ _ _ _ (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD0 Hhi)
                 (UEnv_of_Dyn imgP curp' ctxs' qs' R' m mc h2 HS2 HD' Hhi2) x Hge Hs).
      + apply Hcase. intro HK. apply Hs.
        refine (KFoot_img_fine curp ctxs qs x _ _ _ HK); [ rewrite Hl1; reflexivity | rewrite Hl2; reflexivity | ].
        intros uf Huf. exact (Hinv uf Huf).
  Qed.
End IrqMem.

Print Assumptions irq_acc_mem.
