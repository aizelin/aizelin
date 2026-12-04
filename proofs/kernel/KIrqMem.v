(** * Interruptions, phase 2, lot L4 (c-3), (H2) : cadre mémoire du processus interrompu lui-même.

    [PendingB] exige, pour le nœud interrompu [u] (CSR [of_hw h0]) et la mémoire [m] d'arrivée du cycle du noyau, que
    [u] et [m] aient les mêmes octets sur [Acc (of_hw h0)].  [irq_acc_mem] le démontre sur le modèle de
    [KFrameL4c.acc_after_cycle_img] :
    - au-dessus de [pr_lo imgP] ([kfoot_hi_not]) et hors de [S_fine] ([KFoot_img_fine]) : aucune empreinte du noyau,
      le cadre de [IrqPostG] (octet défini de [u] conservé) s'applique, le domaine est l'hypothèse [Hdom] ;
    - sur les octets de programme ([S_fine], de 0x1C00 à [pr_lo]) : [UEnv_bytes_agree] entre la mémoire de départ [m0]
      et [m] (toutes deux sous [Dyn]), plus l'hypothèse [Hprog] : le nœud interrompu [u] n'a pas modifié les octets de
      programme de sa région accessible.

    Deux entrées sont fournies par l'appelant : [Hdom] (le cycle du noyau ne crée aucun octet défini hors de
    l'empreinte : c'est le conjoint de domaine de [IrqPostG], de la forme du [Hdom] de [CycPostI]) et [Hprog].

    [irq_acc_mem_lo] : [Hprog] se déduit de [LoSame m0 u] (l'invariant de nœud [KNodeInvL.MemLo] de [UT_XSI_PCNAL] : le
    mode U ne range jamais sous 0x4000, [KMemU.run1_lo]), car [S_fine] est sous 0x307C. *)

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
Require Import KImageStat KFootFine KFrameL4b KProgBytes KFrameL4c KMemU.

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
    (forall x : word,
       (forall curp2 ctxs2 qs2, length ctxs2 = (36 * pr_npn imgP)%nat -> length qs2 = pr_nen imgP ->
          (forall uf, In uf qs2 -> (length (fst uf) + length (snd uf) = pr_capn imgP)%nat) -> ~ KFoot imgP curp2 ctxs2 qs2 x) ->
       map.get (RiscvMachine.getMem m) x <> None -> map.get (Mm u) x <> None) ->
    (forall x, Acc (of_hw h0) x -> S_fine x -> map.get (Mm u) x = map.get (RiscvMachine.getMem m0) x) ->
    forall x, Acc (of_hw h0) x -> map.get (Mm u) x = map.get (RiscvMachine.getMem m) x.
  Proof.
    intros HS2 HD Hhi HPmp HD' Hhi2 Hfr Hdom Hprog x Hacc.
    assert (Hge : 0x1C00 <= Zmod.unsigned x).
    { destruct HPmp as [H | [H | H]].
      - exact (acc_ge_1C00 h0 cfgP0 x H (or_introl eq_refl) Hacc).
      - exact (acc_ge_1C00 h0 cfgP1 x H (or_intror (or_introl eq_refl)) Hacc).
      - exact (acc_ge_1C00 h0 cfgP2 x H (or_intror (or_intror eq_refl)) Hacc). }
    pose proof HD as HD0.
    cbv [Dyn] in HD. destruct HD as (Hl1 & Hl2 & Hcur & Hinv & _).
    assert (Hcase : (forall curp2 ctxs2 qs2, length ctxs2 = (36 * pr_npn imgP)%nat -> length qs2 = pr_nen imgP ->
                       (forall uf, In uf qs2 -> (length (fst uf) + length (snd uf) = pr_capn imgP)%nat) ->
                       ~ KFoot imgP curp2 ctxs2 qs2 x) -> map.get (Mm u) x = map.get (RiscvMachine.getMem m) x).
    { intros Hnk'. pose proof (Hnk' curp ctxs qs Hl1 Hl2 Hinv) as Hnk.
      destruct (map.get (Mm u) x) as [v|] eqn:Eu.
      - pose proof (Hfr x Hnk ltac:(rewrite Eu; discriminate)) as H. rewrite Eu in H. exact (eq_sym H).
      - destruct (map.get (RiscvMachine.getMem m) x) as [w|] eqn:Em; [ | reflexivity ].
        exfalso. refine (Hdom x Hnk' _ Eu). rewrite Em. discriminate. }
    destruct (Z_le_dec (pr_lo imgP) (Zmod.unsigned x)) as [Hhigh | Hlow].
    - exact (Hcase (fun c2 x2 q2 Hl1' Hl2' Hq' => kfoot_hi_not imgP HS2 c2 x2 q2 x Hl1' Hl2' Hq' Hhigh)).
    - destruct (S_fine_dec x) as [Hs | Hs].
      + rewrite (Hprog x Hacc Hs).
        exact (UEnv_bytes_agree _ _ _ _ _ _ _ _ (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD0 Hhi)
                 (UEnv_of_Dyn imgP curp' ctxs' qs' R' m mc h2 HS2 HD' Hhi2) x Hge Hs).
      + apply Hcase. intros c2 x2 q2 Hl1' Hl2' Hq' HK. apply Hs.
        refine (KFoot_img_fine c2 x2 q2 x _ _ _ HK); [ rewrite Hl1'; reflexivity | rewrite Hl2'; reflexivity | ].
        intros uf Huf. exact (Hq' uf Huf).
  Qed.

  Lemma S_fine_low (x : word) : S_fine x -> Low x.
  Proof. unfold S_fine, Low. lia. Qed.

  (** Même énoncé, [Hprog] remplacé par l'invariant de nœud : [u] a, sous 0x4000, les octets de la mémoire de départ [m0]. *)
  Lemma irq_acc_mem_lo curp ctxs qs R (m0 : RiscvMachine.RiscvMachine) mc0 h0
    curp' ctxs' qs' R' (m : RiscvMachine.RiscvMachine) mc h2 (u : MPrivMachine) :
    Stat2 imgP -> Dyn imgP curp ctxs qs R m0 mc0 h0 -> UHi (RiscvMachine.getMem m0) -> PmpAny h0 ->
    Dyn imgP curp' ctxs' qs' R' m mc h2 -> UHi (RiscvMachine.getMem m) ->
    (forall x, ~ KFoot imgP curp ctxs qs x -> map.get (Mm u) x <> None ->
       map.get (RiscvMachine.getMem m) x = map.get (Mm u) x) ->
    (forall x : word,
       (forall curp2 ctxs2 qs2, length ctxs2 = (36 * pr_npn imgP)%nat -> length qs2 = pr_nen imgP ->
          (forall uf, In uf qs2 -> (length (fst uf) + length (snd uf) = pr_capn imgP)%nat) -> ~ KFoot imgP curp2 ctxs2 qs2 x) ->
       map.get (RiscvMachine.getMem m) x <> None -> map.get (Mm u) x <> None) ->
    LoSame m0 (getMachine (mpbase u)) ->
    forall x, Acc (of_hw h0) x -> map.get (Mm u) x = map.get (RiscvMachine.getMem m) x.
  Proof.
    intros HS2 HD Hhi HPmp HD' Hhi2 Hfr Hdom HL.
    exact (irq_acc_mem curp ctxs qs R m0 mc0 h0 curp' ctxs' qs' R' m mc h2 u HS2 HD Hhi HPmp HD' Hhi2 Hfr Hdom
             (fun x _ Hs => HL x (S_fine_low x Hs))).
  Qed.
End IrqMem.

Print Assumptions irq_acc_mem.
Print Assumptions irq_acc_mem_lo.
