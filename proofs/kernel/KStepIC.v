(** * Interruptions, phase 2, (H4) et (c-3) : pas permissif d'un bon état dont les interruptions sont armées.

    [ArmedHW h] : [h] est la configuration du producteur (première phase, [cfgP0]) avec [meie = 0] et [mtvec] en mode 0 ;
    [armed_hboot] : c'est celle de [hboot h] (H4, tirée de [boot.s] : [csrw mie] à 0x80, [mtvec = 0x100]).

    [good2_step_armed] : d'un bon état [Good2 imgP] de première phase ([ArmedS]), toute exécution du pas permissif [XSI]
    rejoint un bon état de même nature interruptions désarmées ([GoodOff]) ou, si une interruption est prise, un
    [GoodIB] (processus suivant [<> p0], [GoodIBn]) interruptions désarmées ([GoodIO]). *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import Kernel KCompile KChain4 KChain6 KChain8 KChain9 KImageStat KImageEx KImageHex KImageHex2 KReset KFinalC KSafeImg
  KHwMem KHwMie KHwInvI KUserPC KIrqPhase KIrqDrive KUCon KUConImg KSafeO KStepIA.
Require Import processor.KernelEntry processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr
  processor.KernelUSys processor.KernelUSysR processor.KernelUT processor.KernelProt processor.KernelTrip processor.KernelUProd processor.KernelUCons processor.KernelProgs.
Require Import processor.KernelUserNI processor.KernelPmpSnip processor.KernelPmpProc.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.
Require Import coqutil.Map.Interface.
Require Import KStepI KGood2I KSafeGOI KStepIAA KUtRel KUtRelC KIrqTransportC KTrapAnyR KGoodIB KNodeInv KUserAl KNodeInvA KXProg
  KCfgInj KFrameL4c KSiteExt KExitCsr KResumeB.

Require Import KStepIBn KSafeGI KIrqMem KIrqPhase KIrqPend KNodeInvL KMemU KXsProg KHwInvI KSafeImg KImageStat processor.KernelBoot KSafeO KStepI.
Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** Les registres sauvegardés tiennent dans un contexte de 36 emplacements. *)

Section StepIC.
  Context {UC : UCon} {SE : SiteExt UC}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Definition ArmedHW (h : HW) : Prop :=
    h_pmpcfg0 h = cfgP0 /\ r_meie (of_hw h) = 0 /\ r_mtvm (of_hw h) = 0.

  Lemma armed_hboot h : ArmedHW (hboot h).
  Proof. unfold ArmedHW. cbv [hboot of_hw r_meie r_mtvm h_pmpcfg0 cfgP0]. repeat split; vm_compute; reflexivity. Qed.

  Definition GoodOffC (s : MPrivMachine) : Prop := Good2 imgP s /\ Unch img_mem xs_img2 s /\ IrqOffI s.

  Definition GoodIO (s : MPrivMachine) : Prop := GoodIB imgP s /\ Unch img_mem xs_img2 s /\ IrqOffI s.

  Definition ArmedS (s : MPrivMachine) : Prop :=
    forall curp ctxs qs R m0 mc0 h0, s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User ->
      Dyn imgP curp ctxs qs R m0 mc0 h0 -> ArmedHW h0 /\ CfgInj (pr_npn imgP) ctxs.

  Lemma CsrKeep_refl c : CsrKeep c c.
  Proof. repeat split; reflexivity. Qed.

  Lemma Dyn_pmpdyn (P : Params) curp ctxs qs R m0 mc0 h0 :
    Dyn P curp ctxs qs R m0 mc0 h0 -> (W2N curp < pr_npn P)%nat /\ PmpC (cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0)))) h0.
  Proof.
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Dyn pr_npn]. intros (_ & _ & H3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & HA & Hc & _)).
    exact (conj H3 (conj Hc HA)).
  Qed.

  Theorem good2_step_armed : Stat2 imgP -> KSafeGO imgP -> KSafeGI imgP ->
    forall s, Good2 imgP s -> Unch img_mem xs_img2 s -> ArmedS s ->
      runsTo XSI s (fun s' => GoodOffC s' \/ GoodIO s').
  Proof.
    intros HS2 HKO HKI s Hg HU Harm.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hust & Hctx & Hpcc).
    pose proof (Harm curp ctxs qs R m0 mc0 h0 Hs HD) as (HArm & Hcfg).
    destruct HArm as (Hc0 & Hmeie0 & Hmtvm0).
    subst s.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    pose proof (Dyn_pmpdyn imgP curp ctxs qs R m0 mc0 h0 HD) as (Hcurlt & HPmpC).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    set (lg := phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)).
    assert (HUT : UT s0 (fun t => TrapAny lg h0 t /\ TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t)).
    { refine (user_ut Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hust s0 _).
      refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    assert (HPP : forall t, (TrapAny lg h0 t /\ TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t) ->
                    mpmode t = Machine /\ exists lg', TrapAny lg' h0 t).
    { intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) (ex_intro (fun lg0 => TrapAny lg0 h0 t) lg HTA)). }
    pose proof (node_pmppc_A _ h0 s0 HPP Hok Hpmp eq_refl eq_refl Hal HUT) as HPc0.
    refine (UT_XSI_TAULQ _ img_mem xs_img2 s0 h0 lg _ _ eq_refl eq_refl Hprot HU Hnn Hal
              (nommio_P0 h0 Hpmp Hc0) (NoLoSt_of_hw h0 Hpmp) HUT _ _ _).
    - intros t (HTA & _) _ _. exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (HKO curp ctxs qs R m0 mc0 h0 sl _ t HD Hpmp Hctx HPC HTS HTA) as HRT.
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hg & _ & Hoff) HUt' _.
      apply runsToNonDet.runsToDone. left. exact (conj (Good2L_Good2 _ _ t' Hg) (conj HUt' Hoff)).
    - intros u b HUu Hpc Hun Hnn' Hal' Hl Hlo Ht.
      pose proof Hpc as (Hbc & Hcs & Hmd).
      assert (Hcs' : mpcsrs u = of_hw h0) by exact Hcs.
      assert (HPcu : PmpPc (RiscvMachine.getPc (getMachine (mpbase u))) h0).
      { refine (node_pmppc_A _ h0 u HPP Hok Hpmp Hcs' Hmd Hal' HUu). }
      refine (irq_obligation (Kset_of imgP curp ctxs qs) s0 (IrqPostG imgP curp ctxs qs u) _ u Hmtvm0 Hpc Hun eq_refl
                (HKI curp ctxs qs R m0 mc0 h0 u HD Hpmp Hctx Hhi Hpc Hal' HPcu) _).
      intros t HPost HUt HI. apply runsToNonDet.runsToDone. right.
        destruct HPost as (curp' & ctxs' & qs' & R' & m & mc & h2 & Hsf & HD' & Hpmp2 & Hhi2 & Hnpc2 & Hust2 & Hctxi & HPc2 & HAbs & Hcur'
                        & Hpcu & Hregu & Hx2u & Hlog & Hoff & Hfr & Hdom & HW0 & HCKN).
        subst t.
        assert (Hn : (1 < pr_npn imgP)%nat) by (vm_compute; repeat constructor).
        assert (Hne : W2N curp' <> W2N curp).
        { rewrite Hcur'. intros E.
          destruct (Nat.lt_ge_cases (W2N curp + 1) (pr_npn imgP)) as [Hl' | Hge].
          - rewrite Nat.mod_small in E by exact Hl'. lia.
          - assert (Hq : (W2N curp + 1)%nat = pr_npn imgP) by lia. rewrite Hq in E. rewrite Nat.mod_same in E by lia. lia. }
        assert (HCKN' : CsrKeepN (of_hw h0) (of_hw h2)).
        { change (CsrKeepN (mpcsrs u) (of_hw h2)) in HCKN. rewrite Hcs' in HCKN. exact HCKN. }
        pose proof (CsrKeep_cycle _ _ _ (CsrKeep_refl _) Hmeie0 HCKN') as HCK.
        pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HCKN')))))) as Hmeie2.
        assert (HUT0 : UT u (fun t0 => mpmode t0 = Machine /\ TrapAny lg h0 t0)).
        { unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact HUu|]. intros t0 (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA). }
        pose proof (UT_PuB_node h0 s0 u Hc0 HPc0 HPcu Hl HUT0) as HUTpb.
        assert (Hsm : pmpsame (mpcsrs u) (of_hw h0)).
        { rewrite Hcs'. exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))). }
        assert (HXa : forall a, In a (RiscvMachine.getXAddrs (getMachine (mpbase u))) -> Acc (of_hw h0) a -> XProg a).
        { intros a Hin Hacc. exact (xa_acc_prog h0 a Hpmp (proj1 Hun a Hin) Hacc). }
        pose proof (irq_acc_mem_lo curp ctxs qs R m0 mc0 h0 curp' ctxs' qs' R' m mc h2 u HS2 HD Hhi Hpmp HD' Hhi2 Hfr Hdom Hlo) as HM.
        assert (HPmpC' : PmpC (cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs' (bits.of_Z 32 0)))) h0).
        { rewrite (HW0 (W2N curp) Hcurlt). exact HPmpC. }
        refine (conj _ (conj HUt Hoff)). left.
        exists (W2N curp), curp', ctxs', qs', R', m, mc, h2, u, (of_hw h0), h0.
        refine (conj _ (conj Hne (conj (Hust2 Hne) HPc2))).
        refine (conj eq_refl (conj HD' (conj Hpmp2 (conj Hhi2 (conj Hnpc2 (conj Hcurlt (conj Hctxi
                  (conj (CfgInj_W0Same _ _ _ HW0 Hcfg) (conj _ (conj HCK Hmeie2)))))))))).
        refine (conj Hmd (conj Hcs' (conj HUTpb (conj Hsm (conj Hpcu (conj Hregu (conj Hnn' (conj HXa (conj HM (conj HPmpC' Hx2u)))))))))).
  Qed.
End StepIC.

Print Assumptions armed_hboot.
Print Assumptions good2_step_armed.
