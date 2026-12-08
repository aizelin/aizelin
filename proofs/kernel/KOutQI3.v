(** * (b2-i) : [goodOQI_step], le pas de l'automate étendu [AutoQI]. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import compiler.util.Common.
Require Import riscv.Platform.MinimalLogging bedrock2.MetricLogging riscv.Platform.MetricMinimal.
Require Import riscv.Utility.Utility riscv.Utility.Encode coqutil.Map.SortedList coqutil.Tactics.fwd.
Require Import compiler.MemoryLayout compiler.StringNameGen riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MMIO bedrock2.FE310CSemantics coqutil.Map.SortedListZ.
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys processor.KernelUIdle.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR processor.KernelPmpProc coqutil.Byte riscv.Utility.runsToNonDet.

Require Import processor.KernelPmpProc processor.KernelUSysR processor.KernelProg processor.KernelAnd.
Require Import riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import KStepIGF KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV KUConNodeP KOutP KOutQ KStepIF KGoodIB KHwInvI.

Require Import KLoopI KSafeGI KCfgInj KExitCsr KIrqCycle KGood2I KNodeInv KUserAl KNodeInvA KSafeGOI KStepIA KTrapG KChain6. 
Require Import KOutQW.
Require Import KOutQS KOutQT.
Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation ic k := (Z.of_nat (k mod 20)).
Local Notation sPP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).
Require Import KOutQI KOutQI2.

Section StepQI.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** Depuis [GoodOQIbase k], toute exécution fait une phase utilisateur jusqu'à une trap, puis un cycle du noyau qui atteint
      [GoodOQIbase k] ou [GoodOQIbase (k + 1)] (états A exclus : prologue, étape (b3)). *)
  Theorem goodOQI_step k s : GoodOQIbase k s ->
    UT s (fun t => t.(mpmode) = Machine /\ RT t (fun s' => GoodOQIbase k s' \/ GoodOQIbase (S k) s')).
  Proof.
    intros (curp & ctxs & qs & R & m0 & mc0 & h0 & -> & HD & Hpmp & Hhi & Hnpc & HCI & Hpcc & Hust & Hlog & HA).
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 (stat2_img E_pcode_ex) HD Hhi) as HE0.
    pose proof HD as HD0. cbv [Dyn imgP] in HD0. destruct HD0 as (_ & _ & _ & _ & Hok0 & _).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    (* la phase utilisateur d'un processus qui n'est pas le producteur : [user_UTRV] *)
    assert (Hcons : (W2N curp <> 0)%nat ->
      UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                      TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                      TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t)).
    { intros Hne. refine (user_UTRV Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc (Hust Hne) s0 _).
      refine (conj (proj1 Hok0) (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    (* la phase utilisateur du producteur à un pc de boucle [n] *)
    assert (Hprod : forall n j, W2N curp = 0%nat -> RiscvMachine.getPc m0 = pcZ n ->
      ProdPcOK n (getReg (RiscvMachine.getRegs m0) 8) j -> ProdRegsW n (RiscvMachine.getRegs m0) j ->
      UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                      TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                      (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
                         PW n j (psite n) (RiscvMachine.getRegs mu)))).
    { intros n j Hc Hpc HOK HRW.
      destruct (ProdPcOK_range _ _ _ HOK) as (Hnr & Hjr).
      assert (Hcfg : h_pmpcfg0 h0 = cfgP0).
      { pose proof Hpcc as Hp. unfold PmpPc, CfgOfPc in Hp. destruct Hp as (_ & Hp0 & _). apply Hp0.
        rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
      assert (Hnot : Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false).
      { rewrite Hpc. apply reg_eqb_pcZ_false; lia. }
      assert (HUst : USt (pcZ n) (RiscvMachine.getRegs m0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                        (RiscvMachine.getLog m0) h0 s0).
      { refine (conj (proj1 Hok0) (ex_intro _ m0 (ex_intro _ mc0 _))).
        refine (conj eq_refl (conj Hpc (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))).
        rewrite Hnpc, Hpc. reflexivity. }
      unfold UT. eapply runsToNonDet.runsTo_weaken;
        [exact (user_ut_cpp_xw (RiscvMachine.getRegs m0) n j (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                  (RiscvMachine.getLog m0) h0 HE0 Hcfg HOK HRW s0 HUst)|].
      intros t (H1 & H2 & H3 & H4). refine (conj _ (conj H2 (pack_trap h0 n j _ t H1 H3 H4))).
      unfold phase_log. rewrite Hnot. exact H1. }
    assert (Hnot3 : forall pc, pc <> pcZ 0x3068 -> Utility.reg_eqb pc (pcZ 0x3068) = false).
    { intros pc Hne. cbv [Utility.reg_eqb MkMachineWidth.MachineWidth_XLEN].
      destruct (Zmod.eqb pc (pcZ 0x3068)) eqn:E; [|reflexivity].
      exfalso. apply Hne. exact (proj1 (Zmod.eqb_eq _ _) E). }
    assert (Hl0 : forall pc0 : word, pc0 <> pcZ 0x3068 -> forall s', logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) ->
                    RiscvMachine.getPc m0 = pc0 -> logOf s' = outlog k).
    { intros pc0 Hne s' Hl Hpc. rewrite Hl, Hlog, Hpc. unfold phase_log. rewrite (Hnot3 _ Hne). reflexivity. }
    destruct HA as (py & cp & hv & rp & rv & q0n & q1n & HR & HQ).
    destruct (Rch_facts _ _ _ _ _ _ _ _ HR) as (Ht3 & Hq0n & Hq1n & Hcp3 & HP3 & Hhv & Hrvf & Hq0z).
    pose proof HQ as HQ0.
    destruct HQ0 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
    assert (Hcur3 : (W2N curp = 0%nat \/ W2N curp = 1%nat \/ W2N curp = 2%nat)%nat) by lia.
    destruct Hcur3 as [Hc | [Hc | Hc] ].
    - (* le producteur courant *)
      rewrite Hc in HR.
      destruct (Q5 Hc) as (n & j & Hpc & HOK & HRW & Hsite & Hpx).
      destruct (ProdPcOK_range _ _ _ HOK) as (Hnr & Hjr).
      assert (Hnotn : pcZ n <> pcZ 0x3068) by (apply pcZ_neq; lia).
      destruct py.
      + assert (Hps : psite n = 0x2094) by exact Hsite.
        refine (step_core _ _ curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc (Hprod n j Hc Hpc HOK HRW) _).
        intros t s' (mu & mcu & HQt) Hl HN.
        left; refine (case_QPY k curp ctxs qs R m0 mc0 h0 t s' n j cp hv rp rv q0n q1n HD Hc HR HQ Hps Hpx Hjr _ _ HN).
        * exists mu, mcu. exact HQt.
        * refine (Hl0 _ _ s' Hl Hpc). exact Hnotn.
      + assert (Hps : psite n = 0x2074) by exact Hsite.
        pose proof (Hq0z Hc eq_refl) as Hqn0. subst q0n.
        refine (step_core _ _ curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc (Hprod n j Hc Hpc HOK HRW) _).
        intros t s' (mu & mcu & HQt) Hl HN.
        left; refine (case_QPS k curp ctxs qs R m0 mc0 h0 t s' n j cp hv rp rv q1n HD Hc HR HQ Hps Hpx _ _ HN).
        * exists mu, mcu. exact HQt.
        * refine (Hl0 _ _ s' Hl Hpc). exact Hnotn.
    - (* le consommateur *)
      rewrite Hc in HR.
      assert (Hne : W2N curp <> 0%nat) by lia.
      destruct (Z.eq_dec cp 0x3068) as [Hcp | Hcp].
      + subst cp.
        destruct (Q1 Hc) as (Hpc0 & _).
        refine (step_core _ _ curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc (Hcons Hne) _).
        intros t s' HQt Hl HN.
        pose proof (case_QH k curp ctxs qs R m0 mc0 h0 t s' py hv rp rv q0n q1n HD Hc HR HQ Hlog HQt Hl HN) as Hg.
        destruct hv; cbn [b2n] in Hg.
        * right. replace (k + 1)%nat with (S k) in Hg by lia. exact Hg.
        * left. rewrite Nat.add_0_r in Hg. exact Hg.
      + destruct (Q1 Hc) as (Hpc0 & _).
        assert (Hnot : RiscvMachine.getPc m0 <> pcZ 0x3068).
        { rewrite Hpc0. apply pcZ_neq; destruct Hcp3 as [E | [E | E] ]; lia. }
        refine (step_core _ _ curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc (Hcons Hne) _).
        intros t s' HQt Hl HN.
        left; refine (case_QR k curp ctxs qs R m0 mc0 h0 t s' py cp hv rp rv q0n q1n HD Hc HR Hcp HQ HQt _ HN).
        refine (Hl0 _ _ s' Hl eq_refl). exact Hnot.
    - (* le processus 2 *)
      rewrite Hc in HR.
      assert (Hne : W2N curp <> 0%nat) by lia.
      destruct (Q3 Hc) as (Hpc0 & _).
      assert (Hnot : RiscvMachine.getPc m0 <> pcZ 0x3068).
      { rewrite Hpc0. apply pcZ_neq; destruct HP3 as [E | [E | E] ]; lia. }
      refine (step_core _ _ curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc (Hcons Hne) _).
      intros t s' HQt Hl HN.
      destruct (Z.eq_dec rp 0x1C10) as [Hrp | Hrp]; [ destruct rv eqn:Hrv | ].
      + subst rp. left; refine (case_QRS k curp ctxs qs R m0 mc0 h0 t s' py cp hv q0n q1n HD Hc HR HQ HQt _ HN).
        refine (Hl0 _ _ s' Hl eq_refl). exact Hnot.
      + left; refine (case_QRR k curp ctxs qs R m0 mc0 h0 t s' py cp hv rp false q0n q1n HD Hc HR (or_intror eq_refl) HQ HQt _ HN).
        refine (Hl0 _ _ s' Hl eq_refl). exact Hnot.
      + left; refine (case_QRR k curp ctxs qs R m0 mc0 h0 t s' py cp hv rp rv q0n q1n HD Hc HR (or_introl Hrp) HQ HQt _ HN).
        refine (Hl0 _ _ s' Hl eq_refl). exact Hnot.
  Qed.
End StepQI.

Print Assumptions goodOQI_step.
