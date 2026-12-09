(** * T8 (relais) : [phaseSV], variante de [T8KernelSp.phaseS] dont la sortie exporte aussi [TrapVal] (valeurs des registres
    à la trappe, comme [KOut.good2_stepW]).  Même preuve que [phaseS] avec [user_UTRV] à la place de [user_UTR] ;
    servira à dérouler [KOut.auto_next] à chaque frontière de tranche d un tour (voir [T8KernelActV]). *)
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
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR.

Open Scope Z_scope.

Require Import KChain9 KChain10 KIsoMem.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Require Import t8.T8KernelSp.

Section PhaseSV.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem phaseSV (P : Params) : Stat2 P -> KSafeGWS P ->
    forall cs curp ctxs qs R m0 mc0 h0, Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) ->
      RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) ->
      USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) ->
      CtxAll (pr_npn P) ctxs -> PmpPc (RiscvMachine.getPc m0) h0 -> AbsRun P cs (cs_of curp ctxs qs) ->
      UT (G0 m0 mc0 h0) (fun t => t.(mpmode) = Machine /\ TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t /\
        (exists lg, TrapAny lg h0 t) /\
        (exists m mc, TrapState h0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User) t /\
           RamOnly (h_pmpcfg0 h0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) (RiscvMachine.getMem m) (RiscvMachine.getXAddrs m)) /\
        RT t (fun s2 => logOf s2 = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) /\ Good2L P cs s2 /\ NextW P curp ctxs qs t s2 /\ SpResume P curp ctxs s2 /\ HighSame P t s2 /\ PhaseIso P (G0 m0 mc0 h0) s2)).
  Proof.
    intros HS2 HKS cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs.
    pose proof (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof HD as HD0. pose proof HS2 as HS2c.
    destruct HS2 as (HS & Hlo & HR00).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_lo] in Hlo.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & _).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\ TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\ TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t)).
    { refine (user_UTRV Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hu s0 _).
      refine (conj (proj1 Hok0) (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    pose proof (UT_RM s0 _ HUT) as HUT'.
    unfold UT in HUT' |- *. eapply runsToNonDet.runsTo_weaken; [exact HUT'|].
    intros t ((HTA & (m & mc & HTS & HR) & HTV) & HRM).
    pose proof HTS as HTS0.
    refine (conj (TrapAny_mode _ _ _ HTA) (conj HTV (conj (ex_intro (fun lg => TrapAny lg h0 t) _ HTA)
              (conj (ex_intro _ m (ex_intro _ mc (conj HTS0 HR))) _)))).
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht & _ & _ & Hregs' & Hmem' & _).
    assert (Hlow : forall x, Kset pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                     cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn x -> Low x).
    { intros x Hk. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x Hk). unfold Low. lia. }
    assert (HPC : PC (Kset_of (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                    curp ctxs qs) s0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User)).
    { refine (conj _ (conj eq_refl eq_refl)).
      destruct HR as (R1 & R2 & R3 & R4 & _).
      cbv [Kset_of]. cbn [mpbase getMachine].
      refine (conj R1 (conj _ (conj R3 (conj _ _)))).
      - intros x Hk. exact (R2 x (Hlow x Hk)).
      - intros x Hk Hin. exact (R4 x (Hlow x Hk) Hin).
      - intros r Hr. pose proof (HRM r Hr) as Hd. rewrite Ht in Hd. cbn [mpbase getMachine] in Hd, Hregs'.
        rewrite Hregs' in Hd. exact Hd. }
    eapply runsToNonDet.runsTo_weaken; [exact (HKS curp ctxs qs R m0 mc0 h0 _ _ t HD0 Hpmp Hctx HPC HTS0 HTA)|].
    intros s' (HLG & HNW & HSP & HHI).
    pose proof HNW as HNW0.
    destruct HNW0 as (b_in & h' & curp' & ctxs' & qs' & R' & mf & mcf & h2 & Ht' & (Hs' & HDn & Hpa & Huh & Hnn & Hus & Hcn & Hpp & Hab') & _).
    refine (conj HLG (conj _ (conj HNW (conj HSP (conj HHI _))))).
    - exists curp', ctxs', qs', R', mf, mcf, h2.
      refine (conj Hs' (conj HDn (conj Hpa (conj Huh (conj Hnn (conj Hus (conj Hcn (conj Hpp _)))))))).
      exact (AbsRun_trans _ _ _ _ Habs Hab').
    - intros x Hx Hown. rewrite (HHI x Hx), Ht. cbn [mpbase getMachine]. rewrite Hmem'. cbn [mpbase getMachine].
      exact (proj2 (proj2 (proj2 (proj2 HR))) x (KOwnHi.notOwnStH _ _ Hown)).
  Qed.
End PhaseSV.
