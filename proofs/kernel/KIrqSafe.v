(** * Interruptions, palier 3 : sûreté du cycle du noyau après une interruption.

    [KSafeI P] : depuis un état utilisateur [sl] atteint sans toucher à l'empreinte du noyau, l'entrée d'interruption
    [irq_entry sl] est un [TrapStateG] et le cycle du noyau est sûr jusqu'au retour en mode utilisateur ([RT _ PostU]).
    Même preuve que [KSafeImg.ksafe_of_dom], par [leaf_safe] généralisé à [TrapStateG]. *)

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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7 KTrapG KChain8 KSafeImg.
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
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

Section KSafeI.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.

  Definition KSafeI (P : Params) : Prop :=
    forall curp ctxs qs R m0 mc0 h0 sl,
      Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 ->
      PC (Kset_of P curp ctxs qs) (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
      RT (irq_entry sl) PostU.

  Lemma ksafeI_of_dom (P : Params) : Stat P ->
    (forall curp ctxs qs, length ctxs = (36 * pr_npn P)%nat -> length qs = pr_nen P ->
       (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) ->
       Dom S_img (Fk (pr_pf P) (pr_slo P) (pr_shi P)
                    (args8 (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P) (pr_tdst P) (pr_ne P) (pr_cap P))
                    (pr_entry P) (pr_ie P) (pr_it P) (pr_R00 P) (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P)
                    (pr_tdst P) curp ctxs qs (pr_doms P) (pr_srcs P) (pr_dsts P) (pr_npn P) (pr_capn P))) ->
    KSafeI P.
  Proof.
    intros HS Hdomf curp ctxs qs R m0 mc0 h0 sl HD Hpmp HPC.
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_npn pr_nen pr_capn pr_pf pr_slo pr_shi pr_cur pr_cbase pr_qbase pr_tdom pr_tsrc
      pr_tdst pr_ne pr_cap pr_doms pr_srcs pr_dsts pr_R00 pr_entry pr_ie pr_it] in Hdomf.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
    cbv [Kset_of] in HPC.
    destruct sl as [ [ml mcl] csl mdl ].
    pose proof HPC as HPC0. destruct HPC0 as (_ & Hcs & Hmd). cbn [mpcsrs mpmode] in Hcs, Hmd. subst csl mdl.
    exact (leaf_safe pf shi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
             R slo R00 m0 mc0 h0 entry ie it _ _ Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 (proj1 HPD)
             Hok0 Hent Hmscr (Hksp _ Hcur) Hea Her (Hdisj _ Hcur) Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4
             (Hcodefar _ Hcur) Hca Hcb HF0 Hsub0 Hregs0 Hvalid0 HPC (TrapStateG_irq (Hw := eq_refl) h0 ml mcl (proj1 Hok0)) Hpmp
             (fun ctxs' Hl' m Hm k Hk => Hdomf curp ctxs' qs (eq_trans Hl' Hl1) Hl2 Hinv m Hm k Hk)).
  Qed.
End KSafeI.

Theorem ksafeI_img : KSafeI imgP.
Proof.
  refine (ksafeI_of_dom imgP (proj1 (stat2_img E_pcode_ex)) _).
  intros curp ctxs qs Hl Hlq Hq.
  exact (Fk_dom_img curp ctxs qs Hl Hlq Hq).
Qed.
