(** T14 lot 3a : le noyau compilé puis la sortie, en pas COMPTÉS.

    Pendant compté de [KRTEmbedQ.kernel_exit_RT_Q] : le compte du noyau compilé est celui de
    [KKernelCostLog.kernel_trap_compiled_log_N] ([KERNEL_COST_B capn] pas de la plateforme de base, puis enfouis par
    [KernelCountGate.RTN_embed_restricted]) ; la sortie ([trap_exit]) est donnée comme hypothèse [HXC], de même forme
    que [KRTEmbedQ.exit_cont_Q] avec un compte [nx] (c'est le lot 3c : stubs en code machine avec compte). *)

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
Require Import KRTEmbedQ KKernelCost KKernelCostLog.
Require processor.KernelCountRun processor.KernelCountGate processor.KernelCount.


Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import processor.KernelPmpProc.
Require Import KRTEmbed.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).


Section RTEmbedQN.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.

  Lemma kernel_exit_RTN_Q (nx : nat) p_funcs stack_hi ret_addr
    (cur cbase qbase tdom tsrc tdst ne cap curp : word) (ctxs : list word)
    (qs : list (list word * list word)) (doms srcs dsts : list word) (npn nen capn : nat)
    (R : mem32 -> Prop) (mH : mem32) stack_lo (Rdata0 Rx : mem32 -> Prop) (b : MetricRiscvMachine) (h1 : HW)
    (tramp_pc : word) (jal_imm : Z) (Q : MPrivMachine -> Prop) :
    (Separation.sep (Separation.sep (Separation.sep (Scalars.scalar32 cur curp)
        (Scalars.scalar32 (cur + bits.of_Z 32 4)%Zmod (N2W npn)))
        (KArrs cbase qbase tdom tsrc tdst capn ctxs qs doms srcs dsts)) R) mH ->
    ne = N2W nen -> cap = N2W capn ->
    (0 < npn)%nat -> length ctxs = (36 * npn)%nat -> length qs = nen ->
    length doms = npn -> length srcs = nen -> length dsts = nen ->
    (W2N curp < npn)%nat ->
    (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = capn)%nat) ->
    Z.of_nat (npn + nen + capn)%nat < 2 ^ 20 ->
    req_stack_size_kernel <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / SeparationLogic.bytes_per_word ->
    Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod SeparationLogic.bytes_per_word = 0 ->
    getPc b = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) ->
    map.get (getRegs b) RegisterNames.ra = Some ret_addr ->
    Zmod.unsigned ret_addr mod 4 = 0 ->
    LowerPipeline.arg_regs_contain (getRegs b) [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] ->
    LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs_kernel mH
      (RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] Rdata0)
      (RexecKx tramp_pc jal_imm ret_addr Rx) b ->
    CtxCfg npn ctxs -> @hw_okM 32 h1 -> PmpAny h1 -> h_mpp h1 = 0 ->
    Zmod.unsigned cbase mod 4 = 0 -> Zmod.unsigned cbase + 144 * Z.of_nat npn <= 2 ^ 32 ->
    (forall m, (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel *
                LowerPipeline.mem_available stack_lo stack_hi *
                RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] Rdata0 *
                RexecKx tramp_pc jal_imm ret_addr Rx *
                (Separation.sep (Separation.sep (Scalars.scalar32 cur curp)
                  (Scalars.scalar32 (cur + bits.of_Z 32 4)%Zmod (N2W npn)))
                  (KArrs cbase qbase tdom tsrc tdst capn ctxs qs doms srcs dsts)))%sep m ->
       forall k, map.get m k <> None -> S_img k) ->
    (forall b' sf, KPostM p_funcs ret_addr stack_lo stack_hi (RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] Rdata0)
        (RexecKx tramp_pc jal_imm ret_addr Rx) cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn nen capn R b' ->
      getLog b' = getLog b ->
      ExitFinalA ret_addr (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) h1 b' sf -> Q sf) ->
(forall (b' : MetricRiscvMachine) (mR : mem32),       (0 < npn)%nat -> length ctxs = (36 * npn)%nat -> (W2N curp < npn)%nat ->       Zmod.unsigned cbase mod 4 = 0 -> Zmod.unsigned cbase + 144 * Z.of_nat npn <= 2 ^ 32 ->       CtxCfg npn ctxs -> @hw_okM 32 h1 -> Zmod.unsigned ret_addr mod 4 = 0 ->       KPostM p_funcs ret_addr stack_lo stack_hi (RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] Rdata0)         (RexecKx tramp_pc jal_imm ret_addr Rx) cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn nen capn (eq map.empty) b' ->       (forall sf, ExitFinalA ret_addr (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)))                     h1 (fullM mR b') sf -> Q sf) ->       processor.KernelCount.runsToN RTstep nx (extMP mR (mkMPrivMachine b' (of_hw h1) Machine)) Q) ->    processor.KernelCount.runsToN RTstep (Z.to_nat (KERNEL_COST_B capn) + nx) (mkMPrivMachine b (of_hw h1) Machine) Q.
  Proof.
    intros HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Hra Hra4 Hargs Hmok HCfg Hhw Hpmp Hmpp Hcbm Hcb Hdom HQk HXC.
    set (args := [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap]) in *.
    destruct b as [bm bmc]. destruct bm as [r0 p0 n0 m0 x0 l0 t0].
    unfold LowerPipeline.machine_ok in Hmok.
    cbn [getMem getXAddrs getPc getNextPc getRegs getMachine getMetrics RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs] in *.
    destruct Hmok as (Hmem & Hsub & Hal4 & Hnpc & Hinit & Hsp & V1 & V2).
    pose proof (proj1 (sep_comm _ _ _) (sep_eq_mem _ _ _ _ Hmem HM)) as HAP.
    pose proof (proj2 (sep_assoc _ _ _ _) HAP) as HABR.
    destruct HABR as (mK & mR & Hsplit & HAB & HRR).
    destruct (sep_to_eq _ _ _ HAB) as (mB & HBk & HAeq).
    assert (HM0 : (Separation.sep (Separation.sep (Separation.sep (Scalars.scalar32 cur curp)
        (Scalars.scalar32 (cur + bits.of_Z 32 4)%Zmod (N2W npn)))
        (KArrs cbase qbase tdom tsrc tdst capn ctxs qs doms srcs dsts)) (eq map.empty)) mB).
    { exists mB, map.empty. split; [apply map.split_empty_r; reflexivity|]. split; [exact HBk|reflexivity]. }
    set (b0 := mkMetricRiscvMachine (RiscvMachine.mkRiscvMachine r0 p0 n0 mK x0 l0 t0) bmc).
    assert (Hmok0 : LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs_kernel mB
                      (RdataK stack_hi args Rdata0) (RexecKx tramp_pc jal_imm ret_addr Rx) b0).
    { unfold LowerPipeline.machine_ok. unfold b0. cbn [getMem getXAddrs getPc getNextPc getRegs getMachine getMetrics RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs].
      refine (conj HAeq (conj Hsub (conj Hal4 (conj Hnpc (conj Hinit (conj Hsp _)))))).
      split.
      - intros k Hk. specialize (V1 k Hk). destruct Hsplit as [Hm _]. cbn [getMem getMachine RiscvMachine.getMem] in V1. rewrite Hm in V1.
        rewrite map.get_putmany_dec in V1. destruct (map.get mR k); [discriminate|]. exact V1.
      - exact V2. }
    assert (Hrun : processor.KernelCount.runsToN KernelCountRun.cstep (Z.to_nat (KERNEL_COST_B capn)) b0
                    (fun final => KPostM p_funcs ret_addr stack_lo stack_hi (RdataK stack_hi args Rdata0) (RexecKx tramp_pc jal_imm ret_addr Rx)
                       cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn nen capn (eq map.empty) final /\ getLog final = getLog b0)).
    { refine (kernel_trap_compiled_log_N p_funcs stack_hi ret_addr cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs
                doms srcs dsts npn nen capn (eq map.empty) mB stack_lo _ _ b0
                HM0 Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Hra Hra4 Hargs Hmok0). }
    assert (Hm' : m0 = map.putmany mR mK) by (destruct Hsplit as [Hm0 Hd]; rewrite Hm0; apply map.putmany_comm; exact Hd).
    assert (Hu0 : map.undef_on m0 isMMIOAddr) by exact V1.
    assert (HdomS : forall k, map.get mK k <> None -> S_img k) by exact (Hdom mK HAB).
    pose proof (Fr_of_split m0 mK mR Hsplit Hu0) as Hf.
    assert (HuR : map.undef_on mR isMMIOAddr).
    { intros k Hk. pose proof (Hu0 k Hk) as E. rewrite Hm', map.get_putmany_dec in E.
      destruct (map.get mK k) as [v|] eqn:EK; [rewrite map.get_empty in E; discriminate E | exact E]. }
    pose proof (KernelCountGate.RTN_embed_restricted h1 b0 mR Q
                  (fun final => KPostM p_funcs ret_addr stack_lo stack_hi (RdataK stack_hi args Rdata0) (RexecKx tramp_pc jal_imm ret_addr Rx)
                     cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn nen capn (eq map.empty) final /\ getLog final = getLog b0)
                  (Z.to_nat (KERNEL_COST_B capn)) nx Hpmp (proj2 Hhw) HdomS Hf Hrun) as H.
    assert (H2 : processor.KernelCount.runsToN RTstep (Z.to_nat (KERNEL_COST_B capn) + nx) (extMP mR (mkMPrivMachine b0 (of_hw h1) Machine)) Q).
    { apply H. intros b' (Hpb & Hlb) Hdb.
      refine (HXC b' mR Hnp Hl1 Hcur Hcbm Hcb HCfg Hhw Hra4 Hpb _).
      intros sf HE. refine (HQk (fullM mR b') sf _ _ HE).
      - refine (KPostM_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R b' mR Hpb HRR _ HuR).
        intros k Hk. exact (proj1 Hf k (Hdb k Hk)).
      - clear -Hlb. destruct b' as [ [? ? ? ? ? ? ?] ?]. exact Hlb. }
    rewrite Hm'. exact H2.
  Qed.

End RTEmbedQN.
