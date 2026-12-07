(** * A5.1 : le cycle du noyau en forme « introduction », avec une postcondition quelconque.

    [KRTEmbed] établit [RT t PostU] depuis l'état d'arrivée d'un trap : toute exécution revient sans faute en mode
    non-M.  Ici, la même chaîne (entrée, tremplin, noyau compilé sur la mémoire restreinte, sortie) porte une
    postcondition [Q] quelconque, à condition que [Q] tienne de tout état de retour décrit par la postcondition du
    noyau sur la machine complète ([KPostM]) et par les faits de sortie ([ExitFinalA]) : c'est ce qui permet de
    dire que l'état rendu par le noyau **dans l'exécution** est de nouveau un bon état ([KChain9]). *)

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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7 KTrapG.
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
Require Import processor.KernelPmpProc.
Require Import KRTEmbed.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

Section RTEmbedQ.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.

  (** La machine complète : la machine restreinte [b] et le cadre [mR]. *)
  Definition fullM (mR : mem32) (b : MetricRiscvMachine) : MetricRiscvMachine :=
    mkMetricRiscvMachine (extm mR (getMachine b)) (getMetrics b).

  Lemma sep_eq_ext (A : mem32 -> Prop) (m mH mR : mem32) :
    (A * eq mH)%sep m -> (forall k, map.get m k <> None -> map.get mR k = None) ->
    (A * eq (map.putmany mH mR))%sep (map.putmany mR m).
  Proof.
    intros (mA & mE & [Hm Hd] & HA & HE) Hdis. subst mH.
    exists mA, (map.putmany mE mR). split; [ |split; [exact HA|reflexivity] ].
    split.
    - apply map.map_ext. intros k. rewrite Hm. rewrite !map.get_putmany_dec.
      destruct (map.get mR k) as [r|] eqn:ER;
        destruct (map.get mE k) as [e|] eqn:EE; destruct (map.get mA k) as [a|] eqn:EA; try reflexivity.
      all: exfalso; assert (Hk : map.get m k <> None) by (rewrite Hm, map.get_putmany_dec, ?EE, ?EA; discriminate);
           rewrite (Hdis k Hk) in ER; discriminate ER.
    - intros k v1 v2 H1 H2. rewrite map.get_putmany_dec in H2.
      destruct (map.get mR k) as [r|] eqn:ER.
      + assert (Hk : map.get m k <> None) by (rewrite Hm, map.get_putmany_dec;
          destruct (map.get mE k); [discriminate | rewrite H1; discriminate]).
        rewrite (Hdis k Hk) in ER. discriminate ER.
      + exact (Hd k v1 v2 H1 H2).
  Qed.

  (** La postcondition du noyau compilé, vue de la machine complète. *)
  Lemma KPostM_ext p_funcs ret_addr stack_lo stack_hi Rdata Rexec
    (cur cbase qbase tdom tsrc tdst curp : word) (ctxs : list word) (qs : list (list word * list word))
    (doms srcs dsts : list word) (npn nen capn : nat) (R : mem32 -> Prop) (b' : MetricRiscvMachine) (mR : mem32) :
    KPostM p_funcs ret_addr stack_lo stack_hi Rdata Rexec cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts
      npn nen capn (eq map.empty) b' ->
    R mR -> (forall k, map.get (getMem b') k <> None -> map.get mR k = None) -> map.undef_on mR isMMIOAddr ->
    KPostM p_funcs ret_addr stack_lo stack_hi Rdata Rexec cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts
      npn nen capn R (fullM mR b').
  Proof.
    destruct b' as [ [r0 p0 n0 m0 x0 l0 t0] mc0].
    intros (mH' & nextctx & ctxs' & qs' & Ha & Hpc & Hsep & Hn & Ht & Hq & Hcap & Hag & Hmok) HR Hdis Hu.
    cbn [getMem getXAddrs getRegs getPc getNextPc getMachine getMetrics RiscvMachine.getMem RiscvMachine.getXAddrs
         RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs] in *.
    destruct Hmok as (Hmem & Hsub & Hal4 & Hnpc & Hinit & Hsp & V1 & V2).
    assert (HmH : forall k, map.get mH' k <> None -> map.get m0 k <> None).
    { intros k Hk. destruct Hmem as (mA & mE & [Hm _] & _ & <-). assert (Hm' : m0 = map.putmany mA mH') by exact Hm.
      rewrite Hm', map.get_putmany_dec. destruct (map.get mH' k); [discriminate | contradiction]. }
    exists (map.putmany mH' mR), nextctx, ctxs', qs'.
    refine (conj Ha (conj Hpc (conj _ (conj Hn (conj Ht (conj Hq (conj Hcap (conj Hag _)))))))).
    - destruct Hsep as (mX & mZ & [Hm Hd] & HX & <-).
      assert (HmX : mH' = mX).
      { rewrite Hm. apply map.map_ext. intros k. rewrite map.get_putmany_dec, map.get_empty. reflexivity. }
      rewrite HmX.
      exists mX, mR. split; [ |split; [exact HX | exact HR] ].
      split; [reflexivity|].
      intros k v1 v2 H1 H2.
      assert (Hk : map.get m0 k <> None).
      { apply HmH. rewrite HmX, H1. discriminate. }
      rewrite (Hdis k Hk) in H2. discriminate H2.
    - unfold LowerPipeline.machine_ok. cbn [fullM getMem getXAddrs getPc getNextPc getRegs getMachine extm
        RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
        RiscvMachine.withMem].
      refine (conj (sep_eq_ext _ _ _ _ Hmem Hdis) (conj Hsub (conj Hal4 (conj Hnpc (conj Hinit (conj Hsp _)))))).
      split; [ |exact V2].
      intros k Hk. change (map.get (map.putmany mR m0) k = None). rewrite map.get_putmany_dec, (Hu k Hk), map.get_empty. assert (E0 : map.get m0 k = None) by exact (eq_trans (V1 k Hk) (map.get_empty k)). rewrite E0. reflexivity.
  Qed.

  (** [exit_cont] avec une postcondition [Q] : il suffit qu'elle tienne de tout état de retour décrit par
      [ExitFinalA] sur la machine complète. *)
  Lemma exit_cont_Q p_funcs ret_addr stack_lo stack_hi (Rdata0 Rx : mem32 -> Prop) (args : list word) (tramp_pc : word) (jal_imm : Z)
    (cur cbase qbase tdom tsrc tdst curp : word) (ctxs : list word) (qs : list (list word * list word))
    (doms srcs dsts : list word) (npn nen capn : nat) (R : mem32 -> Prop) (b' : MetricRiscvMachine) (mR : mem32) (h1 : HW)
    (Q : MPrivMachine -> Prop) :
    (0 < npn)%nat -> length ctxs = (36 * npn)%nat -> (W2N curp < npn)%nat ->
    Zmod.unsigned cbase mod 4 = 0 -> Zmod.unsigned cbase + 144 * Z.of_nat npn <= 2 ^ 32 ->
    CtxCfg npn ctxs -> @hw_okM 32 h1 -> Zmod.unsigned ret_addr mod 4 = 0 ->
    KPostM p_funcs ret_addr stack_lo stack_hi (RdataK stack_hi args Rdata0) (RexecKx tramp_pc jal_imm ret_addr Rx)
      cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn nen capn R b' ->
    (forall sf, ExitFinalA ret_addr (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)))
                  h1 (fullM mR b') sf -> Q sf) ->
    RT (extMP mR (mkMPrivMachine b' (of_hw h1) Machine)) Q.
  Proof.
    destruct b' as [ [r0 p0 n0 m0 x0 l0 t0] mcb].
    set (b' := mkMetricRiscvMachine (RiscvMachine.mkRiscvMachine r0 p0 n0 m0 x0 l0 t0) mcb).
    intros Hnp Hl1 Hcur Hcbm Hcb HCfg Hhw Hra4 HK HQ.
    destruct (exit_ready_K p_funcs ret_addr stack_lo stack_hi Rdata0 args tramp_pc jal_imm Rx
                cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn nen capn R b' Hnp Hl1 HCfg HK)
      as (Hpc & Hnpc & Ha0 & Hcode & Hxa & (z128 & Hz128) & (z8 & Hz8) & (z0 & Hz0 & Hcfg0) & Hrd & Hsn).
    set (q := ((W2N curp + 1) mod npn)%nat) in *.
    assert (Hqlt : (q < npn)%nat) by (apply Nat.mod_upper_bound; lia).
    pose proof (ctx_unsigned cbase npn q Hqlt Hcb) as E.
    assert (Hca : Zmod.unsigned (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat q))) mod 4 = 0) by (rewrite E; Z.div_mod_to_equations; lia).
    assert (Hcr : Zmod.unsigned (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat q))) + 144 <= 2 ^ 32) by (rewrite E; lia).
    destruct (trap_exit_a0_RT (Hw := eq_refl) ret_addr (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat q))) (getRegs b') (map.putmany mR (getMem b')) (getXAddrs b') (getLog b') h1 z128 z8 z0
                Hca Hcr Ha0 (CodeAt_ext mR _ _ _ Hcode) Hxa (load_Z_ext mR _ _ _ _ Hz128) (load_Z_ext mR _ _ _ _ Hz8)
                (load_Z_ext mR _ _ _ _ Hz0) Hcfg0 (Snips_ext mR _ _ Hsn) Hra4
                (fun r Hr => match Hrd r Hr with ex_intro _ z Hz => ex_intro _ z (load_Z_ext mR _ _ _ _ Hz) end))
      as (regs' & h' & Hh' & Hsp & Hregs & Hinit & HRT).
    assert (Hnext : RTs (StRet regs' (map.putmany mR (getMem b')) (getXAddrs b') (getLog b') h') Q).
    { intros s' Hs'. apply RT_done. apply HQ.
      exists regs', h', z128, z8, z0.
      refine (conj Hs' (conj (load_Z_ext mR _ _ _ _ Hz128) (conj (load_Z_ext mR _ _ _ _ Hz8)
                (conj (load_Z_ext mR _ _ _ _ Hz0) (conj Hcfg0 (conj Hh' (conj Hsp (conj Hregs Hinit)))))))). }
    cbn [getMem getXAddrs getRegs getPc getNextPc getMachine getMetrics] in *.
    refine (HRT Q Hnext _ _).
    cbv [extMP]. cbn [mpbase mpcsrs mpmode getMachine getMetrics].
    split; [exact Hhw|]. exists (extm mR (RiscvMachine.mkRiscvMachine r0 p0 n0 m0 x0 l0 t0)), mcb. split; [reflexivity|].
    cbn in *. subst. repeat split; reflexivity.
  Qed.

  (** Le noyau compilé puis la sortie, depuis l'état d'entrée dans le noyau, pour la machine complète : le
      théorème du compilateur s'applique à la machine **restreinte** à l'empreinte du noyau ([RT_embed_restricted]). *)
  Lemma kernel_exit_RT_Q p_funcs stack_hi ret_addr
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
    RT (mkMPrivMachine b (of_hw h1) Machine) Q.
  Proof.
    intros HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Hra Hra4 Hargs Hmok HCfg Hhw Hpmp Hmpp Hcbm Hcb Hdom HQk.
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
    assert (Hrun : FlatToRiscvCommon.runsTo b0
                    (fun final => KPostM p_funcs ret_addr stack_lo stack_hi (RdataK stack_hi args Rdata0) (RexecKx tramp_pc jal_imm ret_addr Rx)
                       cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn nen capn (eq map.empty) final /\ getLog final = getLog b0)).
    { refine (kernel_trap_compiled_log p_funcs stack_hi ret_addr cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs
                doms srcs dsts npn nen capn (eq map.empty) mB stack_lo _ _ b0
                HM0 Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Hra Hra4 Hargs Hmok0). }
    assert (Hm' : m0 = map.putmany mR mK) by (destruct Hsplit as [Hm0 Hd]; rewrite Hm0; apply map.putmany_comm; exact Hd).
    assert (Hu0 : map.undef_on m0 isMMIOAddr) by exact V1.
    assert (HdomS : forall k, map.get mK k <> None -> S_img k) by exact (Hdom mK HAB).
    pose proof (Fr_of_split m0 mK mR Hsplit Hu0) as Hf.
    assert (HuR : map.undef_on mR isMMIOAddr).
    { intros k Hk. pose proof (Hu0 k Hk) as E. rewrite Hm', map.get_putmany_dec in E.
      destruct (map.get mK k) as [v|] eqn:EK; [rewrite map.get_empty in E; discriminate E | exact E]. }
    pose proof (RT_embed_restricted h1 b0 mR Q
                  (fun final => KPostM p_funcs ret_addr stack_lo stack_hi (RdataK stack_hi args Rdata0) (RexecKx tramp_pc jal_imm ret_addr Rx)
                     cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn nen capn (eq map.empty) final /\ getLog final = getLog b0)
                  Hpmp (proj2 Hhw) HdomS Hf Hrun) as H.
    assert (H2 : RT (extMP mR (mkMPrivMachine b0 (of_hw h1) Machine)) Q).
    { apply H. intros b' (Hpb & Hlb) Hdb.
      refine (exit_cont_Q p_funcs ret_addr stack_lo stack_hi Rdata0 Rx args tramp_pc jal_imm cur cbase qbase tdom tsrc tdst curp
               ctxs qs doms srcs dsts npn nen capn (eq map.empty) b' mR h1 Q Hnp Hl1 Hcur Hcbm Hcb HCfg Hhw Hra4 Hpb _).
      intros sf HE. refine (HQk (fullM mR b') sf _ _ HE).
      - refine (KPostM_ext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ R b' mR Hpb HRR _ HuR).
        intros k Hk. exact (proj1 Hf k (Hdb k Hk)).
      - clear -Hlb. destruct b' as [ [? ? ? ? ? ? ?] ?]. exact Hlb. }
    rewrite Hm'. exact H2.
  Qed.

  (** Le tremplin, le noyau compilé et la sortie : pendant de [KChain.tramp_kernel_exit] en forme « introduction ». *)
  Lemma tramp_kernel_exit_RT_Q p_funcs stack_hi ret_addr
    (cur cbase qbase tdom tsrc tdst ne cap curp : word) (ctxs : list word)
    (qs : list (list word * list word)) (doms srcs dsts : list word) (npn nen capn : nat)
    (R : mem32 -> Prop) (mH : mem32) stack_lo (Rdata0 Rx : mem32 -> Prop) (b0 : MetricRiscvMachine) (h1 : HW)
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
    getPc b0 = tramp_pc ->
    Utility.add (adv tramp_pc 9) (ZToReg jal_imm) = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) ->
    Utility.remu (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) (ZToReg 4) = ZToReg 0 ->
    Zmod.unsigned (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) mod 4 = 0 ->
    map.get (getRegs b0) RegisterNames.ra = Some ret_addr ->
    Zmod.unsigned ret_addr mod 4 = 0 ->
    Zmod.unsigned stack_hi mod 4 = 0 -> Zmod.unsigned stack_hi + 144 <= 2 ^ 32 ->
    LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs_kernel mH
      (RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] Rdata0)
      (RexecKx tramp_pc jal_imm ret_addr Rx) b0 ->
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
      getLog b' = getLog b0 ->
      ExitFinalA ret_addr (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) (hclr h1) b' sf -> Q sf) ->
    RT (mkMPrivMachine b0 (of_hw h1) Machine) Q.
  Proof.
    intros HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
      Hpc0 Hjal Halr Halu Hra Hra4 Hca4 Hcr4 Hmok HCfg Hhw Hpmp Hmpp Hcbm Hcb Hdom HQk.
    set (args := [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap]) in *.
    pose proof Hmok as Hmok_full.
    unfold LowerPipeline.machine_ok in Hmok.
    destruct Hmok as (Hmem & Hsub & Hal4 & Hnpc & Hinit & Hsp & Hvalid).
    assert (Hcode_t: CodeAt (getMem b0) tramp_pc (tramp_prog jal_imm)).
    { eapply program_CodeAt; [apply no_inv_tramp|]. unfold RexecKx, RexecK in Hmem. ecancel_assumption. }
    assert (Hxa_t: XAt (getXAddrs b0) tramp_pc 10).
    { change 10%nat with (length (tramp_prog jal_imm)).
      refine (program_XAt (tramp_prog jal_imm) tramp_pc _ _).
      eapply footpr.footpr_sep_subset_l. eapply footpr.footpr_sep_subset_l. eapply footpr.footpr_sep_subset_r. exact Hsub. }
    assert (Hlds: forall p, In p tramp_loads -> exists z, Memory.load_Z (getMem b0) (slot stack_hi (snd p)) 4 = Some z).
    { intros p Hp. cbv [tramp_loads] in Hp. apply in_map_iff in Hp as [ i [ <- Hi ] ]. apply in_seq in Hi.
      cbn [snd]. eexists. eapply (args_load stack_hi args i); [cbn; lia|].
      unfold RdataK in Hmem. ecancel_assumption. }
    assert (Hsp2: getReg (getRegs b0) 2 = stack_hi).
    { assert (Hsp': map.get (getRegs b0) 2 = Some stack_hi) by exact Hsp. unfold getReg. rewrite Hsp'. reflexivity. }
    destruct (tramp_RT (Hw := eq_refl) tramp_pc stack_hi (getRegs b0) (getMem b0) (getXAddrs b0) (getLog b0) h1 jal_imm
                Hhw Hca4 Hcr4 Hsp2 Hlds Hcode_t Hxa_t ltac:(rewrite Hjal; exact Halr))
      as ((Hsp1 & Hval1 & Hoth1 & Hset1 & Hmapoth1) & HT).
    set (regs1 := loads_regs stack_hi tramp_loads (getRegs b0) (getMem b0)) in *.
    destruct b0 as [ m0 mc0 ].
    refine (HT Q _ (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h1) Machine) _).
    2: { cbn [getMem getXAddrs getRegs getPc getNextPc getMachine getMetrics] in *.
         split; [exact Hhw|]. exists m0, mc0. split; [reflexivity|].
         refine (conj Hpc0 (conj (eq_trans Hnpc (f_equal (fun x => Zmod.add x (bits.of_Z 32 4)) Hpc0)) (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))). }
    intros s1 HQ. destruct HQ as (Hok1 & m1 & mc1 & -> & Hpc1 & Hnp1 & Hr1 & Hm1 & Hx1 & Hlg1).
    cbn [getMem getXAddrs getRegs getPc getNextPc getMachine getMetrics] in *.
    assert (Hpcb1: getPc (mkMetricRiscvMachine m1 mc1) = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel))
      by (exact (eq_trans Hpc1 Hjal)).
    assert (Hargsmem: forall i, (i < 8)%nat ->
      Memory.load_Z m0.(RiscvMachine.getMem) (slot stack_hi (4 * Z.of_nat i)) 4
      = Some (Zmod.unsigned (nth i args (bits.of_Z 32 0)))).
    { intros i Hi. eapply (args_load stack_hi args i); [cbn; lia|]. unfold RdataK in Hmem. ecancel_assumption. }
    assert (Hget: forall i, (i < 8)%nat -> map.get regs1 (10 + Z.of_nat i) = Some (nth i args (bits.of_Z 32 0))).
    { intros i Hi.
      rewrite (Hset1 (10 + Z.of_nat i) (Zmod.unsigned (nth i args (bits.of_Z 32 0))) i Hi eq_refl (Hargsmem i Hi)).
      f_equal. apply Zmod.unsigned_inj.
      rewrite (unsigned_int32ToReg (Hw := eq_refl)); [reflexivity|].
      pose proof (bits.unsigned_range (nth i args (bits.of_Z 32 0)) ltac:(lia)) as Hr. exact Hr. }
    assert (Hargs1: LowerPipeline.arg_regs_contain regs1 [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap]).
    { unfold LowerPipeline.arg_regs_contain.
      assert (Hall: reg_class.all reg_class.arg = [10; 11; 12; 13; 14; 15; 16; 17]) by (vm_compute; reflexivity).
      rewrite Hall. cbn [Datatypes.length firstn]. unfold map.getmany_of_list. cbn [List.map].
      assert (g0: map.get regs1 10 = Some cur) by exact (Hget 0%nat ltac:(lia)).
      assert (g1: map.get regs1 11 = Some cbase) by exact (Hget 1%nat ltac:(lia)).
      assert (g2: map.get regs1 12 = Some qbase) by exact (Hget 2%nat ltac:(lia)).
      assert (g3: map.get regs1 13 = Some tdom) by exact (Hget 3%nat ltac:(lia)).
      assert (g4: map.get regs1 14 = Some tsrc) by exact (Hget 4%nat ltac:(lia)).
      assert (g5: map.get regs1 15 = Some tdst) by exact (Hget 5%nat ltac:(lia)).
      assert (g6: map.get regs1 16 = Some ne) by exact (Hget 6%nat ltac:(lia)).
      assert (g7: map.get regs1 17 = Some cap) by exact (Hget 7%nat ltac:(lia)).
      rewrite g0, g1, g2, g3, g4, g5, g6, g7.
      reflexivity. }
    assert (Hra1: map.get regs1 RegisterNames.ra = Some ret_addr).
    { rewrite (Hmapoth1 RegisterNames.ra ltac:(left; vm_compute; reflexivity)). exact Hra. }
    assert (Hsp1': map.get regs1 RegisterNames.sp = Some stack_hi).
    { rewrite (Hmapoth1 RegisterNames.sp ltac:(left; vm_compute; reflexivity)). exact Hsp. }
    assert (Hinit1: regs_initialized.regs_initialized regs1).
    { intros r Hr.
      destruct (Z_lt_dec r 10) as [Hlt|Hge].
      - rewrite (Hmapoth1 r (or_introl Hlt)). exact (Hinit r Hr).
      - destruct (Z_lt_dec r 18) as [Hlt2|Hge2].
        + assert (Hi8: (Z.to_nat (r - 10) < 8)%nat) by lia.
          pose proof (Hget (Z.to_nat (r - 10)) Hi8) as G.
          replace (10 + Z.of_nat (Z.to_nat (r - 10))) with r in G by lia.
          eexists. exact G.
        + rewrite (Hmapoth1 r (or_intror (ltac:(lia) : 18 <= r))). exact (Hinit r Hr). }
    assert (Hmok1: LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs_kernel mH
                     (RdataK stack_hi args Rdata0) (RexecKx tramp_pc jal_imm ret_addr Rx) (mkMetricRiscvMachine m1 mc1)).
    { unfold LowerPipeline.machine_ok.
      replace (getMem (mkMetricRiscvMachine m1 mc1)) with m0.(RiscvMachine.getMem) by (symmetry; exact Hm1).
      replace (getXAddrs (mkMetricRiscvMachine m1 mc1)) with m0.(RiscvMachine.getXAddrs) by (symmetry; exact Hx1).
      refine (conj Hmem (conj Hsub (conj _ (conj _ (conj _ (conj _ _)))))).
      - rewrite Hpcb1. exact Halu.
      - change (getNextPc m1 = Zmod.add (getPc m1) (bits.of_Z 32 4)). rewrite Hnp1, Hpc1. reflexivity.
      - replace (getRegs (mkMetricRiscvMachine m1 mc1)) with regs1 by (symmetry; exact Hr1). exact Hinit1.
      - replace (getRegs (mkMetricRiscvMachine m1 mc1)) with regs1 by (symmetry; exact Hr1). exact Hsp1'.
      - destruct Hvalid as [V1 V2]. split.
        + replace (getMem (mkMetricRiscvMachine m1 mc1)) with m0.(RiscvMachine.getMem) by (symmetry; exact Hm1). exact V1.
        + replace (getXAddrs (mkMetricRiscvMachine m1 mc1)) with m0.(RiscvMachine.getXAddrs) by (symmetry; exact Hx1). exact V2. }
    refine (kernel_exit_RT_Q p_funcs stack_hi ret_addr cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs
              doms srcs dsts npn nen capn R mH stack_lo Rdata0 Rx (mkMetricRiscvMachine m1 mc1) (hclr h1) tramp_pc jal_imm Q
              HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpcb1 _ Hra4 _ Hmok1 HCfg (hw_okM_hclr (Hw := eq_refl) h1 Hhw) (PmpAny_hclr h1 Hpmp) (eq_trans (mpp_hclr h1) Hmpp) Hcbm Hcb Hdom
              (fun b' sf HK HL HE => HQk b' sf HK (eq_trans HL Hlg1) HE)).
    - replace (getRegs (mkMetricRiscvMachine m1 mc1)) with regs1 by (symmetry; exact Hr1). exact Hra1.
    - replace (getRegs (mkMetricRiscvMachine m1 mc1)) with regs1 by (symmetry; exact Hr1). exact Hargs1.
  Unshelve. all: try reflexivity.
  Qed.

  (** L'entrée du trap, le tremplin, le noyau et la sortie : pendant de [KChain2.trap_cycle] en forme « introduction ». *)
  Theorem trap_cycle_RT_Q :
    forall p_funcs stack_hi,
    forall (cur cbase qbase tdom tsrc tdst ne cap curp : word) (ctxs : list word)
           (qs : list (list word * list word)) (doms srcs dsts : list word) (npn nen capn : nat)
           (R : mem32 -> Prop) (mH : mem32) stack_lo (Rdata00 : mem32 -> Prop) (b_in : MetricRiscvMachine) (h0 : HW)
           (entry : word) (ie it : Z) (Q : MPrivMachine -> Prop),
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
      getPc b_in = entry ->
      ZToReg (h_mscratch h0) = ctx_of cbase (W2N curp) ->
      nth (36 * W2N curp + 35) ctxs (bits.of_Z 32 0) = stack_hi ->
      Zmod.unsigned entry mod 4 = 0 -> Zmod.unsigned entry + 4 * 42 < 2 ^ 32 ->
      (Zmod.unsigned (ctx_of cbase (W2N curp)) + 144 <= Zmod.unsigned entry \/
       Zmod.unsigned entry + 168 <= Zmod.unsigned (ctx_of cbase (W2N curp))) ->
      Utility.remu (tramp_of entry ie) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (tramp_of entry ie) mod 4 = 0 ->
      Utility.add (adv (tramp_of entry ie) 9) (ZToReg it) = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) ->
      Utility.remu (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) mod 4 = 0 ->
      Zmod.unsigned (ret_of entry) mod 4 = 0 ->
      Zmod.unsigned stack_hi mod 4 = 0 -> Zmod.unsigned stack_hi + 144 <= 2 ^ 32 ->
      machine_ok_in p_funcs stack_lo stack_hi instrs_kernel mH
        (RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] Rdata00)
        (RexE entry ie it) b_in ->
      (forall b, footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                                  (RexE entry ie it)) b ->
         forall o, zone_p o -> forall i, (i < 4)%nat ->
           b <> Zmod.add (slot (ctx_of cbase (W2N curp)) o) (bits.of_Z 32 (Z.of_nat i))) ->
      CtxCfg npn ctxs -> @hw_okM 32 h0 -> PmpAny h0 -> h_mpp h0 = 0 ->
      Zmod.unsigned cbase mod 4 = 0 -> Zmod.unsigned cbase + 144 * Z.of_nat npn <= 2 ^ 32 ->
      (forall ctxs', length ctxs' = length ctxs -> forall m,
         (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel *
          LowerPipeline.mem_available stack_lo stack_hi *
          RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] Rdata00 *
          RexecKx (tramp_of entry ie) it (ret_of entry) (compiler.SeparationLogic.program RV32IM entry (entry_prog ie) * RuserCode)%sep *
          (Separation.sep (Separation.sep (Scalars.scalar32 cur curp)
            (Scalars.scalar32 (cur + bits.of_Z 32 4)%Zmod (N2W npn)))
            (KArrs cbase qbase tdom tsrc tdst capn ctxs' qs doms srcs dsts)))%sep m ->
         forall k, map.get m k <> None -> S_img k) ->
      (forall b' sf, KPostM p_funcs (ret_of entry) stack_lo stack_hi (RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] Rdata00)
          (RexecKx (tramp_of entry ie) it (ret_of entry) (compiler.SeparationLogic.program RV32IM entry (entry_prog ie) * RuserCode)%sep)
          cur cbase qbase tdom tsrc tdst curp (entry_ctxs (W2N curp) (getRegs b_in) h0 ctxs) qs doms srcs dsts npn nen capn R b' ->
        getLog b' = getLog b_in ->
        ExitFinalA (ret_of entry) (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) (hclr (hs_mscratch h0 0)) b' sf -> Q sf) ->
      RT (mkMPrivMachine b_in (of_hw h0) Machine) Q.
  Proof.
    intros p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
      R mH stack_lo Rdata00 b_in h0 entry ie it Q HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
      Hpc_in Hmscr Hksp Hea Her Hdisj Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4 Hmok Hcodefar HCfg Hhw Hpmp0 Hmpp0 Hcbm Hcb HdomS HQt.
    destruct b_in as [ m0 mc0 ].
    unfold machine_ok_in in Hmok.
    destruct Hmok as (Hmem & Hsub & Hal4 & Hnpc & Hinit & Hvalid).
    set (p := W2N curp) in *.
    set (ctx := ctx_of cbase p) in *.
    set (args := [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap]) in *.
    pose proof (sep_eq_mem _ _ _ _ Hmem HM) as HP0.
    eassert (Harr: (array scalar32 (bits.of_Z 32 4) cbase ctxs * ?[R1])%sep (getMem (mkMetricRiscvMachine m0 mc0))).
    { unfold KArrs in HP0. ecancel_assumption. }
    assert (Hctxu: Zmod.unsigned ctx = Zmod.unsigned cbase + 144 * Z.of_nat p).
    { exact (ctx_unsigned cbase npn p Hcur Hcb). }
    assert (Hca': Zmod.unsigned ctx mod 4 = 0) by (rewrite Hctxu; Z.div_mod_to_equations; lia).
    assert (Hcr': Zmod.unsigned ctx + 144 <= 2 ^ 32) by (rewrite Hctxu; lia).
    assert (Hrd: forall o, zone_p o -> exists z, Memory.load_Z (getMem (mkMetricRiscvMachine m0 mc0)) (slot ctx o) 4 = Some z).
    { intros o (Ho1 & Ho2).
      assert (Hk: o = 4 * Z.of_nat (Z.to_nat (o / 4))) by (rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia).
      rewrite Hk. eexists. eapply (ctx_load_val cbase ctxs p (Z.to_nat (o / 4)) _); [|exact Harr].
      rewrite Hl1. assert (o / 4 < 36) by (Z.div_mod_to_equations; lia). lia. }
    assert (Hcode_e: CodeAt (getMem (mkMetricRiscvMachine m0 mc0)) entry (entry_prog ie)).
    { eapply program_CodeAt; [apply no_inv_entry|]. unfold RexE, RexecKx, RexecK in Hmem. ecancel_assumption. }
    assert (Hxa_e : XAt (getXAddrs (mkMetricRiscvMachine m0 mc0)) entry 42).
    { assert (Hlen : length (entry_prog ie) = 42%nat) by reflexivity.
      rewrite <- Hlen. apply program_XAt.
      pose proof (footpr.footpr_sep_subset_r _ _ _ Hsub) as H1. unfold RexE, RexecKx in H1.
      pose proof (footpr.footpr_sep_subset_r _ _ _ H1) as H2.
      exact (footpr.footpr_sep_subset_l _ _ _ H2). }
    assert (Hksp_val: Memory.load_Z (getMem (mkMetricRiscvMachine m0 mc0)) (slot ctx 140) 4 = Some (Zmod.unsigned stack_hi)).
    { rewrite <- Hksp. exact (ctx_load_val cbase ctxs p 35 _ _ ltac:(rewrite Hl1; lia) Harr). }
    destruct (trap_entry_RT (Hw := eq_refl) entry ctx ie (getRegs (mkMetricRiscvMachine m0 mc0))
                  (getMem (mkMetricRiscvMachine m0 mc0)) (getXAddrs (mkMetricRiscvMachine m0 mc0)) (getLog (mkMetricRiscvMachine m0 mc0)) h0
                  Hea Her Hmscr Hca' Hcr' Hdisj Hcode_e Hxa_e Hrd Hrem_t)
      as (regs' & mem' & xa' & h' & ksp & (Hh' & Hksp' & Hra1 & Hsp1 & Hr5 & Hoth & Hsaves & Hl8 & Hl128
                    & Hl132 & Hl136 & Hunch & Hmeq & Hxeq & Hmapoth & Hmap1 & Hmap2 & Hmap5) & HT).
    assert (Hkspw: ksp = Zmod.unsigned stack_hi) by congruence.
    refine (HT Q _ (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) Machine) _).
    2: { split; [exact Hhw|]. exists m0, mc0. split; [reflexivity|].
         exact (conj Hpc_in (conj (eq_trans Hnpc (f_equal (fun x => Zmod.add x (bits.of_Z 32 4)) Hpc_in))
                  (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))))). }
    intros s1 HQ. destruct HQ as (Hok1 & m1 & mc1 & -> & Hpc1 & Hnp1 & Hr1 & Hm1 & Hx1 & Hlg1).
    subst h'.
    set (regs0 := getRegs (mkMetricRiscvMachine m0 mc0)) in *.
    assert (Hmeq': mem' = stw ctx 136 (ZToReg (h_mtval h0)) (stw ctx 132 (ZToReg (h_mcause h0))
                    (stw ctx 128 (ZToReg (h_mepc h0)) (stw ctx 8 (getReg regs0 2)
                      (saves_mem ctx regs0 save_list (getMem (mkMetricRiscvMachine m0 mc0))))))).
    { rewrite Hmeq. do 4 f_equal. apply saves_mem_congr. intros ro Hro. cbv [save_list] in Hro.
      apply in_map_iff in Hro as [ r [ <- Hr ] ]. cbn [fst]. apply getReg_setReg_diff.
      intros E. subst r. exact (not_in_save_regs_2 Hr). }
    eassert (Hall: (array scalar32 (bits.of_Z 32 4) cbase (entry_ctxs p regs0 h0 ctxs) * ?[R2])%sep mem').
    { eapply entry_mem_array; [rewrite Hl1; lia|exact Harr|exact Hmeq']. }
    assert (HAP': (Separation.sep
        (Separation.sep (Separation.sep (Separation.sep
           (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
           (LowerPipeline.mem_available stack_lo stack_hi))
           (RdataK stack_hi args Rdata00))
           (RexE entry ie it))
        (Separation.sep (Separation.sep (Separation.sep (Scalars.scalar32 cur curp)
           (Scalars.scalar32 (cur + bits.of_Z 32 4)%Zmod (N2W npn)))
           (KArrs cbase qbase tdom tsrc tdst capn (entry_ctxs p regs0 h0 ctxs) qs doms srcs dsts)) R)) mem').
    { unfold KArrs in *. ecancel_assumption. }
    destruct (sep_to_eq _ _ _ HAP') as (mH' & HP' & Hmem').
    (* l'état d'arrivée au tremplin *)
    assert (Hpcb1: getPc (mkMetricRiscvMachine m1 mc1) = tramp_of entry ie) by exact Hpc1.
    assert (Hxsub: forall b, In b xa' -> In b (getXAddrs (mkMetricRiscvMachine m0 mc0))).
    { intros b Hb. rewrite Hxeq in Hb.
      apply (inv_sub (width := 32)) in Hb. apply (inv_sub (width := 32)) in Hb. apply (inv_sub (width := 32)) in Hb. apply (inv_sub (width := 32)) in Hb.
      exact (saves_xa_sub _ _ _ _ Hb). }
    assert (Hzs: forall ro, In ro save_list -> zone_p (snd ro)).
    { intros ro Hro. cbv [save_list] in Hro. apply in_map_iff in Hro as [ r [ <- Hr ] ]. cbn [snd].
      pose proof (save_regs_range (width := 32) r Hr) as Rg.
      split; [split; lia|rewrite Z.mul_comm; apply Z.mod_mul; lia]. }
    assert (Hz8: zone_p 8) by (split; [split; lia|reflexivity]).
    assert (Hz128: zone_p 128) by (split; [split; lia|reflexivity]).
    assert (Hz132: zone_p 132) by (split; [split; lia|reflexivity]).
    assert (Hz136: zone_p 136) by (split; [split; lia|reflexivity]).
    assert (Hsub': PropSet.subset (footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                       (RexE entry ie it))) (PropSet.of_list xa')).
    { intros b Hb. pose proof (Hsub b Hb) as Hb0. rewrite Hxeq.
      apply (inv_keep (Hw := eq_refl)); [|intros i Hi; exact (Hcodefar b Hb 136 Hz136 i Hi)].
      apply (inv_keep (Hw := eq_refl)); [|intros i Hi; exact (Hcodefar b Hb 132 Hz132 i Hi)].
      apply (inv_keep (Hw := eq_refl)); [|intros i Hi; exact (Hcodefar b Hb 128 Hz128 i Hi)].
      apply (inv_keep (Hw := eq_refl)); [|intros i Hi; exact (Hcodefar b Hb 8 Hz8 i Hi)].
      apply saves_xa_keep; [exact Hb0|]. intros ro Hro i Hi. exact (Hcodefar b Hb _ (Hzs ro Hro) i Hi). }
    assert (Hinit1: regs_initialized.regs_initialized (getRegs (mkMetricRiscvMachine m1 mc1))).
    { replace (getRegs (mkMetricRiscvMachine m1 mc1)) with regs' by (symmetry; exact Hr1).
      intros r Hr.
      destruct (Z.eq_dec r 1) as [->|N1]; [eexists; exact Hmap1|].
      destruct (Z.eq_dec r 2) as [->|N2]; [eexists; exact Hmap2|].
      destruct (Z.eq_dec r 5) as [->|N5]; [exact Hmap5|].
      rewrite (Hmapoth r N1 N2 N5). exact (Hinit r Hr). }
    assert (Hsp': map.get (getRegs (mkMetricRiscvMachine m1 mc1)) RegisterNames.sp = Some stack_hi).
    { replace (getRegs (mkMetricRiscvMachine m1 mc1)) with regs' by (symmetry; exact Hr1).
      change (map.get regs' 2 = Some stack_hi). rewrite Hmap2, Hkspw. f_equal.
      apply Zmod.unsigned_inj. rewrite (unsigned_int32ToReg (Hw := eq_refl)); [reflexivity|].
      exact (bits.unsigned_range stack_hi ltac:(lia)). }
    (* [valid_machine] : le domaine de la mémoire est inchangé, les xaddrs ne font que diminuer *)
    assert (Hdom: map.same_domain (getMem (mkMetricRiscvMachine m0 mc0)) mem').
    { assert (Q0: Qzone ctx (getMem (mkMetricRiscvMachine m0 mc0))) by exact Hrd.
      destruct (saves_mem_dom ctx regs0 save_list _ Q0 Hzs) as [D1 Q1].
      destruct (stw_Qzone ctx 8 (getReg regs0 2) _ Q1 Hz8) as [D2 Q2].
      destruct (stw_Qzone ctx 128 (ZToReg (h_mepc h0)) _ Q2 Hz128) as [D3 Q3].
      destruct (stw_Qzone ctx 132 (ZToReg (h_mcause h0)) _ Q3 Hz132) as [D4 Q4].
      destruct (stw_Qzone ctx 136 (ZToReg (h_mtval h0)) _ Q4 Hz136) as [D5 Q5].
      rewrite Hmeq'.
      exact (same_domain_trans _ _ _ D1 (same_domain_trans _ _ _ D2 (same_domain_trans _ _ _ D3
               (same_domain_trans _ _ _ D4 D5)))). }
    assert (Hvalid1: Primitives.valid_machine (mkMetricRiscvMachine m1 mc1)).
    { destruct Hvalid as [V1 V2]. split.
      - replace (getMem (mkMetricRiscvMachine m1 mc1)) with mem' by (symmetry; exact Hm1).
        exact (same_domain_undef _ _ _ Hdom V1).
      - replace (getXAddrs (mkMetricRiscvMachine m1 mc1)) with xa' by (symmetry; exact Hx1).
        intros b. destruct (V2 b) as [N|N]; [left; intro Hin; apply N; exact (Hxsub b Hin)|right; exact N]. }
    assert (Hmok_t: LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs_kernel mH'
                      (RdataK stack_hi args Rdata00)
                      (RexE entry ie it) (mkMetricRiscvMachine m1 mc1)).
    { unfold LowerPipeline.machine_ok.
      replace (getMem (mkMetricRiscvMachine m1 mc1)) with mem' by (symmetry; exact Hm1).
      replace (getXAddrs (mkMetricRiscvMachine m1 mc1)) with xa' by (symmetry; exact Hx1).
      refine (conj Hmem' (conj Hsub' (conj _ (conj _ (conj Hinit1 (conj Hsp' Hvalid1)))))).
      - rewrite Hpcb1. exact Hal_t.
      - change (getNextPc m1 = Zmod.add (getPc m1) (bits.of_Z 32 4)). rewrite Hnp1, Hpc1. reflexivity. }
    assert (Hl1': length (entry_ctxs p regs0 h0 ctxs) = (36 * npn)%nat).
    { rewrite length_entry_ctxs by (rewrite Hl1; lia). exact Hl1. }
    assert (Hhw': @hw_okM 32 (hs_mscratch h0 0)).
    { split; [exact (hw_ok_hs_mscratch h0 0 (proj1 Hhw) ltac:(split; [lia|reflexivity])) | exact (proj2 Hhw)]. }
    assert (Hra': map.get (getRegs (mkMetricRiscvMachine m1 mc1)) RegisterNames.ra = Some (ret_of entry)).
    { replace (getRegs (mkMetricRiscvMachine m1 mc1)) with regs' by (symmetry; exact Hr1). exact Hmap1. }
    assert (Hpmp' : PmpAny (hs_mscratch h0 0)) by exact (PmpAny_eq _ _ eq_refl eq_refl eq_refl eq_refl eq_refl Hpmp0).
    assert (HCfg' : CtxCfg npn (entry_ctxs p regs0 h0 ctxs)).
    { intros q Hq. rewrite (nth_entry_ctxs_zero p regs0 h0 ctxs npn q Hcur Hq Hl1). exact (HCfg q Hq). }
    assert (Hmpp' : h_mpp (hs_mscratch h0 0) = 0) by (cbv [hs_mscratch]; cbn [h_mpp]; exact Hmpp0).
    exact (tramp_kernel_exit_RT_Q p_funcs stack_hi (ret_of entry) cur cbase qbase tdom tsrc tdst ne cap curp
             (entry_ctxs p regs0 h0 ctxs) qs doms srcs dsts npn nen capn R mH' stack_lo
             Rdata00 (compiler.SeparationLogic.program RV32IM entry (entry_prog ie) * RuserCode)%sep
             (mkMetricRiscvMachine m1 mc1) (hs_mscratch h0 0) (tramp_of entry ie) it Q
             HP' Hne Hcap Hnp Hl1' Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpcb1 Hjal Halr Halu Hra' Hra4 Hca4 Hcr4
             Hmok_t HCfg' Hhw' Hpmp' Hmpp' Hcbm Hcb (HdomS (entry_ctxs p regs0 h0 ctxs) (eq_trans Hl1' (eq_sym Hl1)))
             (fun b' sf HK HL HE => HQt b' sf HK (eq_trans HL Hlg1) HE)).
  Unshelve. all: try reflexivity.
  Qed.

  Lemma leaf_safe_Q :
    forall p_funcs stack_hi,
    forall (cur cbase qbase tdom tsrc tdst ne cap curp : word) (ctxs : list word)
           (qs : list (list word * list word)) (doms srcs dsts : list word) (npn nen capn : nat)
           (R : mem32 -> Prop) stack_lo (Rdata00 : mem32 -> Prop)
           (m0 : RiscvMachine.RiscvMachine) (mc0 : Platform.MetricLogging.MetricLog) (h0 : HW)
           (entry : word) (ie it : Z) (sl t : MPrivMachine) (Q : MPrivMachine -> Prop),
      ne = N2W nen -> cap = N2W capn ->
      (0 < npn)%nat -> length ctxs = (36 * npn)%nat -> length qs = nen ->
      length doms = npn -> length srcs = nen -> length dsts = nen ->
      (W2N curp < npn)%nat ->
      (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = capn)%nat) ->
      Z.of_nat (npn + nen + capn)%nat < 2 ^ 20 ->
      req_stack_size_kernel <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / SeparationLogic.bytes_per_word ->
      Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod SeparationLogic.bytes_per_word = 0 ->
      CtxCfg npn ctxs ->
      @hw_okM 32 h0 ->
      entry = trap_target h0 ->
      ZToReg (h_mscratch h0) = ctx_of cbase (W2N curp) ->
      nth (36 * W2N curp + 35) ctxs (bits.of_Z 32 0) = stack_hi ->
      Zmod.unsigned entry mod 4 = 0 -> Zmod.unsigned entry + 4 * 42 < 2 ^ 32 ->
      (Zmod.unsigned (ctx_of cbase (W2N curp)) + 144 <= Zmod.unsigned entry \/
       Zmod.unsigned entry + 168 <= Zmod.unsigned (ctx_of cbase (W2N curp))) ->
      Utility.remu (tramp_of entry ie) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (tramp_of entry ie) mod 4 = 0 ->
      Utility.add (adv (tramp_of entry ie) 9) (ZToReg it) = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) ->
      Utility.remu (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) mod 4 = 0 ->
      Zmod.unsigned (ret_of entry) mod 4 = 0 ->
      Zmod.unsigned stack_hi mod 4 = 0 -> Zmod.unsigned stack_hi + 144 <= 2 ^ 32 ->
      (forall b, footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                                  (RexE entry ie it)) b ->
         forall o, zone_p o -> forall i, (i < 4)%nat ->
           b <> Zmod.add (slot (ctx_of cbase (W2N curp)) o) (bits.of_Z 32 (Z.of_nat i))) ->
      Zmod.unsigned cbase mod 4 = 0 -> Zmod.unsigned cbase + 144 * Z.of_nat npn <= 2 ^ 32 ->
      (* l'état initial *)
      (Separation.sep (Fk p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
                         cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn) R)
        (RiscvMachine.getMem m0) ->
      PropSet.subset (footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                                       (RexE entry ie it)))
                     (PropSet.of_list (RiscvMachine.getXAddrs m0)) ->
      regs_initialized.regs_initialized (RiscvMachine.getRegs m0) ->
      ValidB m0 ->
      (* l'état de la feuille *)
      PC (Kset p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
            cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn)
         (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
      TrapStateG h0 sl t -> PmpAny h0 ->
      (forall ctxs', length ctxs' = length ctxs -> forall m,
         (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel *
          LowerPipeline.mem_available stack_lo stack_hi *
          RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] Rdata00 *
          RexecKx (tramp_of entry ie) it (ret_of entry) (compiler.SeparationLogic.program RV32IM entry (entry_prog ie) * RuserCode)%sep *
          (Separation.sep (Separation.sep (Scalars.scalar32 cur curp)
            (Scalars.scalar32 (cur + bits.of_Z 32 4)%Zmod (N2W npn)))
            (KArrs cbase qbase tdom tsrc tdst capn ctxs' qs doms srcs dsts)))%sep m ->
         forall k, map.get m k <> None -> S_img k) ->
      (forall b_in h' mQ, t = mkMPrivMachine b_in (of_hw h') Machine ->
         (forall x, map.get mQ x <> None -> map.get mQ x = map.get (getMem b_in) x) ->
         (forall x, ~ footprint_overapprox (Fk p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
                         cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn) x ->
                    map.get (getMem b_in) x <> None -> map.get mQ x <> None) ->
         forall b' sf, KPostM p_funcs (ret_of entry) stack_lo stack_hi (RdataK stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) Rdata00)
             (RexE entry ie it) cur cbase qbase tdom tsrc tdst curp (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) qs doms srcs dsts
             npn nen capn (eq mQ) b' ->
           getLog b' = getLog b_in ->
           ExitFinalA (ret_of entry) (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) (hclr (hs_mscratch h' 0)) b' sf ->
           Q sf) ->
      RT t Q.
  Proof.
    intros p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
      R stack_lo Rdata00 m0 mc0 h0 entry ie it sl t Q Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 HCfg
      Hok0 Hent Hmscr Hksp Hea Her Hdisj Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4 Hcodefar Hca Hcb
      HF0 Hsub0 Hregs0 Hvalid0 HPC HTS Hpmp0 HdomS HQl.
    destruct sl as [ [ml mcl] csl mdl ].
    pose proof HPC as HPC0.
    destruct HPC as (Hbc & Hcs & Hmd).
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & Hc & Hi & Ht & Hpc' & Hnpc' & Hregs' & Hmem' & Hxa' & _).
    cbn [mpbase getMachine] in Hregs', Hmem', Hxa', Ht.
    subst t.
    cbn [mpbase getMachine] in Hbc.
    pose proof Hbc as Hbc0.
    destruct Hbc as (Bd & Bk & Bx & Bkx & Br).
    (* le cadre séparant se transporte *)
    destruct (frame_transport _ R (RiscvMachine.getMem m0) (RiscvMachine.getMem ml) HF0
                (fun x Hx => Bk x (or_introl Hx))) as (mQ & HFR' & HQ1 & HQ2).
    unfold Fk in HFR'.
    pose proof (proj1 (sep_assoc _ _ _ _) HFR') as Hassoc.
    destruct (sep_to_eq _ _ _ Hassoc) as (mH' & HBR' & HAeq).
    set (h' := trap_hw_i h0 User (regToZ_unsigned (RiscvMachine.getPc ml)) cause info).
    assert (Hpcw: 0 <= regToZ_unsigned (RiscvMachine.getPc ml) < 2 ^ 32).
    { pose proof (bits.unsigned_range (RiscvMachine.getPc ml) ltac:(lia)) as R0. exact R0. }
    assert (Hhw': @hw_okM 32 h').
    { split; [exact (hw_ok_trap_i_userG (Hw := eq_refl) h0 _ cause info (proj1 Hok0) Hpcw Hc Hi) | exact (proj2 Hok0)]. }
    assert (Hvl: ValidB mach').
    { pose proof (ValidB_BC _ _ _ Hvalid0 Hbc0) as V. unfold ValidB in *. rewrite Hmem', Hxa'. exact V. }
    assert (Hmok': machine_ok_in p_funcs stack_lo stack_hi instrs_kernel mH'
                     (RdataK stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) Rdata00)
                     (RexE entry ie it) (mkMetricRiscvMachine mach' mc')).
    { unfold machine_ok_in.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      - change ((Aker p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00 * eq mH')%sep
                  (RiscvMachine.getMem mach')).
        rewrite Hmem'. exact HAeq.
      - intros x Hx. change (In x (RiscvMachine.getXAddrs mach')). rewrite Hxa'.
        apply (Bkx x); [right; exact Hx | exact (Hsub0 x Hx)].
      - change (Zmod.unsigned (RiscvMachine.getPc mach') mod 4 = 0). rewrite Hpc', <- Hent. exact Hea.
      - change (RiscvMachine.getNextPc mach' = Zmod.add (RiscvMachine.getPc mach') (bits.of_Z 32 4)).
        rewrite Hnpc', Hpc'. reflexivity.
      - change (regs_initialized.regs_initialized (RiscvMachine.getRegs mach')). rewrite Hregs'.
        intros r Hr. destruct (Hregs0 r Hr) as (v & Hv). exact (Br r (ex_intro _ v Hv)).
      - exact Hvl. }
    assert (Hpmp' : PmpAny h') by exact (PmpAny_eq _ _ eq_refl eq_refl eq_refl eq_refl eq_refl Hpmp0).
    assert (Hmpp' : h_mpp h' = 0) by reflexivity.
    refine (trap_cycle_RT_Q p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts
             npn nen capn (eq mQ) mH' stack_lo Rdata00 (mkMetricRiscvMachine mach' mc') h' entry ie it Q
             HBR' Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
             (eq_trans Hpc' (eq_sym Hent)) Hmscr Hksp Hea Her Hdisj Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4
             Hmok' Hcodefar HCfg Hhw' Hpmp' Hmpp' Hca Hcb HdomS _).
    refine (HQl (mkMetricRiscvMachine mach' mc') h' mQ eq_refl _ _).
    - intros x Hx. rewrite (HQ1 x Hx). cbn [getMem getMachine]. rewrite Hmem'. reflexivity.
    - intros x Hn Hd. apply (HQ2 x Hn). rewrite <- Hmem'. exact Hd.
  Qed.

End RTEmbedQ.
