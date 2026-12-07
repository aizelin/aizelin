(** * T8 (relais) : la chaîne « K » du consommateur : rondes avec l'automate [KOut.Auto] et le journal de sortie

    [PRSCA cs e x1 k s2] : [PRSC] plus [GoodOW k] (journal [outlog k], [Auto k]) sur les mêmes témoins.
    [round_genK], [round_close_consK], [round_seg_consqK] : copies de [T8RoundGen.round_gen], [T8ConsRound.round_close_cons],
    [T8ConsQ.round_seg_consq] qui appellent [T8KernelActV.ecall_exec_actV_img] (noyau inchangé) et rendent [PRSCA k3] avec
    [k3 = k] quand la reprise n'écrit rien ([Hpn] : [phase_log] neutre au début de la tranche).
    [consumer_round_nmK] : de la reprise 0x3068 sans message (a1 = -1) à la reprise après [sys_yield] (0x3078), même [k].
    [consumer_round_backK] : de la reprise 0x3078 à la reprise 0x3068 qui suit : le noyau rend le caractère en tête de la file 1,
    [msgw (k mod 20)] (état S2 de l'automate), dans a1. *)
Require Import Coq.Lists.List.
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
Require Import KChain9 KChain10 KIsoMem.
Require Import coqutil.Word.LittleEndianList.
Require Import KHwInv KImageHex2 t8.T8Kernel processor.KernelPmpProc processor.KernelPmpSnip.
Require KOut KImageHex.
Require compcert.common.Memory compcert.common.Values compcert.common.AST compcert.lib.Integers.
Require Import t8.T8Sim t8.T8Mem t8.T8Ext t8.T8Validate t8.T8Real.
Require Import t8.T8RoundSim t8.T8RoundSimC.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8LinkSegProd2 t8.T8LinkSegProd3 t8.T8LinkStart3 t8.T8LinkSegCons.
Require Import t8.T8EcallFirstProdFinal t8.T8ExtConf t8.T8End t8.T8RunsToDet t8.T8EndT t8.T8EcallProd t8.T8LinkSegModes t8.T8LinkSegModesC
  t8.T8KernelSpU t8.T8LinkCrt0 t8.T8LinkConsB t8.T8LinkConsC3 t8.T8LinkConsLoop t8.T8RoundGen t8.T8EcallFirstRegs t8.T8LinkPriv8
  t8.T8Rz t8.T8LinkSegRz t8.T8TrapEntry t8.T8EcallStep t8.T8Link.
Require Import t8.T8EcallFirstProdBootEnv t8.T8EcallFirstProd t8.T8LinkPriv10 t8.T8LinkPriv11 t8.T8LinkSegMain5 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain8 t8.T8LinkSegMain9 t8.T8LinkSegMain10 t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallLinkFinal t8.T8LinkLoop1 t8.T8LinkLoop2 t8.T8LinkLoop3 t8.T8ExecOutCongr t8.T8EcallLinkAsm.
Require Import t8.T8ConsRound KTwoRun t8.T8StepsRed t8.T8ConsQ t8.T8ConsMsgSimW.
Require Import t8.T8KernelAct t8.T8KernelSpV t8.T8AutoNextW t8.T8KernelActV t8.T8KernelQK.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation word := (bits 32).

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

Definition PRSCA (cs : CS) (e x1 : Z) (k : nat) (s2 : MPrivMachine) : Prop :=
  exists curp ctxs qs R m2 mc2 h22,
    s2 = sP m2 mc2 (of_hw h22) User /\ Dyn imgP curp ctxs qs R m2 mc2 h22 /\ PmpAny h22 /\ UHi (RiscvMachine.getMem m2) /\
    RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4) /\
    USt3 (RiscvMachine.getPc m2) (getReg (RiscvMachine.getRegs m2) 1) (getReg (RiscvMachine.getRegs m2) 8) /\
    CtxAll (pr_npn imgP) ctxs /\ PmpPc (RiscvMachine.getPc m2) h22 /\ AbsRun imgP cs (cs_of curp ctxs qs) /\
    W2N curp = 1%nat /\ DiffInv ctxs /\
    UEnv (h_pmpcfg0 h22) (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) h22 /\
    (forall x, DomU x -> map.get (RiscvMachine.getMem m2) x <> None) /\
    pc (reduce m2) = ZToReg e /\ getr (reduce m2) 1 = ZToReg x1 /\
    GoodOW k curp ctxs qs m2.

Lemma PRSCA_PRSC cs e x1 k s2 : PRSCA cs e x1 k s2 -> PRSC cs e x1 s2.
Proof.
  intros (curp & ctxs & qs & R & m2 & mc2 & h22 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & _).
  exists curp, ctxs, qs, R, m2, mc2, h22.
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 H15)))))))))))))).
Qed.

Theorem round_genK k cs curp ctxs qs R m0 mc0 h0
  (Hlg : RiscvMachine.getLog m0 = KOut.outlog k) (HA : KOut.Auto k curp ctxs qs m0)
  (HD : Dyn imgP curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
  (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
  (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
  (Hctx : CtxAll (pr_npn imgP) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun imgP cs (cs_of curp ctxs qs))
  (Hdiff : Hd3 ctxs curp)
  (Hok : @hw_ok 32 h0) (s : st) n (mu : RiscvMachine.RiscvMachine) mcu
  (HDet : DetSteps KHwInv.XS n (G0 m0 mc0 h0) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h0) User))
  (HU : forall k m, (k < n)%nat -> DetSteps KHwInv.XS k (G0 m0 mc0 h0) m -> mpmode m = User)
  (HR : Rpm DomU (of_hw h0) User (start s) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h0) User))
  (Hf : ufetchable h0 (RiscvMachine.getPc mu) (RiscvMachine.getMem mu) (RiscvMachine.getXAddrs mu) (CSRInstruction Ecall))
  (Hal : Zmod.unsigned (RiscvMachine.getPc mu) mod 4 = 0) (HRz : Rz s) :
  runsToNonDet.runsTo XS (G0 m0 mc0 h0)
    (fun s2 => exists (me : RiscvMachine.RiscvMachine) (mce : Platform.MetricLogging.MetricLog), EcallLink s me /\
               (exists c1, ExecOut imgP (h_pmpcfg0 h0) (W2N curp) qs me s2 c1) /\
               exists k3, NextRoundAK imgP cs curp ctxs qs (RiscvMachine.getRegs me) s2 k3 /\
                 (W2N curp = 1%nat -> phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (KOut.outlog k) = KOut.outlog k -> k3 = k)).
Proof.
  pose proof (ecall_exec_actV_img k cs curp ctxs qs R m0 mc0 h0 Hlg HA HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs Hdiff) as UT0.
  destruct (ecall_step (width := 32) (Hw := eq_refl) mu mcu h0 Hok Hf) as (t & Hstep & TSu).
  pose proof (ustep_of_xs n _ _ HDet HU) as DU.
  assert (HUs : forall post, UStep (sP mu mcu (of_hw h0) User) post <-> post t).
  { intros post. exact (ustep_of_xs_det (sP mu mcu (of_hw h0) User) t post eq_refl Hstep). }
  assert (Hmt : mpmode t = Machine).
  { destruct TSu as (c0 & i0 & m1 & mc1 & _ & _ & _ & _ & _ & Ht & _). rewrite Ht. reflexivity. }
  pose proof (trap_entry_phase _ n (G0 m0 mc0 h0) _ t UT0 DU HUs Hmt (fun v Hv => proj1 Hv)) as Qt.
  destruct Qt as (_ & me & mce & pcE & TSe & _ & _ & Hale & Hrun).
  assert (Hl : EcallLink s me).
  { refine (conj _ HRz).
    exact (ecall_link_trap DomU (of_hw h0) h0 s _ (sP me mce (of_hw h0) User) t TSu TSe Hal Hale HR). }
  refine (runsTo_det_then XS n (G0 m0 mc0 h0) _ t _ HDet Hstep _).
  eapply runsToNonDet.runsTo_weaken; [exact Hrun|].
  intros s2 (Hex & k3 & HN & Hk3). exists me, mce. exact (conj Hl (conj Hex (ex_intro _ k3 (conj HN Hk3)))).
Qed.

Theorem round_close_consK cs curp ctxs qs (R : mem32 -> Prop) (m0 : RiscvMachine.RiscvMachine) (mc0 : Platform.MetricLogging.MetricLog) (h0 : HW) (s : st) (me : RiscvMachine.RiscvMachine) (s2 : MPrivMachine) (c1 : Z) (e0 x1 : Z) (k3 : nat)
  (Hl : EcallLink s me) (Hex : ExecOut imgP (h_pmpcfg0 h0) (W2N curp) qs me s2 c1)
  (HN : NextRoundAK imgP cs curp ctxs qs (RiscvMachine.getRegs me) s2 k3) (HDI : DiffInv ctxs) (Hw0 : W2N curp = 1%nat)
  (Hps : pc s = ZToReg e0) (H1s : getr s 1 = ZToReg x1) (Hcfg : h_pmpcfg0 h0 = cfgP1) :
  PRSCA cs (e0 + 4) x1 k3 s2 /\ ECONC e0 x1 s s2.
Proof.
  destruct HN as (curp2 & ctxs2 & qs2 & R2 & m2r & mc2r & h22r & Es & HD2 & Hpa2 & Huh2 & Hnpc2 & Hus2 & Hca2 & Hpp2 & Hab2 & Hw2 & HDI2 & Hmx & HGo2).
  destruct Hex as (m2 & mc2 & h22 & Hs2 & Hr & Hsp & Hpc2 & Hmem & Hcode & Hdisj & Hdom & Hw).
  assert (Em2 : m2 = m2r) by (rewrite Hs2 in Es; exact (f_equal (fun x => getMachine (mpbase x)) Es)).
  subst m2r.
  assert (Hdom2r : forall x, DomU x -> map.get (RiscvMachine.getMem m2) x <> None) by (intros x Hx; exact (proj2 (Hdom x Hx))).
  assert (HE2 : UEnv (h_pmpcfg0 h22r) (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) h22r)
    by exact (UEnv_of_Dyn imgP curp2 ctxs2 qs2 R2 m2 mc2r h22r (stat2_img E_pcode_ex) HD2 Huh2).
  assert (Hdom2 : forall a, DomU a -> exists y, map.get (RiscvMachine.getMem m2) a = Some y).
  { intros a Ha. destruct (map.get (RiscvMachine.getMem m2) a) as [y|] eqn:E; [exists y; reflexivity|].
    exfalso. exact (Hdom2r a Ha E). }
  destruct (reduce_Rm (MP := KCompile.mem32) (Regs := KCompile.localsL32) DomU m2 Hdom2) as (R2' & Z2).
  assert (Hl2 : EcallLink (reduce m2) m2) by (split; [exists (RiscvMachine.getNextPc m2); exact R2' | exact Z2]).
  assert (Hcon : forall (addr : compcert.common.Values.block -> Z -> Z) (mm : compcert.common.Memory.Mem.mem),
            Confined (fun a => OwnSt (h_pmpcfg0 h0) a \/ CodeReg a) addr mm ->
            ecall_contract_at addr mm s (getReg (RiscvMachine.getRegs m2) 11) (reduce m2)).
  { intros addr mm Cf.
    refine (ecall_contract_at_of_conf _ addr mm s _ (reduce m2) Cf _).
    destruct Hl as ((n & L1) & L2). destruct Hl2 as ((n' & L3) & L4).
    apply (ecall_contract_conf_nxt _ _ s n _ (reduce m2) n').
    exact (ecall_contract_conf_exec imgP (proj1 (proj2 (stat2_img E_pcode_ex))) (ltac:(vm_compute; discriminate) : 0x4000 <= pr_lo imgP)
             me m2 (h_pmpcfg0 h0) c1 Hr Hsp Hpc2 Hmem Hcode Hdisj addr _ _ L1 L3 (Rz_nxt _ n L2) (Rz_nxt _ n' L4)). }
  assert (Hce : Confined (fun a => OwnSt (h_pmpcfg0 h0) a \/ CodeReg a) (fun _ _ => 0) compcert.common.Memory.Mem.empty).
  { intros blk o n Hld. exfalso. apply compcert.common.Memory.Mem.load_valid_access in Hld.
    destruct Hld as (Hp & _). specialize (Hp o ltac:(cbn; lia)).
    exact (compcert.common.Memory.Mem.perm_empty blk o compcert.common.Memtype.Cur _ Hp). }
  destruct (Hcon _ _ Hce) as (Hr0 & _ & Hp0 & _).
  assert (Hec : ECONC e0 x1 s s2).
  { exists m2, mc2r, h22r, me, qs.
    assert (Hp1 : W2N curp = 1%nat) by exact Hw0.
    refine (conj Es (conj Hl (conj Hps (conj H1s (conj _ _))))).
    - rewrite Hw. rewrite Hp1. reflexivity.
    - intros addr mm Cf. apply Hcon. rewrite Hcfg. exact Cf. }
  refine (conj _ Hec).
  exists curp2, ctxs2, qs2, R2, m2, mc2r, h22r.
  refine (conj Es (conj HD2 (conj Hpa2 (conj Huh2 (conj Hnpc2 (conj Hus2 (conj Hca2 (conj Hpp2 (conj Hab2 (conj _ (conj _ (conj HE2 (conj Hdom2r (conj _ (conj _ HGo2))))))))))))))).
  - rewrite Hw2. exact Hw0.
  - exact (HDI2 HDI).
  - rewrite Hp0, Hps. rewrite zadd_zreg. reflexivity.
  - unfold getr. rewrite (Hr0 1 ltac:(unfold MB; lia) ltac:(lia)). exact H1s.
Qed.

Theorem round_seg_consqK k cs curp ctxs qs R m2 mc2 h22
  (Hlg : RiscvMachine.getLog m2 = KOut.outlog k) (HA : KOut.Auto k curp ctxs qs m2)
  (HD : Dyn imgP curp ctxs qs R m2 mc2 h22) (Hpa : PmpAny h22) (Huh : UHi (RiscvMachine.getMem m2))
  (Hnpc : RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4))
  (Hus : USt3 (RiscvMachine.getPc m2) (getReg (RiscvMachine.getRegs m2) 1) (getReg (RiscvMachine.getRegs m2) 8))
  (Hca : CtxAll (pr_npn imgP) ctxs) (Hpp : PmpPc (RiscvMachine.getPc m2) h22) (Hab : AbsRun imgP cs (cs_of curp ctxs qs))
  (HDI : DiffInv ctxs) (Hw0 : W2N curp = 1%nat)
  (Hcfg : h_pmpcfg0 h22 = cfgP1)
  (Hpn : phase_log (RiscvMachine.getPc m2) (RiscvMachine.getRegs m2) (KOut.outlog k) = KOut.outlog k)
  n mp' (s'' : st) e x1
  (Hd : det_run interp_action_priv (runN n) (sP m2 mc2 (of_hw h22) User) tt mp')
  (HMC : ModeChain User n (sP m2 mc2 (of_hw h22) User))
  (Hinv : code_invC (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) mp')
  (R' : Rpm DomU (of_hw h22) User (start s'') mp') (Hz : Rz s'')
  (Hpc' : pc s'' = ZToReg e) (H1 : getr s'' 1 = ZToReg x1)
  (Hfet : forall mp0 : MPrivMachine, RiscvMachine.getPc (getMachine (mpbase mp0)) = ZToReg e ->
            code_invC (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) mp0 ->
            ufetchable h22 (RiscvMachine.getPc (getMachine (mpbase mp0))) (RiscvMachine.getMem (getMachine (mpbase mp0)))
              (RiscvMachine.getXAddrs (getMachine (mpbase mp0))) (CSRInstruction Ecall) /\
            Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase mp0))) mod 4 = 0) :
  runsToNonDet.runsTo XS (sP m2 mc2 (of_hw h22) User) (fun s3 => PRSCA cs (e + 4) x1 k s3 /\ ECONC e x1 s'' s3 /\ ECONW qs e x1 s'' s3).
Proof.
  assert (Hok2 : @hw_ok 32 h22) by exact (dyn_hw_ok _ _ _ _ _ _ _ _ HD).
  pose proof (dyn_len imgP curp ctxs qs R m2 mc2 h22 HD) as (_ & Hlt).
  assert (Hlt2 : (W2N curp < 2)%nat) by (first [lia | (vm_compute; lia)]).
  assert (Hdiff := diff_inv_hdiff _ curp ctxs eq_refl Hlt2 HDI).
  pose proof R' as R''.
  destruct (mp_as_sP DomU h22 _ mp' R') as (mu & mcu & Hmp). subst mp'.
  pose proof (detsteps_runN n _ _ Hd) as DS.
  pose proof (modeRun_of_chain User n _ _ Hd HMC) as HUm.
  assert (Hpcm : RiscvMachine.getPc (getMachine (mpbase (sP mu mcu (of_hw h22) User))) = ZToReg e).
  { destruct R'' as (Rm0 & _). destruct Rm0 as (_ & Hpp0 & _). cbn [pc start] in Hpp0. exact (eq_trans (eq_sym Hpp0) Hpc'). }
  destruct (Hfet _ Hpcm Hinv) as (Hf & Hal). cbn in Hf, Hal.
  pose proof (round_genK k cs curp ctxs qs R m2 mc2 h22 Hlg HA HD Hpa Huh Hnpc Hus Hca Hpp Hab Hdiff Hok2 s'' n mu mcu DS HUm R'' Hf Hal Hz) as RG.
  eapply runsToNonDet.runsTo_weaken; [exact RG|].
  intros s3 (me & mce & Hl & (c1 & Hex) & k3 & HN & Hk3).
  assert (E3 : k3 = k) by exact (Hk3 Hw0 Hpn). subst k3.
  pose proof (round_close_consK cs curp ctxs qs R m2 mc2 h22 s'' me s3 c1 e x1 k Hl Hex HN HDI Hw0 Hpc' H1 Hcfg) as RC.
  exact (conj (proj1 RC) (conj (proj2 RC) (econw_of qs curp h22 s'' me s3 c1 e x1 Hl Hex Hw0 Hpc' H1))).
Qed.

Theorem consumer_round_nmK cs k s2 :
  PRSCA cs 0x3068 0x3030 k s2 -> NM s2 -> runsToNonDet.runsTo XS s2 (fun s3 => PRSCA cs 0x3078 0x304c k s3 /\
    ECONC 0x3074 0x304c (fredR Lcnm (reduce (getMachine (mpbase s2)))) s3).
Proof.
  intros (curp & ctxs & qs & R & m2 & mc2 & h22 & Es & HD & Hpa & Huh & Hnpc & Hus & Hca & Hpp & Hab & Hw0 & HDI & HE & Hdom & Hpcr & H1 & Hlg & HA)
    (m2' & mc2' & h22' & Es' & Ha1).
  subst s2.
  assert (E1 : m2 = m2') by exact (f_equal (fun x => getMachine (mpbase x)) Es'). subst m2'.
  assert (Hpc : RiscvMachine.getPc m2 = pcZ 0x3068) by (unfold reduce in Hpcr; cbn [pc] in Hpcr; exact Hpcr).
  assert (Hcfg : h_pmpcfg0 h22 = cfgP1).
  { apply (proj2 (proj2 Hpp)). rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
  assert (Hnpc' : RiscvMachine.getNextPc m2 = Utility.add (RiscvMachine.getPc m2) (ZToReg 4)) by exact Hnpc.
  assert (Ha1r : getr (reduce m2) 11 = ZToReg (-1)) by (cbv [getr reduce]; cbn; exact Ha1).
  assert (Hfet : forall mp0 : MPrivMachine, RiscvMachine.getPc (getMachine (mpbase mp0)) = ZToReg 0x3074 ->
            code_invC (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) mp0 ->
            ufetchable h22 (RiscvMachine.getPc (getMachine (mpbase mp0))) (RiscvMachine.getMem (getMachine (mpbase mp0)))
              (RiscvMachine.getXAddrs (getMachine (mpbase mp0))) (CSRInstruction Ecall) /\
            Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase mp0))) mod 4 = 0)
    by (intros mp0 Hp Hi; exact (ufetchable_ecall_cons_yield m2 (h_pmpcfg0 h22) h22 mp0 HE Hcfg Hi Hp)).
  destruct (segment_cons_nm m2 (h_pmpcfg0 h22) h22 mc2 HE Hcfg Hpc Hnpc' H1 Ha1r)
    as (mp' & s'' & Hd & HMC & Hinv & R' & Hpc' & H17 & H1' & Hz & HeqS).
  subst s''.
  assert (Hpn : phase_log (RiscvMachine.getPc m2) (RiscvMachine.getRegs m2) (KOut.outlog k) = KOut.outlog k) by exact (phase_log_nm _ _ _ Ha1).
  eapply runsToNonDet.runsTo_weaken;
    [exact (round_seg_consqK k cs curp ctxs qs R m2 mc2 h22 Hlg HA HD Hpa Huh Hnpc Hus Hca Hpp Hab HDI Hw0 Hcfg Hpn 6 mp' _ 0x3074 0x304c
              Hd HMC Hinv R' Hz Hpc' H1' Hfet)|].
  intros s3 (HP3 & Ec & _). exact (conj HP3 Ec).
Qed.

Theorem consumer_round_backK cs k s2 :
  PRSCA cs 0x3078 0x304c k s2 -> runsToNonDet.runsTo XS s2 (fun s3 => PRSCA cs 0x3068 0x3030 k s3 /\
    ECONC 0x3064 0x3030 (fredR Lcback (reduce (getMachine (mpbase s2)))) s3 /\
    getReg (RiscvMachine.getRegs (getMachine (mpbase s3))) 11 = msgw (Z.of_nat (k mod 20))).
Proof.
  intros (curp & ctxs & qs & R & m2 & mc2 & h22 & Es & HD & Hpa & Huh & Hnpc & Hus & Hca & Hpp & Hab & Hw0 & HDI & HE & Hdom & Hpcr & H1 & Hlg & HA).
  subst s2.
  assert (Hpc : RiscvMachine.getPc m2 = pcZ 0x3078) by (unfold reduce in Hpcr; cbn [pc] in Hpcr; exact Hpcr).
  assert (Hcfg : h_pmpcfg0 h22 = cfgP1).
  { apply (proj2 (proj2 Hpp)). rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
  assert (Hnpc' : RiscvMachine.getNextPc m2 = Utility.add (RiscvMachine.getPc m2) (ZToReg 4)) by exact Hnpc.
  assert (Hfet : forall mp0 : MPrivMachine, RiscvMachine.getPc (getMachine (mpbase mp0)) = ZToReg 0x3064 ->
            code_invC (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) mp0 ->
            ufetchable h22 (RiscvMachine.getPc (getMachine (mpbase mp0))) (RiscvMachine.getMem (getMachine (mpbase mp0)))
              (RiscvMachine.getXAddrs (getMachine (mpbase mp0))) (CSRInstruction Ecall) /\
            Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase mp0))) mod 4 = 0)
    by (intros mp0 Hp Hi; exact (ufetchable_ecall_cons m2 (h_pmpcfg0 h22) h22 mp0 HE Hcfg Hi Hp)).
  destruct (segment_cons_back m2 (h_pmpcfg0 h22) h22 mc2 HE Hcfg Hpc Hnpc' H1)
    as (mp' & s'' & Hd & HMC & Hinv & R' & Hpc' & H17 & H10 & H11 & H1' & Hz & HeqS).
  (* [s''] reste une variable : sinon [Rr] (état eta-développé) ne s'unifie plus avec [H17] sans tout calculer. *)
  assert (Hpn : phase_log (RiscvMachine.getPc m2) (RiscvMachine.getRegs m2) (KOut.outlog k) = KOut.outlog k)
    by (apply KOut.phase_log_not; rewrite Hpc; vm_compute; reflexivity).
  pose proof (auto_q1_3078 k curp ctxs qs m2 HA Hw0 Hpc) as Hq1.
  eapply runsToNonDet.runsTo_weaken;
    [exact (round_seg_consqK k cs curp ctxs qs R m2 mc2 h22 Hlg HA HD Hpa Huh Hnpc Hus Hca Hpp Hab HDI Hw0 Hcfg Hpn 6 mp' s'' 0x3064 0x3030
              Hd HMC Hinv R' Hz Hpc' H1' Hfet)|].
  intros s3 (HP3 & Ec & Ew).
  rewrite HeqS in Ec.
  refine (conj HP3 (conj Ec _)).
  destruct Ew as (m3 & mc3 & h23 & me & Es3 & Hl & Hps & H1s & Hw).
  destruct Hl as ((n & Rm') & _). destruct Rm' as (Rr & _).
  assert (Hme17 : getReg (RiscvMachine.getRegs me) 17 = ZToReg 2) by exact (eq_trans (eq_sym (Rr 17 ltac:(lia))) H17).
  assert (Hme10 : getReg (RiscvMachine.getRegs me) 10 = ZToReg 1) by exact (eq_trans (eq_sym (Rr 10 ltac:(lia))) H10).
  rewrite Hme17, Hme10, (wspec_cons_head qs _ (msgw (Z.of_nat (k mod 20))) [] Hq1) in Hw.
  rewrite Es3. exact Hw.
Qed.

Print Assumptions PRSCA_PRSC.
Print Assumptions round_genK.
Print Assumptions round_close_consK.
Print Assumptions round_seg_consqK.
Print Assumptions consumer_round_nmK.
Print Assumptions consumer_round_backK.
