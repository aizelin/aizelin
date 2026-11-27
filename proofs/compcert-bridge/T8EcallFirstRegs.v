(** * T8 : l'état de reprise après le premier [ecall] du producteur, avec les registres de la boucle

    [ecall_first_resume_regs] : [ecall_first_resume] avec, en plus, les registres du producteur à l'[ecall] de [sys_send]
    ([x8 = 0] : l'indice du message, [x1 = 0x2048] : l'adresse de retour dans [main]) et, à la reprise, l'état réduit
    [reduce m2] au [pc] 0x2078 avec les mêmes [x8], [x1] (contrat [ecall_contract_at] appliqué à la mémoire CompCert vide,
    confinée sans contenu).  [ecall1_link_core_regs] est [T8EcallFirstProd.ecall1_link_core] avec ces registres
    (issus de [segment_main_prod]). *)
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
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8LinkSegProd2 t8.T8LinkSegProd3 t8.T8LinkStart3 t8.T8LinkSegCons.
Require Import t8.T8StepsRed.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.


Require Import t8.T8LinkCrt0 t8.T8LinkSegMain5 t8.T8LinkSegModes t8.T8LinkSegModesC t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8LinkPriv6 t8.T8LinkPriv10 t8.T8LinkPriv11 t8.T8TrapEntry t8.T8EcallStep t8.T8KernelSpT t8.T8TrapUniq t8.T8ExecOutCongr t8.T8EcallFirstProd t8.T8EcallFirstProdBootEnv t8.T8EcallFirstProdFinal t8.T8ExtConf t8.T8End t8.T8RunsToDet t8.T8EndT t8.T8ResumeFacts t8.T8EcallFirstContract.


Section Regs.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Theorem ecall1_link_core_regs (b : RiscvMachine.RiscvMachine) c h mc (Q : MPrivMachine -> Prop)
    (Hok : @hw_ok 32 h)
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP0)
    (Hpc : RiscvMachine.getPc b = pcZ 0x2000)
    (Hnpc : RiscvMachine.getNextPc b = Utility.add (RiscvMachine.getPc b) (ZToReg 4))
    (HUT : UT (sP b mc (of_hw h) User) Q) (HQm : forall v, Q v -> mpmode v = Machine) :
    exists s' mu mcu t,
      DetSteps KHwInv.XS 16 (sP b mc (of_hw h) User) (sP mu mcu (of_hw h) User) /\
      Q t /\ TrapState h (sP mu mcu (of_hw h) User) t /\ Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU (start s') mu /\ Rz s' /\
      RiscvMachine.getPc mu = ZToReg 0x2074 /\ pc s' = ZToReg 0x2074 /\ getr s' 8 = ZToReg 0 /\ getr s' 1 = ZToReg 0x2048 /\
      s' = fold_left (fun s i => redS i s) prod16 (reduce b).
  Proof.
    destruct (segment_main_prod b c h mc HU Hc Hpc Hnpc) as (mp' & s' & Hd & HMC & Hinv & R & Hpc' & _ & Hz & H8s & H1s & Eqs).
    destruct (mp_as_sP DomU h _ mp' R) as (mu & mcu & Hmp). subst mp'.
    pose proof (detsteps_runN 16 _ _ Hd) as DS.
    pose proof (modeRun_of_chain User 16 _ _ Hd HMC) as HU16.
    assert (Hpcm : RiscvMachine.getPc (getMachine (mpbase (sP mu mcu (of_hw h) User))) = ZToReg 0x2074).
    { destruct R as (Rm0 & _). destruct Rm0 as (_ & Hpp & _). cbn [pc start] in Hpp. exact (eq_trans (eq_sym Hpp) Hpc'). }
    destruct (ufetchable_ecall_prod b c h _ HU Hc Hinv Hpcm) as (Hf & Hal).
    cbn in Hf, Hal.
    destruct (ecall_step (width := 32) (Hw := eq_refl) mu mcu h Hok Hf) as (t & Hstep & TSu).
    assert (HUs : forall post, UStep (sP mu mcu (of_hw h) User) post <-> post t).
    { intros post. exact (ustep_of_xs_det (sP mu mcu (of_hw h) User) t post eq_refl Hstep). }
    assert (Hmt : mpmode t = Machine).
    { destruct TSu as (c0 & i0 & m1 & mc1 & _ & _ & _ & _ & _ & Ht & _). rewrite Ht. reflexivity. }
    assert (DU : DetSteps UStep 16 (sP b mc (of_hw h) User) (sP mu mcu (of_hw h) User)).
    { exact (ustep_of_xs 16 _ _ DS HU16). }
    pose proof (trap_entry_phase Q 16 _ _ t HUT DU HUs Hmt HQm) as Qt.
    exists s', mu, mcu, t. refine (conj DS (conj Qt (conj TSu _))).
    destruct R as (Rm0 & _). exact (conj Rm0 (conj Hz (conj Hpcm (conj Hpc' (conj H8s (conj H1s Eqs)))))).
  Qed.
End Regs.

Theorem ecall_first_resume_regs (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    exists s' mu mcu t,
      DetSteps XS 16 (G0 m mc h2) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) /\
      TrapState h2 (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) t /\
      EcallLink s' mu /\ RiscvMachine.getPc mu = ZToReg 0x2074 /\
      getr s' 8 = ZToReg 0 /\ getr s' 1 = ZToReg 0x2048 /\
      s' = fold_left (fun s i => redS i s) prod16 (reduce m) /\
      UEnv (h_pmpcfg0 h2) (RiscvMachine.getMem m) (RiscvMachine.getXAddrs m) h2 /\ RiscvMachine.getPc m = pcZ 0x2000 /\ h_pmpcfg0 h2 = cfgP0 /\
      runsToNonDet.runsTo XS t
        (fun s2 => exists curp2 ctxs2 qs2 R2 m2 mc2 h22,
             s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
             Dyn imgP curp2 ctxs2 qs2 R2 m2 mc2 h22 /\
             RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4) /\
             UEnv (h_pmpcfg0 h22) (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) h22 /\
             (forall x, DomU x -> map.get (RiscvMachine.getMem m2) x <> None) /\
             EcallLink (reduce m2) m2 /\
             pc (reduce m2) = ZToReg 0x2078 /\ getr (reduce m2) 8 = ZToReg 0 /\ getr (reduce m2) 1 = ZToReg 0x2048 /\
             PmpAny h22 /\ UHi (RiscvMachine.getMem m2) /\
             USt3 (RiscvMachine.getPc m2) (getReg (RiscvMachine.getRegs m2) 1) (getReg (RiscvMachine.getRegs m2) 8) /\
             CtxAll (pr_npn imgP) ctxs2 /\ PmpPc (RiscvMachine.getPc m2) h22 /\
             AbsRun imgP (cs_of (Wd 0) ctxs_img qs_img) (cs_of curp2 ctxs2 qs2) /\ W2N curp2 = 0%nat /\ DiffInv ctxs2 /\
             forall (addr : compcert.common.Values.block -> Z -> Z) (mm : compcert.common.Memory.Mem.mem),
               Confined (fun a => OwnSt (h_pmpcfg0 h2) a \/ CodeReg a) addr mm ->
               ecall_contract_at addr mm s' (getReg (RiscvMachine.getRegs m2) 11) (reduce m2)).
Proof.
  intros Hok DB Hhi s0 Hs0.
  assert (Hc : ZToReg 0x840 = ctx_of (pr_cbase imgP) (W2N (Wd 0))) by (vm_compute; reflexivity).
  destruct (KOut.boot_good2_w imgP mb h (Wd 0) ctxs_img qs_img KImageHex.R_img eq_refl eq_refl Hc Hok DB Hhi ctxs_img_all ctxs_img_cfg0 s0 Hs0)
    as (m & mc & h2 & Hs & HD & Hpa & Hhi2 & Hnpc & Hu & Hca & Hpp & Hpc & _).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  pose proof (dyn_len imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 HD) as (_ & Hlt).
  assert (HUT := ecall_exec_t Hled_img imgP (stat2_img E_pcode_ex) ksafeGWS_img ltac:(vm_compute; reflexivity)
                   (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 HD Hpa Hhi2 Hnpc Hu Hca Hpp
                   ltac:(exists []; apply CRnil)
                   (diff_inv_hdiff _ (Wd 0) ctxs_img eq_refl ltac:(first [lia | (vm_compute; lia)]) diff_inv_img)).
  assert (Hcfg : h_pmpcfg0 h2 = cfgP0).
  { apply (proj1 (proj2 Hpp)). rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
  pose proof (UEnv_of_Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 (stat2_img E_pcode_ex) HD Hhi2) as HE.
  destruct (ecall1_link_core_regs m (h_pmpcfg0 h2) h2 mc _ (dyn_hw_ok _ _ _ _ _ _ _ _ HD) HE Hcfg Hpc Hnpc HUT (fun v H => proj1 H))
    as (s' & mu & mcu & t & DS & Qt & TS & Rmu & Hz & Hpcmu & Hps & H8s & H1s & Eqs).
  destruct Qt as (_ & me & mce & pcE & TSe & Hpe & Hsite & Hrun).
  destruct (trapstate_same h2 _ _ t TS TSe) as (Er & Em & Ex & El & Epc).
  cbn in Er, Em, Ex, El, Epc.
  assert (Hale : Zmod.unsigned (RiscvMachine.getPc me) mod 4 = 0).
  { rewrite Hpe. unfold pcZ.
    destruct Hsite as [ (E & _) | [ (E & _) | [ (E & _) | [ (E & _) | ([E | E] & _) ] ] ] ]; subst pcE;
      rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia); reflexivity. }
  assert (Halu : Zmod.unsigned (RiscvMachine.getPc mu) mod 4 = 0).
  { rewrite Hpcmu. unfold pcZ. rewrite unsigned_ZToReg32 by lia. reflexivity. }
  assert (Hpeq : RiscvMachine.getPc mu = RiscvMachine.getPc me).
  { apply Zmod.unsigned_inj. exact (eq_trans (eq_sym (land_m4 _ Halu)) (eq_trans Epc (land_m4 _ Hale))). }
  exists s', mu, mcu, t.
  assert (Hl : EcallLink s' mu) by (split; [exists (Utility.add (pc s') (ZToReg 4)); exact Rmu | exact Hz]).
  refine (conj DS (conj TS (conj Hl (conj Hpcmu (conj H8s (conj H1s (conj Eqs (conj HE (conj Hpc (conj Hcfg _)))))))))).
  assert (Hrun' : runsToNonDet.runsTo XS t
        (fun s2 => (exists c1, ExecOut imgP (h_pmpcfg0 h2) (W2N (Wd 0)) qs_img mu s2 c1) /\
                   NextRound imgP (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img s2)).
  { eapply runsToNonDet.runsTo_weaken; [exact Hrun|].
    intros s2 ((c1 & Hex) & HNR). refine (conj _ HNR). exists c1.
    exact (ExecOut_congr imgP (h_pmpcfg0 h2) (W2N (Wd 0)) qs_img me mu s2 c1 (eq_sym Er) (eq_sym Em) (eq_sym Hpeq) Hex). }
  eapply runsToNonDet.runsTo_weaken; [exact Hrun'|].
  intros s2 (Hex & HN).
  destruct HN as (curp2 & ctxs2 & qs2 & R2 & m2r & mc2r & h22r & Es & HD2 & Hpa2 & Huh2 & Hnpc2 & Hus2 & Hca2 & Hpp2 & Hab2 & Hw2 & HDI2).
  destruct Hex as (c1 & m2 & mc2 & h22 & Hs2 & Hr & Hsp & Hpc2 & Hmem & Hcode & Hdisj & Hdom & Hw).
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
            Confined (fun a => OwnSt (h_pmpcfg0 h2) a \/ CodeReg a) addr mm ->
            ecall_contract_at addr mm s' (getReg (RiscvMachine.getRegs m2) 11) (reduce m2)).
  { intros addr mm Cf.
    refine (ecall_contract_at_of_conf _ addr mm s' _ (reduce m2) Cf _).
    destruct Hl as ((n & L1) & L2). destruct Hl2 as ((n' & L3) & L4).
    apply (ecall_contract_conf_nxt _ _ s' n _ (reduce m2) n').
    exact (ecall_contract_conf_exec imgP (proj1 (proj2 (stat2_img E_pcode_ex))) (ltac:(vm_compute; discriminate) : 0x4000 <= pr_lo imgP)
             mu m2 (h_pmpcfg0 h2) c1 Hr Hsp Hpc2 Hmem Hcode Hdisj addr _ _ L1 L3 (Rz_nxt _ n L2) (Rz_nxt _ n' L4)). }
  assert (Hce : Confined (fun a => OwnSt (h_pmpcfg0 h2) a \/ CodeReg a) (fun _ _ => 0) compcert.common.Memory.Mem.empty).
  { intros blk o n Hld. exfalso. apply compcert.common.Memory.Mem.load_valid_access in Hld.
    destruct Hld as (Hp & _). specialize (Hp o ltac:(cbn; lia)).
    exact (compcert.common.Memory.Mem.perm_empty blk o compcert.common.Memtype.Cur _ Hp). }
  destruct (Hcon _ _ Hce) as (Hr0 & _ & Hp0 & _).
  exists curp2, ctxs2, qs2, R2, m2, mc2r, h22r.
  refine (conj Es (conj HD2 (conj Hnpc2 (conj HE2 (conj Hdom2r (conj Hl2 (conj _ (conj _ (conj _
            (conj Hpa2 (conj Huh2 (conj Hus2 (conj Hca2 (conj Hpp2 (conj Hab2 (conj _ (conj _ Hcon))))))))))))))))).
  - rewrite Hp0, Hps. rewrite zadd_zreg. reflexivity.
  - unfold getr. rewrite (Hr0 8 ltac:(unfold MB; lia) ltac:(lia)). exact H8s.
  - unfold getr. rewrite (Hr0 1 ltac:(unfold MB; lia) ltac:(lia)). exact H1s.
  - rewrite Hw2. vm_compute. reflexivity.
  - exact (HDI2 diff_inv_img).
Qed.

Print Assumptions ecall_first_resume_regs.
