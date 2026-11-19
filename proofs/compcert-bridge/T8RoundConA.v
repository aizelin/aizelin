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
Require Import KSend KRecv KArr Kernel KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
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
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).


Require Import t8.T8EcallFirstProdFinal t8.T8ExtConf t8.T8End t8.T8RunsToDet t8.T8EndT t8.T8EcallProd t8.T8EcallFirstProd t8.T8EcallFirstProdBootEnv t8.T8LinkPriv6 t8.T8LinkPriv10 t8.T8LinkPriv11 t8.T8TrapEntry t8.T8EcallStep t8.T8LinkSegMain5
  t8.T8LinkSegModes t8.T8LinkSegModesC t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallLinkFinal t8.T8KernelSpU t8.T8LinkCrt0 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain8 t8.T8LinkSegMain9 t8.T8LinkSegMain10 t8.T8LinkLoop1 t8.T8LinkLoop2 t8.T8LinkLoop3 t8.T8ExecOutCongr t8.T8EcallLinkAsm t8.T8EcallProd t8.T8RoundGen t8.T8EcallFirstRegs t8.T8LinkPriv t8.T8LinkPriv4 t8.T8LinkPriv7 t8.T8LinkPriv8 t8.T8LinkDet t8.T8LinkSegMain t8.T8LinkSegMain2 t8.T8LinkSegMain3 t8.T8LinkSegMain6 t8.T8LinkSegMain9 t8.T8Rz t8.T8LinkSegRz.
Require Import t8.T8RoundSim t8.T8StepsRed t8.T8LoopRound t8.T8Link t8.T8ConfRun t8.T8Prod t8.T8Producer t8.T8Conf.

Require Import t8.T8RoundGen t8.T8RoundCon t8.T8KernelAct t8.T8MsgQueue.
Local Notation word := (bits 32).

(** [PRSq] : [PRS] avec le contenu [q] de la file 0 du noyau (le tampon producteur -> consommateur). *)
Definition PRSq (cs : CS) (e x1 k : Z) (q : list word) (s2 : MPrivMachine) : Prop :=
  exists curp ctxs qs R m2 mc2 h22,
    s2 = sP m2 mc2 (of_hw h22) User /\ Dyn imgP curp ctxs qs R m2 mc2 h22 /\ PmpAny h22 /\ UHi (RiscvMachine.getMem m2) /\
    RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4) /\
    USt3 (RiscvMachine.getPc m2) (getReg (RiscvMachine.getRegs m2) 1) (getReg (RiscvMachine.getRegs m2) 8) /\
    CtxAll (pr_npn imgP) ctxs /\ PmpPc (RiscvMachine.getPc m2) h22 /\ AbsRun imgP cs (cs_of curp ctxs qs) /\
    W2N curp = 0%nat /\ DiffInv ctxs /\
    UEnv (h_pmpcfg0 h22) (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) h22 /\
    (forall x, DomU x -> map.get (RiscvMachine.getMem m2) x <> None) /\
    pc (reduce m2) = ZToReg e /\ getr (reduce m2) 8 = ZToReg k /\ getr (reduce m2) 1 = ZToReg x1 /\
    fst (nth 0 qs ([], [])) = q.

Lemma PRSq_PRS cs e x1 k q s2 : PRSq cs e x1 k q s2 -> PRS cs e x1 k s2.
Proof.
  intros (curp & ctxs & qs & R & m2 & mc2 & h22 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & _).
  exists curp, ctxs, qs, R, m2, mc2, h22.
  exact (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11 (conj H12 (conj H13 (conj H14 (conj H15 H16))))))))))))))).
Qed.

(** La file 0 apres un tour : [a7 = 1] et [a0 = 0] (envoi sur l'endpoint 0) : l'octet [a1] est ajoute si la file n'est pas pleine (4) ;
    sinon la file est inchangee par le processus 0 ; dans les deux cas le processus 1 peut en retirer la tete. *)
Definition QSt (a7 a0 a1 : word) (q q' : list word) : Prop :=
  let q2 := (if andb (Z.eqb (Zmod.unsigned a7) 1) (Nat.eqb (W2N a0) 0)
             then (if Nat.ltb (Datatypes.length q) 4 then (q ++ [a1])%list else q) else q) in
  q' = q2 \/ exists m r, q2 = m :: r /\ q' = r.

Theorem round_genA cs curp ctxs qs R m0 mc0 h0
  (HD : Dyn imgP curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
  (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
  (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
  (Hctx : CtxAll (pr_npn imgP) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun imgP cs (cs_of curp ctxs qs))
  (Hdiff : cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0))) <>
           cfg_of_snip (Zmod.unsigned (nth (36 * ((W2N curp + 1) mod pr_npn imgP)) ctxs (bits.of_Z 32 0))))
  (Hok : @hw_ok 32 h0) (s : st) n (mu : RiscvMachine.RiscvMachine) mcu
  (HDet : DetSteps KHwInv.XS n (G0 m0 mc0 h0) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h0) User))
  (HU : forall k m, (k < n)%nat -> DetSteps KHwInv.XS k (G0 m0 mc0 h0) m -> mpmode m = User)
  (HR : Rpm DomU (of_hw h0) User (start s) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h0) User))
  (Hf : ufetchable h0 (RiscvMachine.getPc mu) (RiscvMachine.getMem mu) (RiscvMachine.getXAddrs mu) (CSRInstruction Ecall))
  (Hal : Zmod.unsigned (RiscvMachine.getPc mu) mod 4 = 0) (HRz : Rz s) :
  runsToNonDet.runsTo XS (G0 m0 mc0 h0)
    (fun s2 => exists (me : RiscvMachine.RiscvMachine) (mce : Platform.MetricLogging.MetricLog), EcallLink s me /\ (exists c1, ExecOut imgP (h_pmpcfg0 h0) (W2N curp) qs me s2 c1) /\
               NextRoundA imgP cs curp ctxs qs (RiscvMachine.getRegs me) s2).
Proof.
  pose proof (ecall_exec_act_img cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs Hdiff) as UT0.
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
  intros s2 (Hex & HN). exists me, mce. exact (conj Hl (conj Hex HN)).
Qed.

Theorem round_close_conA cs curp ctxs qs (R : mem32 -> Prop) (m0 : RiscvMachine.RiscvMachine) (mc0 : Platform.MetricLogging.MetricLog) (h0 : HW) (s : st) (me : RiscvMachine.RiscvMachine) (s2 : MPrivMachine) (c1 : Z) (e0 x1 k : Z)
  (Hl : EcallLink s me) (Hex : ExecOut imgP (h_pmpcfg0 h0) (W2N curp) qs me s2 c1)
  (HN : NextRoundA imgP cs curp ctxs qs (RiscvMachine.getRegs me) s2) (Hl36 : (36 * 0 + 35 <= Datatypes.length ctxs)%nat) (q : list word) (Hq : fst (nth 0 qs ([], [])) = q) (HDI : DiffInv ctxs) (Hw0 : W2N curp = 0%nat)
  (Hps : pc s = ZToReg e0) (H8s : getr s 8 = ZToReg k) (H1s : getr s 1 = ZToReg x1) (Hcfg : h_pmpcfg0 h0 = cfgP0) :
  exists q', PRSq cs (e0 + 4) x1 k q' s2 /\ ECON e0 k x1 s s2 /\ QSt (getr s 17) (getr s 10) (getr s 11) q q'.
Proof.
  destruct HN as (curp2 & ctxs2 & qs2 & R2 & m2r & mc2r & h22r & Es & HD2 & Hpa2 & Huh2 & Hnpc2 & Hus2 & Hca2 & Hpp2 & Hab2 & Hw2 & HDI2 & Hmsg).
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
  assert (Hec : ECON e0 k x1 s s2).
  { exists m2, mc2r, h22r, me.
    refine (conj Es (conj Hl (conj Hps (conj H8s (conj H1s _))))).
    intros addr mm Cf. apply Hcon. rewrite Hcfg. exact Cf. }
  exists (fst (nth 0 qs2 ([], []))).
  refine (conj _ (conj Hec _)).
  - exists curp2, ctxs2, qs2, R2, m2, mc2r, h22r.
    refine (conj Es (conj HD2 (conj Hpa2 (conj Huh2 (conj Hnpc2 (conj Hus2 (conj Hca2 (conj Hpp2 (conj Hab2 (conj _ (conj _ (conj HE2 (conj Hdom2r (conj _ (conj _ (conj _ eq_refl)))))))))))))))).
    + rewrite Hw2. exact Hw0.
    + exact (HDI2 HDI).
    + rewrite Hp0, Hps. rewrite zadd_zreg. reflexivity.
    + unfold getr. rewrite (Hr0 8 ltac:(unfold MB; lia) ltac:(lia)). exact H8s.
    + unfold getr. rewrite (Hr0 1 ltac:(unfold MB; lia) ltac:(lia)). exact H1s.
  - (* la file 0 apres le tour *)
    destruct Hl as ((n & L1) & L2).
    pose proof (msg_round curp ctxs qs (RiscvMachine.getRegs me) ctxs2 qs2 Hw0 Hl36 Hmsg) as MR.
    cbn zeta in MR.
    assert (E17 : getr s 17 = getReg (RiscvMachine.getRegs me) 17) by exact (proj1 L1 17 ltac:(lia)).
    assert (E10 : getr s 10 = getReg (RiscvMachine.getRegs me) 10) by exact (proj1 L1 10 ltac:(lia)).
    assert (E11 : getr s 11 = getReg (RiscvMachine.getRegs me) 11) by exact (proj1 L1 11 ltac:(lia)).
    unfold QSt. rewrite E17, E10, E11. rewrite <- Hq.
    exact MR.
Qed.

Theorem round_seg_conA cs curp ctxs qs R m2 mc2 h22
  (HD : Dyn imgP curp ctxs qs R m2 mc2 h22) (Hpa : PmpAny h22) (Huh : UHi (RiscvMachine.getMem m2))
  (Hnpc : RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4))
  (Hus : USt3 (RiscvMachine.getPc m2) (getReg (RiscvMachine.getRegs m2) 1) (getReg (RiscvMachine.getRegs m2) 8))
  (Hca : CtxAll (pr_npn imgP) ctxs) (Hpp : PmpPc (RiscvMachine.getPc m2) h22) (Hab : AbsRun imgP cs (cs_of curp ctxs qs))
  (HDI : DiffInv ctxs) (Hw0 : W2N curp = 0%nat) (q : list word) (Hq : fst (nth 0 qs ([], [])) = q)
  (Hcfg : h_pmpcfg0 h22 = cfgP0)
  n mp' (s'' : st) e k' x1
  (Hd : det_run interp_action_priv (runN n) (sP m2 mc2 (of_hw h22) User) tt mp')
  (HMC : ModeChain User n (sP m2 mc2 (of_hw h22) User))
  (Hinv : code_inv (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) mp')
  (R' : Rpm DomU (of_hw h22) User (start s'') mp') (Hz : Rz s'')
  (Hpc' : pc s'' = ZToReg e) (H8 : getr s'' 8 = ZToReg k') (H1 : getr s'' 1 = ZToReg x1)
  (Hfet : forall mp0 : MPrivMachine, RiscvMachine.getPc (getMachine (mpbase mp0)) = ZToReg e ->
            code_inv (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) mp0 ->
            ufetchable h22 (RiscvMachine.getPc (getMachine (mpbase mp0))) (RiscvMachine.getMem (getMachine (mpbase mp0)))
              (RiscvMachine.getXAddrs (getMachine (mpbase mp0))) (CSRInstruction Ecall) /\
            Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase mp0))) mod 4 = 0) :
  runsToNonDet.runsTo XS (sP m2 mc2 (of_hw h22) User) (fun s3 => exists q', PRSq cs (e + 4) x1 k' q' s3 /\ ECON e k' x1 s'' s3 /\ QSt (getr s'' 17) (getr s'' 10) (getr s'' 11) q q').
Proof.
  assert (Hok2 : @hw_ok 32 h22) by exact (dyn_hw_ok _ _ _ _ _ _ _ _ HD).
  assert (Hl36 : (36 * 0 + 35 <= Datatypes.length ctxs)%nat).
  { destruct (dyn_len imgP curp ctxs qs R m2 mc2 h22 HD) as (Hlen0 & _). rewrite Hlen0. change (36 * 0 + 35 <= 36 * pr_npn imgP)%nat. rewrite imgP_npn. lia. }
  pose proof (dyn_len imgP curp ctxs qs R m2 mc2 h22 HD) as (_ & Hlt).
  assert (Hlt2 : (W2N curp < 2)%nat) by (vm_compute in Hlt; exact Hlt).
  assert (Hdiff := diff_inv_hdiff _ curp ctxs eq_refl Hlt2 HDI).
  pose proof R' as R''.
  destruct (mp_as_sP DomU h22 _ mp' R') as (mu & mcu & Hmp). subst mp'.
  pose proof (detsteps_runN n _ _ Hd) as DS.
  pose proof (modeRun_of_chain User n _ _ Hd HMC) as HUm.
  assert (Hpcm : RiscvMachine.getPc (getMachine (mpbase (sP mu mcu (of_hw h22) User))) = ZToReg e).
  { destruct R'' as (Rm0 & _). destruct Rm0 as (_ & Hpp0 & _). cbn [pc start] in Hpp0. exact (eq_trans (eq_sym Hpp0) Hpc'). }
  destruct (Hfet _ Hpcm Hinv) as (Hf & Hal). cbn in Hf, Hal.
  pose proof (round_genA cs curp ctxs qs R m2 mc2 h22 HD Hpa Huh Hnpc Hus Hca Hpp Hab Hdiff Hok2 s'' n mu mcu DS HUm R'' Hf Hal Hz) as RG.
  eapply runsToNonDet.runsTo_weaken; [exact RG|].
  intros s3 (me & mce & Hl & (c1 & Hex) & HN).
  exact (round_close_conA cs curp ctxs qs R m2 mc2 h22 s'' me s3 c1 e x1 k' Hl Hex HN Hl36 q Hq HDI Hw0 Hpc' H8 H1 Hcfg).
Qed.

Print Assumptions round_genA.
Print Assumptions round_close_conA.
Print Assumptions round_seg_conA.
