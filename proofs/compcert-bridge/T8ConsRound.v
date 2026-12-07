(** * T8 : rondes du consommateur (chemin sans message), côté noyau

    [PRSC cs e x1] : l'état de reprise du consommateur ([W2N curp = 1], [UEnv] de [cfgP1]) au [pc] [e] ([x1]) avec tous les faits de
    [NextRound] ; [ECONC e x1] : l'[ecall] précédent, au [pc] [e], d'état réduit [s_e] ([EcallLink s_e me]) : le contrat par mémoire pour
    toute mémoire de CompCert confinée à la région du processus 1, et la valeur rendue [a1 = Wspec ...] ([qs0] est la file avant l'[ecall]).
    [consumer_round_nm] : de la reprise après [sys_recv] (0x3068) avec [a1 = 0xFFFFFFFF] (pas de message) jusqu'à la reprise après
    [sys_yield] (0x3078).  [consumer_round_back] : de la reprise après [sys_yield] à la reprise après [sys_recv] (0x3068) ; [a1] y est
    [Wspec ...] : le noyau ne rend 0xFFFFFFFF que si la file est vide, ce que ces théorèmes ne démontrent pas (hypothèse [NM]).
    [consumer_rounds_nm] : n tours sous l'hypothèse que chaque [sys_recv] rend 0xFFFFFFFF. *)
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
Require Import t8.T8EcallFirstProdBootEnv t8.T8EcallFirstProd t8.T8LinkPriv10 t8.T8LinkPriv11 t8.T8LinkSegMain5 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain9 t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallLinkFinal t8.T8LinkLoop1 t8.T8LinkLoop2 t8.T8ExecOutCongr t8.T8EcallLinkAsm.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

Definition PRSC (cs : CS) (e x1 : Z) (s2 : MPrivMachine) : Prop :=
  exists curp ctxs qs R m2 mc2 h22,
    s2 = sP m2 mc2 (of_hw h22) User /\ Dyn imgP curp ctxs qs R m2 mc2 h22 /\ PmpAny h22 /\ UHi (RiscvMachine.getMem m2) /\
    RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4) /\
    USt3 (RiscvMachine.getPc m2) (getReg (RiscvMachine.getRegs m2) 1) (getReg (RiscvMachine.getRegs m2) 8) /\
    CtxAll (pr_npn imgP) ctxs /\ PmpPc (RiscvMachine.getPc m2) h22 /\ AbsRun imgP cs (cs_of curp ctxs qs) /\
    W2N curp = 1%nat /\ DiffInv ctxs /\
    UEnv (h_pmpcfg0 h22) (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) h22 /\
    (forall x, DomU x -> map.get (RiscvMachine.getMem m2) x <> None) /\
    pc (reduce m2) = ZToReg e /\ getr (reduce m2) 1 = ZToReg x1.

Definition ECONC (e x1 : Z) (sE : st) (s2 : MPrivMachine) : Prop :=
  exists m2 mc2 h22 me qs0, s2 = sP m2 mc2 (of_hw h22) User /\ EcallLink sE me /\ pc sE = ZToReg e /\
    getr sE 1 = ZToReg x1 /\
    getReg (RiscvMachine.getRegs m2) 11 =
      Wspec imgP 1%nat qs0 (getReg (RiscvMachine.getRegs me) 11) (getReg (RiscvMachine.getRegs me) 17) (getReg (RiscvMachine.getRegs me) 10) /\
    forall (addr : compcert.common.Values.block -> Z -> Z) (mm : compcert.common.Memory.Mem.mem),
      Confined (fun a => OwnSt cfgP1 a \/ CodeReg a) addr mm ->
      ecall_contract_at addr mm sE (getReg (RiscvMachine.getRegs m2) 11) (reduce m2).

Definition NM (s2 : MPrivMachine) : Prop :=
  exists m2 mc2 h22, s2 = sP m2 mc2 (of_hw h22) User /\ getReg (RiscvMachine.getRegs m2) 11 = ZToReg (-1).

Theorem round_close_cons cs curp ctxs qs (R : mem32 -> Prop) (m0 : RiscvMachine.RiscvMachine) (mc0 : Platform.MetricLogging.MetricLog) (h0 : HW) (s : st) (me : RiscvMachine.RiscvMachine) (s2 : MPrivMachine) (c1 : Z) (e0 x1 : Z)
  (Hl : EcallLink s me) (Hex : ExecOut imgP (h_pmpcfg0 h0) (W2N curp) qs me s2 c1)
  (HN : NextRound imgP cs curp ctxs s2) (HDI : DiffInv ctxs) (Hw0 : W2N curp = 1%nat)
  (Hps : pc s = ZToReg e0) (H1s : getr s 1 = ZToReg x1) (Hcfg : h_pmpcfg0 h0 = cfgP1) :
  PRSC cs (e0 + 4) x1 s2 /\ ECONC e0 x1 s s2.
Proof.
  destruct HN as (curp2 & ctxs2 & qs2 & R2 & m2r & mc2r & h22r & Es & HD2 & Hpa2 & Huh2 & Hnpc2 & Hus2 & Hca2 & Hpp2 & Hab2 & Hw2 & HDI2).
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
  refine (conj Es (conj HD2 (conj Hpa2 (conj Huh2 (conj Hnpc2 (conj Hus2 (conj Hca2 (conj Hpp2 (conj Hab2 (conj _ (conj _ (conj HE2 (conj Hdom2r (conj _ _)))))))))))))).
  - rewrite Hw2. exact Hw0.
  - exact (HDI2 HDI).
  - rewrite Hp0, Hps. rewrite zadd_zreg. reflexivity.
  - unfold getr. rewrite (Hr0 1 ltac:(unfold MB; lia) ltac:(lia)). exact H1s.
Qed.

Theorem round_seg_cons cs curp ctxs qs R m2 mc2 h22
  (HD : Dyn imgP curp ctxs qs R m2 mc2 h22) (Hpa : PmpAny h22) (Huh : UHi (RiscvMachine.getMem m2))
  (Hnpc : RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4))
  (Hus : USt3 (RiscvMachine.getPc m2) (getReg (RiscvMachine.getRegs m2) 1) (getReg (RiscvMachine.getRegs m2) 8))
  (Hca : CtxAll (pr_npn imgP) ctxs) (Hpp : PmpPc (RiscvMachine.getPc m2) h22) (Hab : AbsRun imgP cs (cs_of curp ctxs qs))
  (HDI : DiffInv ctxs) (Hw0 : W2N curp = 1%nat)
  (Hcfg : h_pmpcfg0 h22 = cfgP1)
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
  runsToNonDet.runsTo XS (sP m2 mc2 (of_hw h22) User) (fun s3 => PRSC cs (e + 4) x1 s3 /\ ECONC e x1 s'' s3).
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
  pose proof (round_gen cs curp ctxs qs R m2 mc2 h22 HD Hpa Huh Hnpc Hus Hca Hpp Hab Hdiff Hok2 s'' n mu mcu DS HUm R'' Hf Hal Hz) as RG.
  eapply runsToNonDet.runsTo_weaken; [exact RG|].
  intros s3 (me & mce & Hl & (c1 & Hex) & HN).
  exact (round_close_cons cs curp ctxs qs R m2 mc2 h22 s'' me s3 c1 e x1 Hl Hex HN HDI Hw0 Hpc' H1 Hcfg).
Qed.

Theorem consumer_round_nm cs s2 :
  PRSC cs 0x3068 0x3030 s2 -> NM s2 -> runsToNonDet.runsTo XS s2 (fun s3 => PRSC cs 0x3078 0x304c s3 /\
    ECONC 0x3074 0x304c (fredR Lcnm (reduce (getMachine (mpbase s2)))) s3).
Proof.
  intros (curp & ctxs & qs & R & m2 & mc2 & h22 & Es & HD & Hpa & Huh & Hnpc & Hus & Hca & Hpp & Hab & Hw0 & HDI & HE & Hdom & Hpcr & H1)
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
  exact (round_seg_cons cs curp ctxs qs R m2 mc2 h22 HD Hpa Huh Hnpc Hus Hca Hpp Hab HDI Hw0 Hcfg 6 mp' _ 0x3074 0x304c Hd HMC Hinv R' Hz Hpc' H1' Hfet).
Qed.

Theorem consumer_round_back cs s2 :
  PRSC cs 0x3078 0x304c s2 -> runsToNonDet.runsTo XS s2 (fun s3 => PRSC cs 0x3068 0x3030 s3 /\
    ECONC 0x3064 0x3030 (fredR Lcback (reduce (getMachine (mpbase s2)))) s3).
Proof.
  intros (curp & ctxs & qs & R & m2 & mc2 & h22 & Es & HD & Hpa & Huh & Hnpc & Hus & Hca & Hpp & Hab & Hw0 & HDI & HE & Hdom & Hpcr & H1).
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
  subst s''.
  exact (round_seg_cons cs curp ctxs qs R m2 mc2 h22 HD Hpa Huh Hnpc Hus Hca Hpp Hab HDI Hw0 Hcfg 6 mp' _ 0x3064 0x3030 Hd HMC Hinv R' Hz Hpc' H1' Hfet).
Qed.

Theorem consumer_round_nm_full cs s2 :
  PRSC cs 0x3068 0x3030 s2 -> NM s2 ->
  runsToNonDet.runsTo XS s2 (fun s4 => PRSC cs 0x3068 0x3030 s4 /\
    exists mid, ECONC 0x3074 0x304c (fredR Lcnm (reduce (getMachine (mpbase s2)))) mid /\ PRSC cs 0x3078 0x304c mid /\
      ECONC 0x3064 0x3030 (fredR Lcback (reduce (getMachine (mpbase mid)))) s4).
Proof.
  intros H HN. eapply runsToNonDet.runsTo_trans; [exact (consumer_round_nm cs s2 H HN)|].
  intros mid Hmid. eapply runsToNonDet.runsTo_weaken; [exact (consumer_round_back cs mid (proj1 Hmid))|].
  intros s4 (H4 & E4). exact (conj H4 (ex_intro _ mid (conj (proj2 Hmid) (conj (proj1 Hmid) E4)))).
Qed.

(** [Hq] (chaque [ecall] de [sys_recv] rend 0xFFFFFFFF, c'est-à-dire « aucun message ») est une hypothèse explicite de ce seul chemin
    sans message : elle est FAUSSE dans l'exécution réelle dès qu'un message est en file pour le consommateur (le noyau rend alors le
    message, [NM] ne tient pas) ; le théorème ne couvre donc que les exécutions où la file reste vide à chaque réception. Le chemin
    avec message n'a pas de sémantique CompCert (docs/t8-plan.md, [sw_vint_stuck]). *)
Theorem consumer_rounds_nm cs (Hq : forall sE s, ECONC 0x3064 0x3030 sE s -> NM s) (n : nat) s2 :
  PRSC cs 0x3068 0x3030 s2 -> NM s2 -> runsToNonDet.runsTo XS s2 (fun s => PRSC cs 0x3068 0x3030 s /\ NM s).
Proof.
  revert s2. induction n as [|n IH]; intros s2 H HN.
  - apply runsToNonDet.runsToDone. exact (conj H HN).
  - eapply runsToNonDet.runsTo_trans; [exact (consumer_round_nm_full cs s2 H HN)|].
    intros s4 (H4 & mid & _ & _ & E4). exact (IH s4 H4 (Hq _ s4 E4)).
Qed.

Print Assumptions round_close_cons.
Print Assumptions round_seg_cons.
Print Assumptions consumer_round_nm.
Print Assumptions consumer_round_back.
Print Assumptions consumer_round_nm_full.
Print Assumptions consumer_rounds_nm.
