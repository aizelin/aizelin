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
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).


Require Import t8.T8EcallFirstProdFinal t8.T8ExtConf t8.T8End t8.T8RunsToDet t8.T8EndT t8.T8EcallProd t8.T8EcallFirstProd t8.T8EcallFirstProdBootEnv t8.T8LinkPriv6 t8.T8LinkPriv10 t8.T8LinkPriv11 t8.T8TrapEntry t8.T8EcallStep t8.T8LinkSegMain5
  t8.T8LinkSegModes t8.T8LinkSegModesC t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallLinkFinal t8.T8KernelSpU t8.T8LinkCrt0 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain8 t8.T8LinkSegMain9 t8.T8LinkSegMain10 t8.T8LinkLoop1 t8.T8LinkLoop2 t8.T8LinkLoop3 t8.T8ExecOutCongr t8.T8EcallLinkAsm t8.T8EcallProd t8.T8RoundGen t8.T8EcallFirstRegs t8.T8LinkPriv t8.T8LinkPriv4 t8.T8LinkPriv7 t8.T8LinkPriv8 t8.T8LinkDet t8.T8LinkSegMain t8.T8LinkSegMain2 t8.T8LinkSegMain3 t8.T8LinkSegMain6 t8.T8LinkSegMain9 t8.T8Rz t8.T8LinkSegRz.
Require Import t8.T8RoundSim t8.T8StepsRed t8.T8LoopRound t8.T8Link t8.T8ConfRun t8.T8Prod t8.T8Producer t8.T8Conf.

(** * T8 : le contrat de chaque [ecall] du producteur, gardé dans l'état de reprise

    [ECON e k x1 s2] : l'état de reprise [s2] vient d'un [ecall] au [pc] [e] dont l'état réduit [s_e] vérifie [EcallLink s_e me],
    [pc s_e = e], [x8 = k], [x1 = x1] et, pour toute mémoire de CompCert [mm] confinée à la région du processus 0
    ([Confined (OwnSt cfgP0 ∪ CodeReg)]), le contrat par mémoire [ecall_contract_at addr mm s_e a1 (reduce m2)].
    C'est le contrat que la simulation consomme à chaque [ecall] ([stepsEc]) ; [PRS] l'avait perdu.
    [round_full_con] : une ronde (le [yield], puis l'envoi) garde les deux contrats.
    [econ_mD] : avec [T8ConfRun.confined_mD], le contrat sur la mémoire de CompCert [mD] de la boucle du producteur. *)

Definition ECON (e k x1 : Z) (sE : st) (s2 : MPrivMachine) : Prop :=
  exists m2 mc2 h22 me, s2 = sP m2 mc2 (of_hw h22) User /\ EcallLink sE me /\ pc sE = ZToReg e /\
    getr sE 8 = ZToReg k /\ getr sE 1 = ZToReg x1 /\
    forall (addr : compcert.common.Values.block -> Z -> Z) (mm : compcert.common.Memory.Mem.mem),
      Confined (fun a => OwnSt cfgP0 a \/ CodeReg a) addr mm ->
      ecall_contract_at addr mm sE (getReg (RiscvMachine.getRegs m2) 11) (reduce m2).

Theorem round_close_con cs curp ctxs qs (R : mem32 -> Prop) (m0 : RiscvMachine.RiscvMachine) (mc0 : Platform.MetricLogging.MetricLog) (h0 : HW) (s : st) (me : RiscvMachine.RiscvMachine) (s2 : MPrivMachine) (c1 : Z) (e0 x1 k : Z)
  (Hl : EcallLink s me) (Hex : ExecOut imgP (h_pmpcfg0 h0) (W2N curp) qs me s2 c1)
  (HN : NextRound imgP cs curp ctxs s2) (HDI : DiffInv ctxs) (Hw0 : W2N curp = 0%nat)
  (Hps : pc s = ZToReg e0) (H8s : getr s 8 = ZToReg k) (H1s : getr s 1 = ZToReg x1) (Hcfg : h_pmpcfg0 h0 = cfgP0) :
  PRS cs (e0 + 4) x1 k s2 /\ ECON e0 k x1 s s2.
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
  assert (Hec : ECON e0 k x1 s s2).
  { exists m2, mc2r, h22r, me.
    refine (conj Es (conj Hl (conj Hps (conj H8s (conj H1s _))))).
    intros addr mm Cf. apply Hcon. rewrite Hcfg. exact Cf. }
  refine (conj _ Hec).
  exists curp2, ctxs2, qs2, R2, m2, mc2r, h22r.
  refine (conj Es (conj HD2 (conj Hpa2 (conj Huh2 (conj Hnpc2 (conj Hus2 (conj Hca2 (conj Hpp2 (conj Hab2 (conj _ (conj _ (conj HE2 (conj Hdom2r (conj _ (conj _ _))))))))))))))).
  - rewrite Hw2. exact Hw0.
  - exact (HDI2 HDI).
  - rewrite Hp0, Hps. rewrite zadd_zreg. reflexivity.
  - unfold getr. rewrite (Hr0 8 ltac:(unfold MB; lia) ltac:(lia)). exact H8s.
  - unfold getr. rewrite (Hr0 1 ltac:(unfold MB; lia) ltac:(lia)). exact H1s.
Qed.

Theorem round_seg_con cs curp ctxs qs R m2 mc2 h22
  (HD : Dyn imgP curp ctxs qs R m2 mc2 h22) (Hpa : PmpAny h22) (Huh : UHi (RiscvMachine.getMem m2))
  (Hnpc : RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4))
  (Hus : USt3 (RiscvMachine.getPc m2) (getReg (RiscvMachine.getRegs m2) 1) (getReg (RiscvMachine.getRegs m2) 8))
  (Hca : CtxAll (pr_npn imgP) ctxs) (Hpp : PmpPc (RiscvMachine.getPc m2) h22) (Hab : AbsRun imgP cs (cs_of curp ctxs qs))
  (HDI : DiffInv ctxs) (Hw0 : W2N curp = 0%nat)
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
  runsToNonDet.runsTo XS (sP m2 mc2 (of_hw h22) User) (fun s3 => PRS cs (e + 4) x1 k' s3 /\ ECON e k' x1 s'' s3).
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
  exact (round_close_con cs curp ctxs qs R m2 mc2 h22 s'' me s3 c1 e x1 k' Hl Hex HN HDI Hw0 Hpc' H8 H1 Hcfg).
Qed.

Theorem round_yield_con cs k (Hk : 0 <= k <= 19) s2 :
  PRS cs 0x2078 0x2048 k s2 -> runsToNonDet.runsTo XS s2 (fun s3 => PRS cs 0x2098 0x206c (nxt k) s3 /\ ECON 0x2094 (nxt k) 0x206c (fredR (Lsr (Z.eqb k 19)) (reduce (getMachine (mpbase s2)))) s3).
Proof.
  intros (curp & ctxs & qs & R & m2 & mc2 & h22 & Es & HD & Hpa & Huh & Hnpc & Hus & Hca & Hpp & Hab & Hw0 & HDI & HE & Hdom & Hpcr & H8 & H1).
  subst s2.
  assert (Hpc : RiscvMachine.getPc m2 = pcZ 0x2078) by (unfold reduce in Hpcr; cbn [pc] in Hpcr; exact Hpcr).
  assert (Hcfg : h_pmpcfg0 h22 = cfgP0).
  { apply (proj1 (proj2 Hpp)). rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
  assert (Hnpc' : RiscvMachine.getNextPc m2 = Utility.add (RiscvMachine.getPc m2) (ZToReg 4)) by exact Hnpc.
  assert (Hfet : forall mp0 : MPrivMachine, RiscvMachine.getPc (getMachine (mpbase mp0)) = ZToReg 0x2094 ->
            code_inv (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) mp0 ->
            ufetchable h22 (RiscvMachine.getPc (getMachine (mpbase mp0))) (RiscvMachine.getMem (getMachine (mpbase mp0)))
              (RiscvMachine.getXAddrs (getMachine (mpbase mp0))) (CSRInstruction Ecall) /\
            Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase mp0))) mod 4 = 0)
    by (intros mp0 Hp Hi; exact (ufetchable_ecall_yield m2 (h_pmpcfg0 h22) h22 mp0 HE Hcfg Hi Hp)).
  destruct (Z.eq_dec k 19) as [E19 | N19].
  - subst k.
    destruct (segment_loop_z m2 (h_pmpcfg0 h22) h22 mc2 HE Hcfg Hpc Hnpc' H1 H8 ltac:(vm_compute; reflexivity))
      as (mp' & s'' & Hd & HMC & Hinv & R' & Hpc' & H17 & H1' & H8' & Hz & HeqS).
    subst s''.
    replace (nxt 19) with 0 by (unfold nxt; reflexivity).
    exact (round_seg_con cs curp ctxs qs R m2 mc2 h22 HD Hpa Huh Hnpc Hus Hca Hpp Hab HDI Hw0 Hcfg 9 mp' _ 0x2094 0 0x206c Hd HMC Hinv R' Hz Hpc' H8' H1' Hfet).
  - assert (Hk18 : 0 <= k <= 18) by lia.
    assert (Hv := bytes_nz (Z.to_nat k) ltac:(lia)).
    replace (S (Z.to_nat k)) with (Z.to_nat (k + 1)) in Hv by lia.
    destruct (segment_loop_nz m2 (h_pmpcfg0 h22) h22 mc2 k _ HE Hcfg Hk18 Hv Hpc Hnpc' H1 H8 eq_refl)
      as (mp' & s'' & Hd & HMC & Hinv & R' & Hpc' & H17 & H1' & H8' & Hz & HeqS).
    subst s''.
    rewrite (proj2 (Z.eqb_neq k 19) N19).
    replace (nxt k) with (k + 1) by (unfold nxt; apply Z.eqb_neq in N19; destruct (Z.eqb k 19) eqn:E; [congruence | reflexivity]).
    exact (round_seg_con cs curp ctxs qs R m2 mc2 h22 HD Hpa Huh Hnpc Hus Hca Hpp Hab HDI Hw0 Hcfg 10 mp' _ 0x2094 (k + 1) 0x206c Hd HMC Hinv R' Hz Hpc' H8' H1' Hfet).
Qed.

Theorem round_send_con cs k (Hk : 0 <= k <= 19) s2 :
  PRS cs 0x2098 0x206c k s2 -> runsToNonDet.runsTo XS s2 (fun s3 => PRS cs 0x2078 0x2048 k s3 /\ ECON 0x2074 k 0x2048 (fredR Lyr (reduce (getMachine (mpbase s2)))) s3).
Proof.
  intros (curp & ctxs & qs & R & m2 & mc2 & h22 & Es & HD & Hpa & Huh & Hnpc & Hus & Hca & Hpp & Hab & Hw0 & HDI & HE & Hdom & Hpcr & H8 & H1).
  subst s2.
  assert (Hpc : RiscvMachine.getPc m2 = pcZ 0x2098) by (unfold reduce in Hpcr; cbn [pc] in Hpcr; exact Hpcr).
  assert (Hcfg : h_pmpcfg0 h22 = cfgP0).
  { apply (proj1 (proj2 Hpp)). rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
  assert (Hnpc' : RiscvMachine.getNextPc m2 = Utility.add (RiscvMachine.getPc m2) (ZToReg 4)) by exact Hnpc.
  assert (Hfet : forall mp0 : MPrivMachine, RiscvMachine.getPc (getMachine (mpbase mp0)) = ZToReg 0x2074 ->
            code_inv (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) mp0 ->
            ufetchable h22 (RiscvMachine.getPc (getMachine (mpbase mp0))) (RiscvMachine.getMem (getMachine (mpbase mp0)))
              (RiscvMachine.getXAddrs (getMachine (mpbase mp0))) (CSRInstruction Ecall) /\
            Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase mp0))) mod 4 = 0)
    by (intros mp0 Hp Hi; exact (ufetchable_ecall_prod m2 (h_pmpcfg0 h22) h22 mp0 HE Hcfg Hi Hp)).
  destruct (segment_yield_back m2 (h_pmpcfg0 h22) h22 mc2 k HE Hcfg Hk Hpc Hnpc' H1 H8)
    as (mp' & s'' & Hd & HMC & Hinv & R' & Hpc' & H17 & H8' & H1' & Hz & HeqS).
  subst s''.
  exact (round_seg_con cs curp ctxs qs R m2 mc2 h22 HD Hpa Huh Hnpc Hus Hca Hpp Hab HDI Hw0 Hcfg 9 mp' _ 0x2074 k 0x2048 Hd HMC Hinv R' Hz Hpc' H8' H1' Hfet).
Qed.

Definition LAST (cs : CS) (k : Z) (s2 s : MPrivMachine) : Prop :=
  exists mid, ECON 0x2094 (nxt k) 0x206c (fredR (Lsr (Z.eqb k 19)) (reduce (getMachine (mpbase s2)))) mid /\
    PRS cs 0x2098 0x206c (nxt k) mid /\
    ECON 0x2074 (nxt k) 0x2048 (fredR Lyr (reduce (getMachine (mpbase mid)))) s.

Theorem round_full_con cs k (Hk : 0 <= k <= 19) s2 :
  PRS cs 0x2078 0x2048 k s2 -> runsToNonDet.runsTo XS s2 (fun s4 => PRS cs 0x2078 0x2048 (nxt k) s4 /\ LAST cs k s2 s4).
Proof.
  intros H. eapply runsToNonDet.runsTo_trans; [exact (round_yield_con cs k Hk s2 H)|].
  intros mid Hmid. eapply runsToNonDet.runsTo_weaken; [exact (round_send_con cs (nxt k) (nxt_range k Hk) mid (proj1 Hmid))|].
  intros s4 (H4 & E4). exact (conj H4 (ex_intro _ mid (conj (proj2 Hmid) (conj (proj1 Hmid) E4)))).
Qed.

Definition LD (cs : CS) (n : nat) (k : Z) (s : MPrivMachine) : Prop :=
  match n with O => True | S _ => exists kl s2l, PRS cs 0x2078 0x2048 kl s2l /\ nxtn n k = nxt kl /\ LAST cs kl s2l s end.

Theorem loop_rounds_con cs n : forall k, 0 <= k <= 19 -> forall s2,
  PRS cs 0x2078 0x2048 k s2 -> runsToNonDet.runsTo XS s2 (fun s => PRS cs 0x2078 0x2048 (nxtn n k) s /\ LD cs n k s).
Proof.
  induction n as [|n IH]; intros k Hk s2 H.
  - cbn. apply runsToNonDet.runsToDone. exact (conj H I).
  - destruct n as [|n].
    + eapply runsToNonDet.runsTo_weaken; [exact (round_full_con cs k Hk s2 H)|].
      intros s4 (H4 & L4). exact (conj H4 (ex_intro _ k (ex_intro _ s2 (conj H (conj eq_refl L4))))).
    + eapply runsToNonDet.runsTo_trans.
      * eapply runsToNonDet.runsTo_weaken; [exact (round_full_con cs k Hk s2 H)|]. intros s4 (H4 & _). exact H4.
      * intros mid Hmid. exact (IH (nxt k) (nxt_range k Hk) mid Hmid).
Qed.

Theorem producer_rounds_con (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    exists s' mu mcu t,
      DetSteps XS 16 (G0 m mc h2) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) /\
      TrapState h2 (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) t /\
      EcallLink s' mu /\ RiscvMachine.getPc mu = ZToReg 0x2074 /\
      forall n, runsToNonDet.runsTo XS t (fun s => PRS (cs_of (Wd 0) ctxs_img qs_img) 0x2078 0x2048 (nxtn n 0) s /\ LD (cs_of (Wd 0) ctxs_img qs_img) n 0 s).
Proof.
  intros Hok DB Hhi s0 Hs0.
  destruct (ecall_first_resume_regs mb h Hok DB Hhi s0 Hs0)
    as (m & mc & h2 & Hs & HD & s' & mu & mcu & t & DS & TS & Hl & Hpc & H8s & H1s & EqS & HU0 & Hpc0 & Hcfg0 & Hrun).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  exists s', mu, mcu, t. refine (conj DS (conj TS (conj Hl (conj Hpc _)))).
  intros n.
  eapply runsToNonDet.runsTo_trans; [exact Hrun|].
  intros s2 (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h22 & Es & HD2 & Hnpc2 & HE2 & Hdom & Hl2 & Hpc2s & H8r & H1r
             & Hpa2 & Huh2 & Hus2 & Hca2 & Hpp2 & Hab2 & Hw2 & HDI2 & Hcon).
  eapply (loop_rounds_con _ n 0 ltac:(lia)).
  exists curp2, ctxs2, qs2, R2, m2, mc2, h22.
  exact (conj Es (conj HD2 (conj Hpa2 (conj Huh2 (conj Hnpc2 (conj Hus2 (conj Hca2 (conj Hpp2 (conj Hab2 (conj Hw2 (conj HDI2 (conj HE2 (conj Hdom (conj Hpc2s (conj H8r H1r))))))))))))))).
Qed.


Lemma econ_mD (Hp : Archi.ptr64 = false) (m0 : compcert.common.Memory.Mem.mem) (Hm0 : compcert.common.Globalenvs.Genv.init_mem (T8Prod.prog Hp) = Some m0)
  e k x1 sE s2 : ECON e k x1 sE s2 ->
  exists m2 mc2 h22 me, s2 = sP m2 mc2 (of_hw h22) User /\ EcallLink sE me /\ pc sE = ZToReg e /\
    getr sE 8 = ZToReg k /\ getr sE 1 = ZToReg x1 /\
    ecall_contract_at (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) (T8Prod.mD m0) sE
      (getReg (RiscvMachine.getRegs m2) 11) (reduce m2).
Proof.
  intros (m2 & mc2 & h22 & me & E & Hl & Hp1 & H8 & H1 & Hc).
  exists m2, mc2, h22, me. refine (conj E (conj Hl (conj Hp1 (conj H8 (conj H1 _))))).
  exact (Hc _ _ (confined_mD Hp m0 Hm0)).
Qed.

Print Assumptions round_close_con.
Print Assumptions round_seg_con.
Print Assumptions round_yield_con.
Print Assumptions round_send_con.
Print Assumptions round_full_con.
Print Assumptions loop_rounds_con.
Print Assumptions producer_rounds_con.
Print Assumptions econ_mD.
