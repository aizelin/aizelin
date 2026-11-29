(** * T8 : la premiere reprise reelle du consommateur du relais est NM (file 1 vide)

    Du demarrage de l image, le premier [sys_recv] du consommateur (endpoint 1, source le relais) rend 0xFFFFFFFF : le producteur a enfile son premier octet dans la file 0 (destination le relais), la file 1 est vide ([kernel_switch_first_user_q]). L hypothese [Hq] de [T8ConsSimEnd.loop_rounds_simx_c] est donc VRAIE a la premiere reprise ([consumer_first_recv_nm]) ; sur la variante a deux processus elle etait fausse des cette reprise. *)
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
Require Import t8.T8ConsRound t8.T8KernelSp KTwoRun t8.T8StepsRed.
Require Import t8.T8KernelQ.
Require KHwOut.
Local Notation word := (bits 32).

Definition ECONW (qs : list (list word * list word)) (e x1 : Z) (sE : st) (s2 : MPrivMachine) : Prop :=
  exists m2 mc2 h22 me, s2 = sP m2 mc2 (of_hw h22) User /\ EcallLink sE me /\ pc sE = ZToReg e /\ getr sE 1 = ZToReg x1 /\
    getReg (RiscvMachine.getRegs m2) 11 =
      Wspec imgP 1%nat qs (getReg (RiscvMachine.getRegs me) 11) (getReg (RiscvMachine.getRegs me) 17) (getReg (RiscvMachine.getRegs me) 10).

Lemma econw_of (qs : list (list word * list word)) (curp : word) (h0 : HW) (s : st) (me : RiscvMachine.RiscvMachine) (s2 : MPrivMachine) (c1 : Z) (e0 x1 : Z) :
  EcallLink s me -> ExecOut imgP (h_pmpcfg0 h0) (W2N curp) qs me s2 c1 -> W2N curp = 1%nat -> pc s = ZToReg e0 -> getr s 1 = ZToReg x1 -> ECONW qs e0 x1 s s2.
Proof.
  intros Hl Hex Hw0 Hps H1s.
  destruct Hex as (m2 & mc2 & h22 & Hs2 & Hr & Hsp & Hpc2 & Hmem & Hcode & Hdisj & Hdom & Hw).
  exists m2, mc2, h22, me. refine (conj Hs2 (conj Hl (conj Hps (conj H1s _)))). rewrite Hw, Hw0. reflexivity.
Qed.

Theorem round_seg_consq cs curp ctxs qs R m2 mc2 h22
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
  runsToNonDet.runsTo XS (sP m2 mc2 (of_hw h22) User) (fun s3 => PRSC cs (e + 4) x1 s3 /\ ECONC e x1 s'' s3 /\ ECONW qs e x1 s'' s3).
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
  pose proof (round_close_cons cs curp ctxs qs R m2 mc2 h22 s'' me s3 c1 e x1 Hl Hex HN HDI Hw0 Hpc' H1 Hcfg) as RC.
  exact (conj (proj1 RC) (conj (proj2 RC) (econw_of qs curp h22 s'' me s3 c1 e x1 Hl Hex Hw0 Hpc' H1))).
Qed.

Lemma cons_tail_regs (u1 : st) :
  getr (fold_left (fun s i => redS i s) [Addi 10 0 1; Jal 1 48; Addi 11 0 (-1); Addi 17 0 2] u1) 10 = ZToReg 1.
Proof. vm_compute. reflexivity. Qed.

Lemma cons_tail_regs11 (u1 : st) :
  getr (fold_left (fun s i => redS i s) [Addi 10 0 1; Jal 1 48; Addi 11 0 (-1); Addi 17 0 2] u1) 11 = ZToReg (-1).
Proof. vm_compute. reflexivity. Qed.

(** Le consommateur du relais reçoit sur l endpoint 1 (source le relais, destination le consommateur) : tant que la file 1 est vide,
    le noyau laisse [a1] inchange. *)
Lemma wspec_cons_first (qs1 : list (list word * list word)) (a : word) (Hq : KOut.q1of qs1 = []) :
  Wspec imgP 1%nat qs1 a (ZToReg 2 : word) (ZToReg 1 : word) = a.
Proof.
  unfold Wspec.
  replace (andb (Z.eqb (Zmod.unsigned (ZToReg 2 : word)) 2) (Nat.ltb (W2N (ZToReg 1 : word)) (pr_nen imgP))) with true by (vm_compute; reflexivity).
  replace (Nat.eqb (W2N (nth (W2N (ZToReg 1 : word)) (pr_dsts imgP) (bits.of_Z 32 0))) (W2N (nth 1%nat (pr_doms imgP) (bits.of_Z 32 0)))) with true
    by (vm_compute; reflexivity).
  replace (W2N (ZToReg 1 : word)) with 1%nat by (vm_compute; reflexivity).
  unfold KOut.q1of in Hq. rewrite Hq. reflexivity.
Qed.

Theorem consumer_first_recv_nm (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\
    runsToNonDet.runsTo XS s0 (fun s3 => PRSC (cs_of (Wd 0) ctxs_img qs_img) 0x3068 0x3030 s3 /\
      (exists sE, ECONC 0x3064 0x3030 sE s3) /\ NM s3).
Proof.
  intros Hok DB Hhi s0 Hs0.
  destruct (kernel_switch_first_user_q mb h Hok DB Hhi s0 Hs0) as (m & mc & h2 & Hs & HD & HR).
  exists m, mc, h2. refine (conj Hs _).
  eapply runsToNonDet.runsTo_trans; [exact HR|].
  intros s1 (curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & Es1 & HD1 & Hpa1 & Huh1 & Hnn1 & Hus1 & Hca1 & Hpp1 & Hab1 & E1 & Hpc1 & Hcfg1 & HDI1 & Hq0 & Hq1).
  subst s1.
  pose proof (UEnv_of_Dyn imgP curp1 ctxs1 qs1 R1 m1 mc1 h21 (stat2_img E_pcode_ex) HD1 Huh1) as HE.
  rewrite Hcfg1 in HE.
  assert (Hpc : RiscvMachine.getPc m1 = pcZ 0x3000) by exact Hpc1.
  assert (Hnpc : RiscvMachine.getNextPc m1 = Utility.add (RiscvMachine.getPc m1) (ZToReg 4)) by exact Hnn1.
  destruct (segment_main_cons m1 cfgP1 h21 mc1 HE eq_refl Hpc Hnpc) as (mp' & s' & Hd & HMC & Hinv & Rp & Hpc' & H17s & Hz & Hx1 & Heq).
  assert (Hfet : forall mp0 : MPrivMachine, RiscvMachine.getPc (getMachine (mpbase mp0)) = ZToReg 0x3064 ->
            code_invC (RiscvMachine.getMem m1) (RiscvMachine.getXAddrs m1) mp0 ->
            ufetchable h21 (RiscvMachine.getPc (getMachine (mpbase mp0))) (RiscvMachine.getMem (getMachine (mpbase mp0)))
              (RiscvMachine.getXAddrs (getMachine (mpbase mp0))) (CSRInstruction Ecall) /\
            Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase mp0))) mod 4 = 0)
    by (intros mp0 Hp0 Hi; exact (ufetchable_ecall_cons m1 cfgP1 h21 mp0 HE eq_refl Hi Hp0)).
  assert (Hs'10 : getr s' 10 = ZToReg 1).
  { rewrite Heq.
    change [Auipc 2 20480; Addi 2 2 0; Jal 1 16; Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4; Addi 10 0 1; Jal 1 48; Addi 11 0 (-1); Addi 17 0 2]
      with (List.app [Auipc 2 20480; Addi 2 2 0; Jal 1 16; Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4] [Addi 10 0 1; Jal 1 48; Addi 11 0 (-1); Addi 17 0 2]).
    rewrite fold_left_app. exact (cons_tail_regs _). }
  assert (Hs'11 : getr s' 11 = ZToReg (-1)).
  { rewrite Heq.
    change [Auipc 2 20480; Addi 2 2 0; Jal 1 16; Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4; Addi 10 0 1; Jal 1 48; Addi 11 0 (-1); Addi 17 0 2]
      with (List.app [Auipc 2 20480; Addi 2 2 0; Jal 1 16; Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4] [Addi 10 0 1; Jal 1 48; Addi 11 0 (-1); Addi 17 0 2]).
    rewrite fold_left_app. exact (cons_tail_regs11 _). }
  eapply runsToNonDet.runsTo_weaken;
    [exact (round_seg_consq (cs_of (Wd 0) ctxs_img qs_img) curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1 Hpa1 Huh1 Hnn1 Hus1 Hca1 Hpp1 Hab1 HDI1 E1 Hcfg1
              11 mp' s' 0x3064 0x3030 Hd HMC Hinv Rp Hz Hpc' Hx1 Hfet)|].
  intros s3 (HP3 & Ec & Ew).
  refine (conj HP3 (conj (ex_intro _ s' Ec) _)).
  destruct Ew as (m2 & mc2 & h22 & me & Es & Hl & Hps & H1s & Hw).
  destruct Hl as ((n & Rm') & _). destruct Rm' as (Rr & _).
  assert (Hme17 : getReg (RiscvMachine.getRegs me) 17 = ZToReg 2) by exact (eq_trans (eq_sym (Rr 17 ltac:(lia))) H17s).
  assert (Hme10 : getReg (RiscvMachine.getRegs me) 10 = ZToReg 1) by exact (eq_trans (eq_sym (Rr 10 ltac:(lia))) Hs'10).
  assert (Hme11 : getReg (RiscvMachine.getRegs me) 11 = ZToReg (-1)) by exact (eq_trans (eq_sym (Rr 11 ltac:(lia))) Hs'11).
  rewrite Hme17, Hme10, (wspec_cons_first qs1 _ Hq1), Hme11 in Hw.
  exists m2, mc2, h22. exact (conj Es Hw).
Qed.

Print Assumptions consumer_first_recv_nm.
