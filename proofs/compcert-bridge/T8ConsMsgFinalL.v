(** * T8 : consommateur, theoreme final avec le journal (n = 0) : outlog 0 a la reprise 0x3068, outlog 1 apres le sw

    consumer_msg_final_log : consumer_msg_final, depuis un journal vide : le journal de la reprise est outlog 0 (T8ConsMsgLog, T8ConsMsgLogR : conservation par le segment et le tour ecall) et celui du trap de sys_yield est outlog 1 (forme de KHwOut.hw_output). *)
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
Require Import t8.T8ConsRound t8.T8KernelSp KTwoRun t8.T8StepsRed.
Require Import t8.T8KernelQ.
Require KHwOutCore.
Local Notation word := (bits 32).

Require Import t8.T8ConsSimRounds t8.T8ConsSimEnd t8.T8ConsQ t8.T8ConsMsgSimW t8.T8ConsMsgSim t8.T8ConsMsgFirst t8.T8ConsMsgOut t8.T8ConsMsgFinal.
Require Import t8.T8ConsMsgLog t8.T8ConsMsgLogR t8.T8EcallFirstSimC t8.T8RoundOk t8.T8RoundSimC.
Require Import t8.T8Cons t8.T8Consumer.
Require t8.T8Prod.
Require Import compcert.lib.Integers compcert.common.Globalenvs compcert.common.Memory.
Import ListNotations.
Local Open Scope Z_scope.

Section FinalL.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Cons.prog Hp) = Some m0.

(** [consumer_msg_final_log] : [consumer_msg_final] avec le journal : partant d'un journal vide, le journal à la reprise 0x3068 est
    [outlog 0] ([T8ConsMsgLogR] : le tour ecall et la phase utilisateur conservent le journal) et, au trap de l'[ecall] de [sys_yield]
    (0x3074), [outlog 1] : forme du journal de [KHwOut.hw_output]. *)
Theorem consumer_msg_final_log (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  RiscvMachine.getLog mb = [] ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\
    runsToNonDet.runsTo XS s0 (fun s3 =>
      (PRSC (cs_of (Wd 0) ctxs_img qs_img) 0x3068 0x3030 s3 /\
       getr (reduce (getMachine (mpbase s3))) 11 = ZToReg (Int.unsigned (T8Prod.kb 0)) /\
       exists R, RXD Hp m0 0 R /\ SIMSCm Hp m0 R (T8Prod.kb 0) s3 /\
         PostCm Hp m0 R (T8Prod.kb 0) (sw_state (redR (Jalr 0 1 0) (redR (Addi 10 11 0) (reduce (getMachine (mpbase s3)))))) /\
         getr (sw_state (redR (Jalr 0 1 0) (redR (Addi 10 11 0) (reduce (getMachine (mpbase s3)))))) 12 =
           Utility.sll (ZToReg (Int.unsigned (T8Prod.kb 0)) : word) 16) /\
      exists m2 mc2 h22, s3 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
        RiscvMachine.getLog m2 = KOut.outlog 0 /\
        UT s3 (TrapAt 0x3074 (fun r => CYieldRp r /\ getReg r 11 = ZToReg 268509196) (fun m x => UEnv cfgP1 m x h22)
                 (KOut.outlog 1) h22)).
Proof.
  intros Hok DB Hhi Hlog s0 Hs0.
  destruct (kernel_switch_first_user_log0 mb h Hok DB Hhi Hlog s0 Hs0) as (m & mc & h2 & Hs & HD & HR).
  exists m, mc, h2. refine (conj Hs _).
  eapply runsToNonDet.runsTo_trans; [exact HR|].
  intros s1 (curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & Es1 & HD1 & Hpa1 & Huh1 & Hnn1 & Hus1 & Hca1 & Hpp1 & Hab1 & E1 & Hpc1 & Hcfg1 & HDI1 & Hq0 & Hlog1).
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
  assert (Hs'10 : getr s' 10 = ZToReg 0).
  { rewrite Heq.
    change [Auipc 2 20480; Addi 2 2 0; Jal 1 16; Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4; Addi 10 0 0; Jal 1 48; Addi 11 0 (-1); Addi 17 0 2]
      with (List.app [Auipc 2 20480; Addi 2 2 0; Jal 1 16; Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4] [Addi 10 0 0; Jal 1 48; Addi 11 0 (-1); Addi 17 0 2]).
    rewrite fold_left_app. exact (cons_tail_regs _). }
  assert (Hpc0 : Utility.reg_eqb (RiscvMachine.getPc m1) (pcZ 0x3068) = false) by (rewrite Hpc; vm_compute; reflexivity).
  eapply runsToNonDet.runsTo_weaken;
    [exact (round_seg_consqL (cs_of (Wd 0) ctxs_img qs_img) curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1 Hpa1 Huh1 Hnn1 Hus1 Hca1 Hpp1 Hab1 HDI1 E1 Hcfg1 Hpc0
              11 mp' s' 0x3064 0x3030 Hd HMC Hinv Rp Hz Hpc' Hx1 Hfet)|].
  intros s3 (HP3 & Ec & Ew & Hlg).
  pose proof Ew as Ew0.
  destruct Ew as (m2 & mc2 & h22 & me & Es & Hl & Hps & H1s & Hw).
  destruct (prsc_regs _ _ _ _ HP3) as (Hpc3 & H13).
  assert (E4 : getMachine (mpbase s3) = m2) by (rewrite Es; reflexivity).
  pose proof HP3 as HP3c.
  destruct HP3c as (curp & ctxs & qs & R & m2p & mc2p & h22p & Esp & HDp & Hpap & Huhp & Hnnp & Husp & Hcap & Hppp & Habp & E1p & HDIp & HUp & Hdomp & Hpcp & H1p).
  assert (Hmeq : m2p = m2) by (rewrite <- E4; rewrite Esp; reflexivity).
  subst m2p.
  destruct Hl as ((n & Rm') & _). destruct Rm' as (Rr & _).
  assert (Hme17 : getReg (RiscvMachine.getRegs me) 17 = ZToReg 2).
  { exact (eq_trans (eq_sym (Rr 17 ltac:(lia))) H17s). }
  assert (Hme10 : getReg (RiscvMachine.getRegs me) 10 = ZToReg 0).
  { exact (eq_trans (eq_sym (Rr 10 ltac:(lia))) Hs'10). }
  rewrite Hme17, Hme10, (wspec_cons_head qs1 _ (msgw 0) [] Hq0) in Hw.
  assert (Hm : getReg (RiscvMachine.getRegs m2) 11 = ZToReg (Int.unsigned (T8Prod.kb 0))) by (rewrite Hw, kb0_msgw; reflexivity).
  destruct (econc_mC Hp m0 Hm0 _ _ _ _ Ec) as (m2c & mc2c & h22c & E3 & Cy).
  assert (Em : m2c = m2) by (rewrite Es in E3; exact (eq_sym (f_equal (fun x => getMachine (mpbase x)) E3))).
  subst m2c.
  rewrite Hm in Cy. rewrite Heq in Cy.
  destruct (cons_ecall_sim_real Hp m0 Hm0 m1 _ _ h21 HE Hpc (T8Prod.kb 0)) as (_ & Hs1).
  pose proof (Hs1 (reduce m2) Cy) as Hf.
  rewrite (step_redS_one (Addi 10 11 0) (reduce m2) _ I) in Hf. cbv beta in Hf.
  change (redS (Addi 10 11 0) (reduce m2)) with (redR (Addi 10 11 0) (reduce m2)) in Hf.
  assert (HB1 : getr (redR (Addi 10 11 0) (reduce m2)) 1 = ZToReg 0x3030).
  { rewrite x1_addi10. rewrite E4 in H13. exact H13. }
  rewrite (step_jalr_redRC _ 0x3030 (or_introl eq_refl) HB1) in Hf.
  assert (HX0 : RXD Hp m0 0 T8Cons.Q4)
    by exact (T8Cons.cprelude Hp m0 Hm0 0%nat T8Cons.Q4 (T8Cons.mC m0) ltac:(apply T8Run2.XO0)).
  assert (HSm : SIMSCm Hp m0 T8Cons.Q4 (T8Prod.kb 0) s3).
  { unfold SIMSCm. rewrite E4. exact (conj (T8Cons.PC4 Hp) Hf). }
  assert (H11 : getr (reduce (getMachine (mpbase s3))) 11 = ZToReg (Int.unsigned (T8Prod.kb 0))).
  { rewrite E4, getr_reduce11. exact Hm. }
  assert (Hlgm : RiscvMachine.getLog m2 = KOut.outlog 0).
  { unfold logOf in Hlg. rewrite E4 in Hlg. rewrite Hlg. exact Hlog1. }
  refine (conj (conj HP3 (conj H11 (ex_intro _ T8Cons.Q4 (conj HX0 (conj HSm (conj (msg_link Hp m0 T8Cons.Q4 (T8Prod.kb 0) kb0_ne_mone s3 HSm) _))))))
              (ex_intro _ m2 (ex_intro _ mc2p (ex_intro _ h22p (conj Esp (conj Hlgm _)))))).
  - rewrite sw_state_x12, getr10_after, E4, getr_reduce11, Hm. reflexivity.
  - assert (Hok2 : @hw_ok 32 h22p) by exact (dyn_hw_ok _ _ _ _ _ _ _ _ HDp).
    assert (Hpcb : RiscvMachine.getPc m2 = pcZ 0x3068) by exact Hpcp.
    assert (Hcfg : h_pmpcfg0 h22p = cfgP1).
    { destruct Hppp as (_ & Hp2). apply Hp2. rewrite Hpcb. vm_compute. intro E. discriminate E. }
    rewrite Hcfg in HUp.
    assert (Hv : getr (reduce m2) 11 = msgw 0) by (rewrite E4 in H11; rewrite H11; exact kb0_msgw).
    assert (Hv' : Utility.reg_eqb (msgw 0) (ZToReg (-1)) = false) by (rewrite <- kb0_msgw; exact kb0_reg_ne_m1).
    rewrite Esp.
    pose proof (cons_msg_out_b m2 h22p mc2p (msgw 0) Hok2 HUp Hpcb Hnnp H1p Hv Hv') as Hu.
    rewrite Hlgm in Hu. exact Hu.
Qed.

End FinalL.

Print Assumptions consumer_msg_final_log.
