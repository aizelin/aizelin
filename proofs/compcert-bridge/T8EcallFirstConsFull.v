(** * T8 : le premier [ecall] du consommateur, du démarrage de l'image au contrat du noyau

    [ecall_first_cons_full] : de l'état de départ de l'image, le noyau amène au premier état utilisateur du consommateur
    ([kernel_switch_first_user_di] : [Dyn] du processus 1, [DiffInv]) ; de là, le segment de 11 pas ([segment_main_cons] :
    crt0 (3), prologue de [main] (4), reste (4), [pc] 0x3064) donne [Rm DomU (start s') mu] et [Rz s'] ; et
    [ecall_prod_contract] (générique en le processus courant) fournit la machine de trappe [m] avec [EcallLink s' m], la reprise :
    [a1] vaut [Wspec] et, pour tout [EcallLink s'' m2], [ecall_contract_conf] de [s'] à [s''].  Même schéma que
    [T8EcallFirstProdFull.ecall_first_prod_full]. *)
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
  t8.T8LinkSegModes t8.T8LinkSegModesC t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8LinkConsB t8.T8LinkConsC1 t8.T8LinkConsC2 t8.T8LinkConsC3 t8.T8EcallLinkFinal t8.T8KernelSpU t8.T8KernelSwitchDi.

Theorem ecall_first_cons_full (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m0 mc0 h0, s0 = G0 m0 mc0 h0 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m0 mc0 h0 /\
    runsToNonDet.runsTo XS s0
      (fun s1 => exists m1 mc1 h21 qs1,
         s1 = mkMPrivMachine (mkMetricRiscvMachine m1 mc1) (of_hw h21) User /\
         exists s' mu mcu,
           DetSteps XS 11 s1 (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h21) User) /\
           Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU (start s') mu /\ Rz s' /\
           RiscvMachine.getPc mu = ZToReg 0x3064 /\
           exists t m mc,
             mpmode t = Machine /\ TrapState h21 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h21) User) t /\ EcallLink s' m /\
             runsToNonDet.runsTo XS t
               (fun s2 => exists m2 mc2 h22,
                  s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
                  (forall x, DomU x -> map.get (RiscvMachine.getMem m) x <> None /\ map.get (RiscvMachine.getMem m2) x <> None) /\
                  getReg (RiscvMachine.getRegs m2) 11 =
                    Wspec imgP 1 qs1 (getReg (RiscvMachine.getRegs m) 11) (getReg (RiscvMachine.getRegs m) 17)
                      (getReg (RiscvMachine.getRegs m) 10) /\
                  forall (addr : compcert.common.Values.block -> Z -> Z) (s'' : st),
                    EcallLink s'' m2 ->
                    ecall_contract_conf (Confined (fun a => OwnSt cfgP1 a \/ CodeReg a) addr) addr s'
                      (getReg (RiscvMachine.getRegs m2) 11) s'')).
Proof.
  intros Hok DB Hhi s0 Hs0.
  destruct (kernel_switch_first_user_di mb h Hok DB Hhi s0 Hs0) as (m & mc & h2 & Hs & HD & HR).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  eapply runsToNonDet.runsTo_weaken; [exact HR|].
  intros s1 (curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & Es1 & HD1 & Hpa1 & Huh1 & Hnn1 & Hus1 & Hca1 & Hpp1 & Hab1 & E1 & Hpc1 & Hcfg1 & Hdi).
  subst s1. exists m1, mc1, h21, qs1. refine (conj eq_refl _).
  pose proof (dyn_len imgP curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1) as (_ & Hlt).
  assert (Hlt2 : (W2N curp1 < 2)%nat) by (vm_compute in Hlt; exact Hlt).
  pose proof (UEnv_of_Dyn imgP curp1 ctxs1 qs1 R1 m1 mc1 h21 (stat2_img E_pcode_ex) HD1 Huh1) as UE.
  rewrite Hcfg1 in UE.
  assert (Hok2 : @hw_ok 32 h21) by exact (dyn_hw_ok _ _ _ _ _ _ _ _ HD1).
  assert (Hpc : RiscvMachine.getPc m1 = pcZ 0x3000) by exact Hpc1.
  assert (Hnpc : RiscvMachine.getNextPc m1 = Utility.add (RiscvMachine.getPc m1) (ZToReg 4)) by exact Hnn1.
  destruct (segment_main_cons m1 cfgP1 h21 mc1 UE eq_refl Hpc Hnpc) as (mp' & s' & Hd & HMC & Hinv & R & Hpc' & _ & Hz).
  destruct (mp_as_sP DomU h21 _ mp' R) as (mu & mcu & Hmp). subst mp'.
  pose proof (detsteps_runN 11 _ _ Hd) as DS.
  pose proof (modeRun_of_chain User 11 _ _ Hd HMC) as HU11.
  assert (Hpcm : RiscvMachine.getPc (getMachine (mpbase (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h21) User))) = ZToReg 0x3064).
  { destruct R as (Rm0 & _). destruct Rm0 as (_ & Hpp0 & _). cbn [pc start] in Hpp0. exact (eq_trans (eq_sym Hpp0) Hpc'). }
  destruct (ufetchable_ecall_cons m1 cfgP1 h21 _ UE eq_refl Hinv Hpcm) as (Hf & Hal).
  cbn in Hf, Hal.
  assert (Hdiff := diff_inv_hdiff _ curp1 ctxs1 eq_refl Hlt2 Hdi).
  destruct (ecall_prod_contract (cs_of (Wd 0) ctxs_img qs_img) curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1 Hpa1 Huh1 Hnn1 Hus1 Hca1 Hpp1 Hab1 Hdiff Hok2
              s' 11 mu mcu DS HU11 R Hf Hal Hz)
    as (t & me & mce & Hm & TS & Hl & Hrun).
  exists s', mu, mcu. destruct R as (Rm0 & _).
  refine (conj DS (conj Rm0 (conj Hz (conj Hpcm _)))).
  exists t, me, mce. refine (conj Hm (conj TS (conj Hl _))).
  rewrite E1 in Hrun. rewrite Hcfg1 in Hrun.
  eapply runsToNonDet.runsTo_weaken; [exact Hrun|].
  intros s2 (m2 & mc2 & h22 & Hs2 & Hdom & Hw & Hc).
  exists m2, mc2, h22. refine (conj Hs2 (conj Hdom (conj _ _))).
  - exact Hw.
  - intros addr s'' Ls''. exact (Hc addr s'' Ls'').
Qed.

Print Assumptions ecall_first_cons_full.
