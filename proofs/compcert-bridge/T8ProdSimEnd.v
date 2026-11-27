(** * T8 : les rondes réelles du producteur suivent l'exécution de CompCert (Asm), du démarrage de l'image

    [RX n S] : l'exécution de CompCert (sémantique d'[Asm], [T8Run2.runx_ok]) depuis l'état initial [rs0], [m0] atteint [S] après
    [6 + 15 n] pas ([n] tours de boucle).  [rx_step] : un tour de plus ([T8Prod.tour] avec témoin explicite : [Snext S i]).
    [producer_end_to_end] : de l'état de démarrage de l'image, à la reprise qui suit chaque [ecall] de [sys_send], pour tout nombre
    [n] de tours réels : [PRS], l'état de CompCert [S'] atteint par l'exécution après [n] tours ([RX n S']) et [SIMS S' (nxtn n 0)]
    (la simulation relie [S'] à l'état réduit réel).  Les deux appels externes de CompCert ([sys_send], [sys_yield]) sont ceux de
    [T8Sem] (mémoire inchangée, trace vide, résultat [Vundef]) : [T8Sem.send_call], [yield_call]. *)
Require Import Coq.Lists.List.
Require Import t8.T8Sem.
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

Require Import compcert.common.Globalenvs compcert.riscV.Asm.
Require Import t8.T8FirstSeg t8.T8EcallFirstSim t8.T8RoundOk t8.T8RoundSeg t8.T8RoundSegB t8.T8RoundSegC t8.T8EcallFirstRegs t8.T8ProdSimRounds t8.T8Prod t8.T8Producer.


Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Events compcert.common.Memory.

Lemma runx_ok_app ge f bf a0 symtab symaddr sv sr rs m n rs1 m1 k rs2 m2 :
  T8Run2.runx_ok ge f bf a0 symtab symaddr sv sr rs m n rs1 m1 ->
  T8Run2.runx_ok ge f bf a0 symtab symaddr sv sr rs1 m1 k rs2 m2 ->
  T8Run2.runx_ok ge f bf a0 symtab symaddr sv sr rs m (n + k) rs2 m2.
Proof.
  intros Ha Hb. revert Hb. induction Ha; intros Hb; cbn [Nat.add]; [exact Hb | (eapply T8Run2.XOS; eauto) | (eapply T8Run2.XOV; eauto) | (eapply T8Run2.XOR; eauto)].
Qed.

Lemma nxtn_snoc n : forall k, T8LoopRound.nxt (nxtn n k) = nxtn (S n) k.
Proof.
  induction n as [|n IH]; intros k; [reflexivity|].
  cbn [nxtn]. exact (IH (T8LoopRound.nxt k)).
Qed.

Section End.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0.
Variable Hinst : external_functions_sem = T8Sem.sys_sem.

Local Notation RX n S := (T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr
  T8Prod.stubv T8Prod.stubr T8Prod.rs0 m0 (6 + n * 15)%nat S (T8Prod.mD m0)).

Lemma tour_expl (S : regset) (i : Z) (HI : Inv i S) (Hi : 0 <= i <= 19) (wa wb : W)
  (Hs : exists t, Events.external_call T8Prod.ef_send (Genv.to_senv (T8Prod.ge Hp)) [Vint T8Prod.n0; Vint (T8Prod.kb i)] (T8Prod.mD m0) t Vundef (T8Prod.mD m0))
  (Hy : exists t, Events.external_call T8Prod.ef_yield (Genv.to_senv (T8Prod.ge Hp)) [] (T8Prod.mD m0) t Vundef (T8Prod.mD m0)) :
  Inv (T8LoopRound.nxt i) (Snext Hp S i) /\ forall n rs2 m2,
    T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr T8Prod.stubv T8Prod.stubr (Snext Hp S i) (T8Prod.mD m0) n rs2 m2 ->
    T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr T8Prod.stubv T8Prod.stubr S (T8Prod.mD m0) (15 + n)%nat rs2 m2.
Proof.
  destruct Hs as [ts Hs']. destruct Hy as [ty Hy'].
  unfold Snext. destruct (Z.eq_dec i 19) as [E|N].
  - subst i. split.
    + unfold T8LoopRound.nxt. simpl. split; [apply T8Prod.YPC3 | rewrite T8Prod.YX8; apply T8Prod.WX8_12].
    + intros n rs2 m2 K.
      refine (T8Prod.head Hp m0 Hm0 S 19 HI Hi wa ts Hs' (6+n)%nat rs2 m2 _).
      exact (T8Prod.tail_w Hp m0 (T8Prod.T9 Hp S 19) 19 (T8Prod.TPC9 Hp S 19 HI) (T8Prod.TX8_9 Hp S 19 HI) (T8Prod.TX14_9 Hp S 19) Hi ty wb Hy' eq_refl n rs2 m2 K).
  - assert (Hi18 : i <= 18) by lia.
    split.
    + unfold T8LoopRound.nxt. destruct (Z.eqb i 19) eqn:Eb; [apply Z.eqb_eq in Eb; congruence|].
      split; [apply T8Prod.YPC3 | rewrite T8Prod.YX8; exact (T8Prod.NX8_12 (T8Prod.T9 Hp S i) i (T8Prod.TX8_9 Hp S i HI))].
    + intros n rs2 m2 K.
      refine (T8Prod.head Hp m0 Hm0 S i HI Hi wa ts Hs' (6+n)%nat rs2 m2 _).
      exact (T8Prod.tail_n Hp m0 (T8Prod.T9 Hp S i) i (T8Prod.TPC9 Hp S i HI) (T8Prod.TX8_9 Hp S i HI) (T8Prod.TX14_9 Hp S i) Hi ty wb Hy' Hi18 n rs2 m2 K).
Qed.

Lemma sys_calls (i : Z) :
  (exists t, Events.external_call T8Prod.ef_send (Genv.to_senv (T8Prod.ge Hp)) [Vint T8Prod.n0; Vint (T8Prod.kb i)] (T8Prod.mD m0) t Vundef (T8Prod.mD m0)) /\
  (exists t, Events.external_call T8Prod.ef_yield (Genv.to_senv (T8Prod.ge Hp)) [] (T8Prod.mD m0) t Vundef (T8Prod.mD m0)).
Proof.
  split; [exists Events.E0; exact (T8Sem.send_call Hinst _ _ _ _) | exists Events.E0; exact (T8Sem.yield_call Hinst _ _)].
Qed.

Lemma rx_step (n : nat) (Rg : regset) (i : Z) (HI : Inv i Rg) (Hi : 0 <= i <= 19) :
  RX n Rg -> RX (Datatypes.S n) (Snext Hp Rg i).
Proof.
  intros H. destruct (sys_calls i) as (Hs & Hy).
  destruct (tour_expl Rg i HI Hi (ZToReg 0) (ZToReg 0) Hs Hy) as (_ & T).
  pose proof (T 0%nat (Snext Hp Rg i) (T8Prod.mD m0) ltac:(apply T8Run2.XO0)) as T15.
  pose proof (runx_ok_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H T15) as R.
  replace (6 + Datatypes.S n * 15)%nat with (6 + n * 15 + (15 + 0))%nat by lia. exact R.
Qed.

Theorem loop_rounds_simx (cs : CS) (n : nat) : forall (n0 : nat) (Rg : regset) s2,
  RX n0 Rg -> PRS cs 0x2078 0x2048 (nxtn n0 0) s2 -> SIMS Hp m0 Rg (nxtn n0 0) s2 ->
  runsToNonDet.runsTo XS s2 (fun s => PRS cs 0x2078 0x2048 (nxtn (n0 + n) 0) s /\
    exists S', RX (n0 + n) S' /\ SIMS Hp m0 S' (nxtn (n0 + n) 0) s).
Proof.
  induction n as [|n IH]; intros n0 Rg s2 HR HP HS.
  - rewrite Nat.add_0_r. apply runsToNonDet.runsToDone. exact (conj HP (ex_intro _ Rg (conj HR HS))).
  - pose proof (proj1 HS) as HI.
    assert (Hk : 0 <= nxtn n0 0 <= 19) by (apply nxtn_range; lia).
    eapply runsToNonDet.runsTo_trans; [exact (round_sim Hp m0 Hm0 Rg (nxtn n0 0) Hk cs s2 HP HS)|].
    intros mid (Hm & HS').
    rewrite (nxtn_snoc n0 0) in Hm, HS'.
    pose proof (IH (Datatypes.S n0) (Snext Hp Rg (nxtn n0 0)) mid (rx_step n0 Rg (nxtn n0 0) HI Hk HR) Hm HS') as R.
    replace (n0 + Datatypes.S n)%nat with (Datatypes.S n0 + n)%nat by lia. exact R.
Qed.

End End.

Theorem producer_end_to_end (Hp : Archi.ptr64 = false) (m0 : Memory.Mem.mem) (Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0)
  (Hinst : external_functions_sem = T8Sem.sys_sem)
  (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    exists s' mu mcu t,
      DetSteps XS 16 (G0 m mc h2) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) /\
      TrapState h2 (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) t /\
      EcallLink s' mu /\ RiscvMachine.getPc mu = ZToReg 0x2074 /\
      forall n, runsToNonDet.runsTo XS t
        (fun s => PRS (cs_of (Wd 0) ctxs_img qs_img) 0x2078 0x2048 (nxtn n 0) s /\
                  exists S', T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr
                               T8Prod.stubv T8Prod.stubr T8Prod.rs0 m0 (6 + n * 15)%nat S' (T8Prod.mD m0) /\
                             SIMS Hp m0 S' (nxtn n 0) s).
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
  subst s2.
  assert (HPRS : PRS (cs_of (Wd 0) ctxs_img qs_img) 0x2078 0x2048 0 (sP m2 mc2 (of_hw h22) User)).
  { exists curp2, ctxs2, qs2, R2, m2, mc2, h22.
    exact (conj eq_refl (conj HD2 (conj Hpa2 (conj Huh2 (conj Hnpc2 (conj Hus2 (conj Hca2 (conj Hpp2 (conj Hab2 (conj Hw2 (conj HDI2 (conj HE2 (conj Hdom (conj Hpc2s (conj H8r H1r))))))))))))))). }
  assert (Hc : ecall_contract_at (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) (T8Prod.mD m0)
                 (fold_left (fun s i => redS i s) prod16 (reduce m)) (getReg (RiscvMachine.getRegs m2) 11) (reduce m2)).
  { rewrite <- EqS. apply Hcon. rewrite Hcfg0. exact (confined_mD Hp m0 Hm0). }
  destruct (prod_ecall_sim_real Hp m0 Hm0 m (h_pmpcfg0 h2) (RiscvMachine.getXAddrs m) h2 HU0 Hpc0
              (getReg (RiscvMachine.getRegs m2) 11)) as (_ & Hs1).
  pose proof (Hs1 (reduce m2) Hc) as Hf.
  rewrite (step_jalr_redR (reduce m2) 0x2048 (or_introl eq_refl) H1r) in Hf.
  first [rewrite (PostF_PostA Hp m0 Hm0) in Hf | rewrite (PostF_PostA Hp m0) in Hf | rewrite PostF_PostA in Hf].
  assert (HQ : Inv 0 Q6) by first [exact (Inv_Q6 Hp m0 Hm0) | exact (Inv_Q6 Hp m0) | exact (Inv_Q6 Hp) | exact Inv_Q6].
  assert (HR0 : T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr
                  T8Prod.stubv T8Prod.stubr T8Prod.rs0 m0 (6 + 0 * 15)%nat Q6 (T8Prod.mD m0)).
  { exact (T8Prod.prelude Hp m0 Hm0 0%nat Q6 (T8Prod.mD m0) ltac:(apply T8Run2.XO0)). }
  pose proof (loop_rounds_simx Hp m0 Hm0 Hinst (cs_of (Wd 0) ctxs_img qs_img) n 0%nat Q6 (sP m2 mc2 (of_hw h22) User) HR0 HPRS (conj HQ Hf)) as R.
  exact R.
Qed.

Print Assumptions producer_end_to_end.
