(** * T8 : la file du noyau est une sous-suite des envois du producteur, pour tout nombre de tours

    [producer_queue_sub] : pour tout [n], après [n] tours de l'exécution de [producer_end_to_end], le journal [lg] des octets
    acceptés par la file 0 est une sous-suite ([SubL]) de [sentb n], le journal brut des [n + 1] envois ; la file [q] en est la
    fin ([lg = del ++ q]) donc aussi une sous-suite de [sentb n] : un envoi est enfilé (file non pleine) ou écarté (file pleine),
    jamais réordonné ; le récepteur n'en retire que la tête.  Aucune condition de capacité ni de consommation. *)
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

Require Import t8.T8ProdSimEnd t8.T8RoundConA t8.T8RoundConB t8.T8KernelAct t8.T8MsgQueue.
Local Notation word := (bits 32).

Require Import t8.T8ProdQueue t8.T8RoundCon t8.T8RoundSegB t8.T8RoundSim t8.T8RoundSegC t8.T8LinkLoopEq t8.T8LinkLoop1 t8.T8ProdSimRounds t8.T8ProdQueueS t8.T8ProdQueue2.
Local Open Scope Z_scope.

Inductive SubL {A : Type} : list A -> list A -> Prop :=
  | SL_nil l : SubL [] l
  | SL_skip a x y : SubL x y -> SubL x (a :: y)
  | SL_keep a x y : SubL x y -> SubL (a :: x) (a :: y).

Lemma SubL_refl {A : Type} (l : list A) : SubL l l.
Proof. induction l; [apply SL_nil | apply SL_keep; assumption]. Qed.

Lemma SubL_trans {A : Type} (x y z : list A) : SubL x y -> SubL y z -> SubL x z.
Proof.
  intros H1 H2. revert x H1. induction H2 as [l | a y z H2 IH | a y z H2 IH]; intros x H1.
  - inversion H1; subst. apply SL_nil.
  - apply SL_skip. exact (IH _ H1).
  - inversion H1 as [ | ? ? ? Hx | ? x' ? Hx]; subst.
    + apply SL_nil.
    + apply SL_skip. exact (IH _ Hx).
    + apply SL_keep. exact (IH _ Hx).
Qed.

Lemma SubL_snoc_r {A : Type} (a : A) (x y : list A) : SubL x y -> SubL x (y ++ [a]).
Proof.
  intros H. induction H as [l | b x y H IH | b x y H IH]; cbn.
  - apply SL_nil.
  - apply SL_skip. exact IH.
  - apply SL_keep. exact IH.
Qed.

Lemma SubL_single {A : Type} (a : A) (l : list A) : SubL [a] (l ++ [a]).
Proof. induction l; cbn; [apply SL_keep, SL_nil | apply SL_skip; assumption]. Qed.

Lemma SubL_snoc_keep {A : Type} (a : A) (x y : list A) : SubL x y -> SubL (x ++ [a]) (y ++ [a]).
Proof.
  intros H. induction H as [l | b x y H IH | b x y H IH]; cbn.
  - apply SubL_single.
  - apply SL_skip. exact IH.
  - apply SL_keep. exact IH.
Qed.

Lemma SubL_suffix {A : Type} (del q : list A) : SubL q (del ++ q).
Proof. induction del; cbn; [apply SubL_refl | apply SL_skip; assumption]. Qed.

Section Q3.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0.
Variable Hinst : external_functions_sem = T8Sem.sys_sem.
Local Notation RX n S := (T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr
  T8Prod.stubv T8Prod.stubr T8Prod.rs0 m0 (6 + n * 15)%nat S (T8Prod.mD m0)).
Local Notation mach s := (getMachine (mpbase s)).

(** Une ronde réelle : le journal gagne l'octet envoyé [wk (nxt k)] (file non pleine) ou reste inchangé (file pleine : envoi écarté). *)
Theorem round_joint2 cs k (Hk : 0 <= k <= 19) S lg q s :
  PRSL cs lg k q s -> SIMS Hp m0 S k s ->
  runsToNonDet.runsTo XS s (fun s4 =>
    SIMS Hp m0 (Snext Hp S k) (T8LoopRound.nxt k) s4 /\
    exists lg' q', PRSL cs lg' (T8LoopRound.nxt k) q' s4 /\ (lg' = (lg ++ [wk (T8LoopRound.nxt k)])%list \/ lg' = lg)).
Proof.
  intros HL HS.
  eapply runsToNonDet.runsTo_weaken; [exact (round_full_conA cs k Hk lg q s HL)|].
  intros s4 (lg' & q' & H4 & mid & qm & sE & Ey & Pm & EsE & Es & Qy & Qs & Elg).
  subst sE.
  destruct (sim_ext Hp m0 Hm0 S k Hk cs s s4 mid (PRSq_PRS _ _ _ _ _ _ (proj1 HL)) HS (PRSq_PRS _ _ _ _ _ _ (proj1 H4)) Ey
              (PRSq_PRS _ _ _ _ _ _ Pm) Es) as (HS' & Hb).
  refine (conj HS' _). exists lg', q'. refine (conj H4 _).
  rewrite Elg. destruct (Nat.ltb (Datatypes.length qm) 4).
  - left. rewrite Hb. reflexivity.
  - right. reflexivity.
Qed.

Lemma loop_queue3 (cs : CS) (n : nat) : forall (n0 : nat) (Rg : regset) lg q s2,
  RX n0 Rg -> PRSL cs lg (nxtn n0 0) q s2 -> SIMS Hp m0 Rg (nxtn n0 0) s2 -> SubL lg (sentb n0) ->
  runsToNonDet.runsTo XS s2 (fun s => exists lg' q', PRSL cs lg' (nxtn (n0 + n) 0) q' s /\ SubL lg' (sentb (n0 + n)) /\
    exists S', RX (n0 + n) S' /\ SIMS Hp m0 S' (nxtn (n0 + n) 0) s).
Proof.
  induction n as [|n IH]; intros n0 Rg lg q s2 HR HP HS Hsub.
  - rewrite Nat.add_0_r. apply runsToNonDet.runsToDone. cbv beta.
    exists lg, q. exact (conj HP (conj Hsub (ex_intro _ Rg (conj HR HS)))).
  - pose proof (proj1 HS) as HI.
    assert (Hk : 0 <= nxtn n0 0 <= 19) by (apply nxtn_range; lia).
    eapply runsToNonDet.runsTo_trans; [exact (round_joint2 cs _ Hk Rg lg q s2 HP HS)|].
    intros mid (HS' & lg' & q' & Hm & Hc).
    rewrite (nxtn_snoc n0 0) in Hm, HS', Hc.
    assert (HR' := rx_step Hp m0 Hm0 Hinst n0 Rg (nxtn n0 0) HI Hk HR).
    assert (Hsub' : SubL lg' (sentb (Datatypes.S n0))).
    { rewrite sentb_S. destruct Hc as [-> | ->].
      - exact (SubL_snoc_keep _ _ _ Hsub).
      - exact (SubL_snoc_r _ _ _ Hsub). }
    pose proof (IH (Datatypes.S n0) (Snext Hp Rg (nxtn n0 0)) _ q' mid HR' Hm HS' Hsub') as R.
    replace (n0 + Datatypes.S n)%nat with (Datatypes.S n0 + n)%nat by lia. exact R.
Qed.

End Q3.

Theorem producer_queue_sub (Hp : Archi.ptr64 = false) (m0 : Memory.Mem.mem) (Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0)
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
        (fun s => exists lg q, PRSL (cs_of (Wd 0) ctxs_img qs_img) lg (nxtn n 0) q s /\ SubL lg (sentb n) /\ SubL q (sentb n) /\
                  exists S', T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr
                               T8Prod.stubv T8Prod.stubr T8Prod.rs0 m0 (6 + n * 15)%nat S' (T8Prod.mD m0) /\
                             SIMS Hp m0 S' (nxtn n 0) s).
Proof.
  intros Hok DB Hhi s0 Hs0.
  destruct (ecall_first_resume_log mb h Hok DB Hhi s0 Hs0)
    as (m & mc & h2 & Hs & HD & s' & mu & mcu & t & DS & TS & Hl & Hpc & H8s & H1s & EqS & HU0 & Hpc0 & Hcfg0 & Hrun).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  exists s', mu, mcu, t. refine (conj DS (conj TS (conj Hl (conj Hpc _)))).
  intros n.
  eapply runsToNonDet.runsTo_trans; [exact Hrun|].
  intros s2 ((curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h22 & Es & HD2 & Hnpc2 & HE2 & Hdom & Hl2 & Hpc2s & H8r & H1r
             & Hpa2 & Huh2 & Hus2 & Hca2 & Hpp2 & Hab2 & Hw2 & HDI2 & Hcon) & (q0 & HL0)).
  subst s2.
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
  eapply runsToNonDet.runsTo_weaken.
  - exact (loop_queue3 Hp m0 Hm0 Hinst (cs_of (Wd 0) ctxs_img qs_img) n 0%nat Q6 [wk 0] q0 _ HR0 HL0 (conj HQ Hf)
             (eq_ind _ (fun l => SubL [wk 0] l) (SubL_refl _) _ (eq_sym sentb_0))).
  - intros s (lg & q & HP & Hsub & S' & HR' & HS').
    refine (ex_intro _ lg (ex_intro _ q (conj HP (conj Hsub (conj _ (ex_intro _ S' (conj HR' HS'))))))).
    destruct HP as (_ & (del & Edel) & _).
    refine (SubL_trans _ _ _ _ Hsub). rewrite Edel. exact (SubL_suffix del q).
Qed.

Print Assumptions round_joint2.
Print Assumptions loop_queue3.
Print Assumptions producer_queue_sub.
