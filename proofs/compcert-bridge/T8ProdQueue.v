(** * T8 : la file du noyau après chaque [sys_send] du producteur

    [sentb n] : les [n + 1] octets envoyés après [n] tours ([wk (nxtn j 0)], [wk i] = octet [i] de [msg]).  [producer_queue] : pour
    l'exécution réelle de [T8ProdSimEnd.producer_end_to_end] ([SIMS] vrai), le journal des octets entrés dans la file 0 du noyau
    (lue dans l'état abstrait : [PRSL]) est [sentb n] : un [sys_send] = UNE entrée ajoutée, dans l'ordre d'émission ; la file en
    est la fin.  Hypothèses nommées, non démontrées : [RoundJoint] (une ronde, [round_full_conA] + [round_sim] sur la même exécution,
    octet [a1 = wk (nxt k)], file non pleine) et [StartLog] (départ après le premier [ecall]). *)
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

Require Import compcert.common.Globalenvs compcert.riscV.Asm.
Require Import t8.T8FirstSeg t8.T8EcallFirstSim t8.T8RoundOk t8.T8RoundSeg t8.T8RoundSegB t8.T8RoundSegC t8.T8EcallFirstRegs t8.T8ProdSimRounds t8.T8Prod t8.T8Producer.


Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Events compcert.common.Memory.

Require Import t8.T8ProdSimEnd t8.T8RoundConA t8.T8RoundConB t8.T8KernelAct t8.T8MsgQueue.
Local Notation word := (bits 32).

(** Les octets envoyés par le producteur : l'octet envoyé quand l'indice de boucle vaut [i] est [kb i] (caractère [i] du tableau
    [msg], [T8Prod.kb]) ; le noyau le reçoit dans [a1] (registre 11). *)
Definition wk (i : Z) : word := ZToReg (Int.unsigned (T8Prod.kb i)).

(** Les [n + 1] octets envoyés après [n] tours de boucle : celui du premier [ecall] (indice 0), puis un par tour (indice [nxtn j 0]). *)
Definition sentb (n : nat) : list word := List.map (fun j => wk (nxtn j 0)) (List.seq 0 (S n)).

Lemma sentb_S n : sentb (S n) = (sentb n ++ [wk (nxtn (S n) 0)])%list.
Proof.
  unfold sentb. rewrite List.seq_S. rewrite List.map_app. reflexivity.
Qed.

Lemma sentb_0 : sentb 0 = [wk 0].
Proof. reflexivity. Qed.

Section Q.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0.
Variable Hinst : external_functions_sem = T8Sem.sys_sem.

Local Notation RX n S := (T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr
  T8Prod.stubv T8Prod.stubr T8Prod.rs0 m0 (6 + n * 15)%nat S (T8Prod.mD m0)).

(** Hypothèse nommée 1 ([RoundJoint]) : une ronde réelle, vue ensemble côté noyau et côté CompCert.  Depuis un état de reprise
    qui porte le journal [lg] (octets entrés dans la file 0 depuis le départ) et dont la simulation [SIMS] tient, la ronde
    (yield puis [sys_send]) mène à un état où [SIMS] tient pour l'état suivant de CompCert et où le journal a gagné EXACTEMENT
    une entrée, l'octet envoyé [wk (T8LoopRound.nxt k)].  Ce qui la compose, et qui n'est pas encore démontré sur une même exécution :
    (a) [T8RoundConB.round_full_conA] (démontré : le journal gagne [a1] de l'état réduit du site d'envoi quand la file n'est pas pleine) ;
    (b) [T8ProdSimRounds.round_sim] (démontré : [SIMS] se propage) ;
    (c) [a1] de l'état du site d'envoi [= wk (T8LoopRound.nxt k)] (le [Lbu] lit l'octet [nxt k] de [msg] ; passe par [srel] dans [round_sim], non exporté) ;
    (d) la file 0 n'est pas pleine au moment de l'envoi (jamais démontré : dépend du récepteur). *)
Definition RoundJoint (cs : CS) : Prop :=
  forall (k : Z), 0 <= k <= 19 -> forall S lg q s,
    PRSL cs lg k q s -> SIMS Hp m0 S k s ->
    runsToNonDet.runsTo XS s (fun s4 =>
      SIMS Hp m0 (Snext Hp S k) (T8LoopRound.nxt k) s4 /\ exists q', PRSL cs (lg ++ [wk (T8LoopRound.nxt k)])%list (T8LoopRound.nxt k) q' s4).

(** Hypothèse nommée 2 ([StartLog]) : la reprise qui suit le premier [ecall] de [sys_send] (envoi de l'octet d'indice 0) porte le
    journal [[wk 0]] ; le départ de [SIMS] vient de [producer_end_to_end].  Non démontré : [T8EcallFirstProdFinal] et
    [T8EcallFirstRegs] utilisent [ecall_exec_t_img], pas [ecall_exec_act_img]. *)
Definition StartLog (cs : CS) (s : MPrivMachine) : Prop :=
  exists q, PRSL cs [wk 0] 0 q s.

Lemma loop_queue (cs : CS) (HJ : RoundJoint cs) (n : nat) : forall (n0 : nat) (Rg : regset) lg q s2,
  RX n0 Rg -> PRSL cs lg (nxtn n0 0) q s2 -> SIMS Hp m0 Rg (nxtn n0 0) s2 -> lg = sentb n0 ->
  runsToNonDet.runsTo XS s2 (fun s => exists lg' q', PRSL cs lg' (nxtn (n0 + n) 0) q' s /\ lg' = sentb (n0 + n) /\
    exists S', RX (n0 + n) S' /\ SIMS Hp m0 S' (nxtn (n0 + n) 0) s).
Proof.
  induction n as [|n IH]; intros n0 Rg lg q s2 HR HP HS El.
  - rewrite Nat.add_0_r. apply runsToNonDet.runsToDone. cbv beta.
    exists lg, q. exact (conj HP (conj El (ex_intro _ Rg (conj HR HS)))).
  - pose proof (proj1 HS) as HI.
    assert (Hk : 0 <= nxtn n0 0 <= 19) by (apply nxtn_range; lia).
    eapply runsToNonDet.runsTo_trans; [exact (HJ _ Hk Rg lg q s2 HP HS)|].
    intros mid (HS' & q' & Hm).
    rewrite (nxtn_snoc n0 0) in Hm, HS'.
    assert (HR' := rx_step Hp m0 Hm0 Hinst n0 Rg (nxtn n0 0) HI Hk HR).
    assert (El' : (lg ++ [wk (T8LoopRound.nxt (nxtn n0 0))])%list = sentb (Datatypes.S n0)).
    { rewrite sentb_S, El. rewrite (nxtn_snoc n0 0). reflexivity. }
    rewrite (nxtn_snoc n0 0) in El'.
    pose proof (IH (Datatypes.S n0) (Snext Hp Rg (nxtn n0 0)) _ q' mid HR' Hm HS' El') as R.
    replace (n0 + Datatypes.S n)%nat with (Datatypes.S n0 + n)%nat by lia. exact R.
Qed.

End Q.

(** Théorème : pour le producteur, après [6 + 15 n] pas de l'exécution réelle de [producer_end_to_end], le journal des octets entrés
    dans la file 0 du noyau (la file producteur -> consommateur, lue dans l'état abstrait par [PRSL] / [PRSq], i.e. [Dyn] et
    [AbsRun] de la phase exportée) est exactement [sentb n] : les [n + 1] octets envoyés, dans l'ordre d'émission, chaque
    [sys_send] ajoutant une entrée ; la file elle-même en est la fin ([sentb n = del ++ q], le récepteur en retire la tête).
    Conditionnel aux hypothèses nommées [StartLog] et [RoundJoint]. *)
Theorem producer_queue (Hp : Archi.ptr64 = false) (m0 : Memory.Mem.mem) (Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0)
  (Hinst : external_functions_sem = T8Sem.sys_sem)
  (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  RoundJoint Hp m0 (cs_of (Wd 0) ctxs_img qs_img) ->
  (forall m mc h2 t, s0 = G0 m mc h2 ->
     (forall n, runsToNonDet.runsTo XS t
        (fun s => PRS (cs_of (Wd 0) ctxs_img qs_img) 0x2078 0x2048 (nxtn n 0) s /\
                  exists S', T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr
                               T8Prod.stubv T8Prod.stubr T8Prod.rs0 m0 (6 + n * 15)%nat S' (T8Prod.mD m0) /\
                             SIMS Hp m0 S' (nxtn n 0) s)) ->
     runsToNonDet.runsTo XS t (fun s => StartLog (cs_of (Wd 0) ctxs_img qs_img) s /\
        exists S', T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr
                               T8Prod.stubv T8Prod.stubr T8Prod.rs0 m0 (6 + 0 * 15)%nat S' (T8Prod.mD m0) /\
                             SIMS Hp m0 S' (nxtn 0 0) s)) ->
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    exists s' mu mcu t,
      DetSteps XS 16 (G0 m mc h2) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) /\
      TrapState h2 (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) t /\
      EcallLink s' mu /\ RiscvMachine.getPc mu = ZToReg 0x2074 /\
      forall n, runsToNonDet.runsTo XS t
        (fun s => exists lg q, PRSL (cs_of (Wd 0) ctxs_img qs_img) lg (nxtn n 0) q s /\ lg = sentb n /\
                  exists S', T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr
                               T8Prod.stubv T8Prod.stubr T8Prod.rs0 m0 (6 + n * 15)%nat S' (T8Prod.mD m0) /\
                             SIMS Hp m0 S' (nxtn n 0) s).
Proof.
  intros Hok DB Hhi s0 Hs0 HJ HStart.
  destruct (producer_end_to_end Hp m0 Hm0 Hinst mb h Hok DB Hhi s0 Hs0)
    as (m & mc & h2 & Hs & HD & s' & mu & mcu & t & DS & TS & Hl & Hpc & Hn).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  exists s', mu, mcu, t. refine (conj DS (conj TS (conj Hl (conj Hpc _)))).
  intros n.
  eapply runsToNonDet.runsTo_trans; [exact (HStart m mc h2 t Hs Hn)|].
  intros s2 ((q0 & Hq0) & Rg & HR & HS).
  eapply runsToNonDet.runsTo_weaken.
  - exact (loop_queue Hp m0 Hm0 Hinst _ HJ n 0%nat Rg [wk 0] q0 s2 HR Hq0 HS (eq_sym sentb_0)).
  - intros s (lg & q & HP & El & S' & HR' & HS'). cbv beta.
    rewrite Nat.add_0_l in *. exists lg, q. exact (conj HP (conj El (ex_intro _ S' (conj HR' HS')))).
Qed.

Print Assumptions producer_queue.
