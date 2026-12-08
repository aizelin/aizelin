Require Import Coq.Lists.List.
Import ListNotations.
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
Require Import processor.KernelPmpProc processor.KernelUSysR processor.KernelProg processor.KernelAnd processor.KernelConf2 processor.KernelPhase processor.KernelUT.
Require Import riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI.
Require Import KStepIGF KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV KOutP KOutQ KHwInvI.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope. Open Scope bool_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.


Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation M := (free action result).
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

Require Import KUConNodeP.
Require Import KStepI KGood2I KSafeGOI KStepIAA KUtRel KUtRelC KIrqTransportC KTrapAnyR KGoodIB KNodeInv KUserAl KNodeInvA KXProg
  KCfgInj KFrameL4c KSiteExt KExitCsr KResumeB KStepIBn KSafeGI KIrqMem KIrqPhase KIrqPend KNodeInvL KMemU KXsProg KHwInvI KSafeImg KImageStat KSafeO KStepIB KStepIC KSiteExtImg KHwInv KStepID
  KStepIF KIsoMem KMemHi KHiNone KFrameL4 KStepIGH KLogU KStepIA KStepIG KUserPC.
Require Import processor.KernelUnch processor.KernelUserNI processor.KernelPmpSnip processor.KernelUSysR riscv.Utility.runsToNonDet coqutil.Map.Interface.
Require Import KStepIAA.

Section NodeQ.
  Definition ProdNodeQ mem xa lg h (S X : Z) (u : MPrivMachine) : Prop :=
    exists n i regs, ProdPcOK n (getReg regs 8) i /\ ProdRegsW n regs i /\ USt (pcZ n) regs mem xa lg h u /\
      psite n = S /\ px8 n i = X.

  Lemma nodeIQ mem xa lg h S X n' i' regs' pc t :
    USt pc regs' mem xa lg h t -> pc = pcZ n' -> psite n' = S -> px8 n' i' = X -> ProdPcOK n' (getReg regs' 8) i' ->
    ProdRegsW n' regs' i' -> ProdNodeQ mem xa lg h S X t \/ mpmode t = Machine.
  Proof. intros Ht -> Hs Hx Hp Hr. left. exists n', i', regs'. exact (conj Hp (conj Hr (conj Ht (conj Hs Hx)))). Qed.

  (** Spécialise les hypothèses « n = c -> … » du pc courant (littéral) et efface les autres. *)
  Ltac sp :=
    repeat match goal with
    | H : ?a = ?b -> _ |- _ => first [ specialize (H eq_refl) | clear H ]
    | H : SendPc _ -> _ |- _ => first [ specialize (H ltac:(unfold SendPc; lia)) | clear H ]
    | H : (?a = ?b \/ ?c) -> _ |- _ => first [ specialize (H ltac:(lia)) | clear H ]
    end.

  Ltac rwr := repeat (match goal with H : getReg ?r _ = _ |- _ => rewrite H end).

  Ltac cl := rsimp; rwr;
    try (first [ reflexivity | (repeat rewrite add_ZToReg32; reflexivity) | (unfold pcZ; repeat rewrite add_ZToReg32; reflexivity) ]).

  Ltac prw := unfold ProdRegsW, ProdRegs, SendPc; repeat split; intros;
    first [ (exfalso; lia) | (repeat split; cl) ].

  Ltac pA := apply pokA; [ lia | lia | cl ].
  Ltac pC := apply pokC; [ lia | lia | cl ].

  Ltac stp ST k Hu HC HX :=
    eapply stw; [ (eapply ST; [ | exact Hu]); pfetN HC HX k | ].

  Ltac stp2 ST k Hu HC HX := (* jal et jalr : Hf puis Hal *)
    eapply stw; [ (eapply ST; [ | | exact Hu]); [ pfetN HC HX k | idtac ] | ].

  Ltac psx := match goal with H : psite _ = _ |- _ => vm_compute in H |- *; exact H end.
  Ltac pxx := match goal with H : px8 _ _ = _ |- _ => vm_compute in H |- *; exact H end.
  Ltac nxtQ n' i' :=
    intros t Ht; eapply (nodeIQ _ _ _ _ _ _ n' i');
    [ exact Ht | vm_compute; reflexivity | psx | pxx | | ].

  Lemma prodnodeq_succ mem xa lg h S X u :
    UEnv cfgP0 mem xa h -> ProdNodeQ mem xa lg h S X u ->
    sat_step (run1 RV32IM : M unit) u (fun t => ProdNodeQ mem xa lg h S X t \/ mpmode t = Machine).
  Proof.
    intros HE (n & i & regs & Hok & HRW & Hu & HSq & HXq).
    pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    destruct HRW as (HR & V10 & V11).
    destruct HR as (R38 & R3c & R40 & R4c & R50 & R54 & R58 & R70 & R74 & R78 & R90 & R94 & R98).
    pose proof Hok as (Hi & Hpc).
    destruct Hpc as [ (Hn & H8) | [ (-> & H8 & Hne) | [ (Hn & H8) | (-> & Hi19) ] ] ].
    - destruct Hn as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ] ] ] ] ] ] ] ] ].
      + (* 0x2030 *)
        sp. stp ST_addi 12%nat Hu HC HX. nxtQ 0x2034 i. { pA. } { prw. }
      + (* 0x2034 *)
        sp. stp ST_auipc 13%nat Hu HC HX. nxtQ 0x2038 i. { pA. } { prw. }
      + (* 0x2038 *)
        sp. stp ST_addi 14%nat Hu HC HX. nxtQ 0x203c i. { pA. } { prw. }
      + (* 0x203c *)
        sp. stp ST_add 15%nat Hu HC HX. nxtQ 0x2040 i. { pA. } { prw. }
      + (* 0x2040 : lbu a1, 0(a3) *)
        sp. pose proof (Hmsg i ltac:(lia)) as Hz0.
        eapply stw; [ (eapply (ST_lbu _ _ _ _ _ _ _ _ _ (msgz i)); [ | | | exact Hu]);
          [ pfetN HC HX 16%nat
          | rsimp; rewrite R40; rewrite add_ZToReg32;
            apply (gate_code_load cfgP0); [left; split; [reflexivity | lia] | exact Hpmp | lia]
          | rsimp; rewrite R40; rewrite add_ZToReg32;
            replace (0x20a0 + i + 0) with (0x20a0 + i) by lia; exact Hz0 ] | ].
        nxtQ 0x2044 i. { pA. } { prw. }
      + (* 0x2044 : jal ra, sys_send *)
        sp. stp2 ST_jal 17%nat Hu HC HX; [ vm_compute; reflexivity | ]. nxtQ 0x2070 i. { pA. } { prw. }
      + (* 0x2048 *)
        sp. stp ST_auipc 18%nat Hu HC HX. nxtQ 0x204c i. { pA. } { prw. }
      + (* 0x204c *)
        sp. stp ST_addi 19%nat Hu HC HX. nxtQ 0x2050 i. { pA. } { prw. }
      + (* 0x2050 *)
        sp. stp ST_add 20%nat Hu HC HX. nxtQ 0x2054 i. { pA. } { prw. }
      + (* 0x2054 : lbu a4, 1(a5) *)
        sp. pose proof (Hmsg (i + 1) ltac:(lia)) as Hz1.
        eapply stw; [ (eapply (ST_lbu _ _ _ _ _ _ _ _ _ (msgz (i + 1))); [ | | | exact Hu]);
          [ pfetN HC HX 21%nat
          | rsimp; rewrite R54; rewrite add_ZToReg32;
            apply (gate_code_load cfgP0); [left; split; [reflexivity | lia] | exact Hpmp | lia]
          | rsimp; rewrite R54; rewrite add_ZToReg32;
            replace (0x20a0 + i + 1) with (0x20a0 + (i + 1)) by lia; exact Hz1 ] | ].
        nxtQ 0x2058 i. { pA. }
        { unfold ProdRegsW, ProdRegs, SendPc; repeat split; intros;
            first [ (exfalso; lia) | (repeat split; rsimp; rwr; try (first [ reflexivity | exact (msgw_next_zero i Hi) ])) ]. }
      + (* 0x2058 : beq a4, 0 *)
        sp.
        destruct (Utility.reg_eqb (getReg regs 14) (getReg regs 0)) eqn:Hb.
        * assert (E19 : i = 19).
          { rewrite getReg_x0' in Hb. rewrite Hb in R58. symmetry in R58. apply Z.eqb_eq in R58. exact R58. }
          subst i.
          eapply stw; [ (eapply ST_beq_taken; [ | exact Hb | | exact Hu]); [ pfetN HC HX 22%nat | vm_compute; reflexivity ] | ].
          nxtQ 0x2064 19. { apply pokD; reflexivity. } { prw. }
        * assert (Hn : i <> 19).
          { intro E. subst i. rewrite getReg_x0' in Hb. rewrite Hb in R58. discriminate R58. }
          eapply stw; [ (eapply ST_beq_not; [ | exact Hb | exact Hu]); pfetN HC HX 22%nat | ].
          nxtQ 0x205c i. { apply pokB; [ lia | exact Hn | reflexivity | cl ]. } { prw. }
      + (* 0x2070 *)
        sp. stp ST_addi 28%nat Hu HC HX. nxtQ 0x2074 i. { pA. } { prw. }
      + (* 0x2074 : ecall *)
        stp ST_ecall 29%nat Hu HC HX. intros t Ht. right. exact Ht.
      + (* 0x2078 : ret *)
        sp. stp2 ST_jalr 30%nat Hu HC HX; [ rewrite R78; vm_compute; reflexivity | ].
        intros t Ht. eapply (nodeIQ _ _ _ _ S X 0x2048 i);
          [ exact Ht | rewrite R78; vm_compute; reflexivity | psx | pxx | pA | prw ].
    - (* 0x205c : s0 += 1 *)
      assert (E : nextz i = i + 1) by (unfold nextz; rewrite (proj2 (Z.eqb_neq i 19) Hne); reflexivity).
      sp. stp ST_addi 23%nat Hu HC HX. nxtQ 0x2060 i.
      + apply pokC; [ lia | lia | ]. rewrite E. rsimp. rewrite H8. rewrite add_ZToReg32. reflexivity.
      + prw.
    - pose proof (nextz_rng i Hi) as Hr.
      destruct Hn as [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ].
      + (* 0x2060 *)
        sp. stp2 ST_jal 24%nat Hu HC HX; [ vm_compute; reflexivity | ]. nxtQ 0x2068 i. { pC. } { prw. }
      + (* 0x2068 *)
        sp. stp2 ST_jal 26%nat Hu HC HX; [ vm_compute; reflexivity | ]. nxtQ 0x2090 i. { pC. } { prw. }
      + (* 0x206c *)
        sp. stp2 ST_jal 27%nat Hu HC HX; [ vm_compute; reflexivity | ]. nxtQ 0x2030 (nextz i).
        { apply pokA; [ exact Hr | lia | cl ]. } { prw. }
      + (* 0x2090 *)
        sp. stp ST_addi 36%nat Hu HC HX. nxtQ 0x2094 i. { pC. } { prw. }
      + (* 0x2094 : ecall *)
        stp ST_ecall 37%nat Hu HC HX. intros t Ht. right. exact Ht.
      + (* 0x2098 : ret *)
        sp. stp2 ST_jalr 38%nat Hu HC HX; [ rewrite R98; vm_compute; reflexivity | ].
        intros t Ht. eapply (nodeIQ _ _ _ _ S X 0x206c i);
          [ exact Ht | rewrite R98; vm_compute; reflexivity | psx | pxx | pC | prw ].
    - (* 0x2064 : s0 := 0 *)
      subst i. sp. stp ST_addi 25%nat Hu HC HX. nxtQ 0x2068 19. { pC. } { prw. }
  Qed.
  Theorem prodnodeq_step mem xa lg h S X u mid :
    UEnv cfgP0 mem xa h -> ProdNodeQ mem xa lg h S X u -> mpmode u = User ->
    sat_step (run1 RV32IM : M unit) u mid ->
    sat_step (run1 RV32IM : M unit) u (fun t => mid t /\ (ProdNodeQ mem xa lg h S X t \/ mpmode t = Machine)).
  Proof.
    intros HE Hn Hmu Hs.
    exact (proj2 (UStep_and u mid _ (conj Hmu Hs) (conj Hmu (prodnodeq_succ mem xa lg h S X u HE Hn)))).
  Qed.
End NodeQ.

Print Assumptions prodnodeq_step.

Section GenQ.
  Context {UC : UCon}.

  (** [UT_XSI_PCNALH] avec un invariant de nœud supplémentaire [Inv] (conjoint à celui de [PCNALH]). *)
  Theorem UT_XSI_PCNALHI K mem0 xa0 s0 P Q (Inv : MPrivMachine -> Prop) :
    mpmode s0 = User -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 -> NN s0 -> AlPc s0 -> NoMMIO (mpcsrs s0) ->
    StConf (mpcsrs s0) -> HiNone s0 -> Inv s0 ->
    (forall u mid, Inv u -> mpmode u = User -> sat_step (run1 RV32IM : M unit) u mid ->
       sat_step (run1 RV32IM : M unit) u (fun t => mid t /\ (Inv t \/ mpmode t = Machine))) ->
    UT s0 P -> (forall t, P t -> runsTo XSI t Q) ->
    (forall u b, UT u P -> PC K s0 u -> Unch mem0 xa0 u -> NN u -> AlPc u -> LogSame s0 u -> MemLo s0 u ->
       MemHi s0 u -> HiNone u -> Inv u ->
       irq_taken b u -> r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
    runsTo XSI s0 Q.
  Proof.
    intros Hm HK HU0 HN0 HA0 Hnm Hnl Hh0 HI0 HIs HUT Hc Hi.
    refine (UT_XSI_I (fun u => (PC K s0 u /\ Unch mem0 xa0 u /\ NN u /\ AlPc u /\ LogSame s0 u /\ MemLo s0 u
                               /\ MemHi s0 u /\ HiNone u) /\ Inv u) s0 P Q HUT
              (conj (conj (PC_refl K s0) (conj HU0 (conj HN0 (conj HA0 (conj eq_refl (conj (LoSame_refl _)
                 (conj (RelM_refl _ _) Hh0))))))) HI0) _ Hc _).
    - intros u mid ((Hpc & Hun & Hn & Ha & Hl & Hlo & Hhi & Hhn) & HIu) Hmu Hs.
      pose proof Hpc as (_ & Hcs & Hmd).
      assert (Hps : pmpsame (mpcsrs u) (mpcsrs s0)) by (rewrite Hcs; exact (pmpsame_refl _)).
      pose proof (run1_NN u _ _ Hs) as H1.
      pose proof (run1_al (Hw := eq_refl) (mpcsrs u) u _ _ (conj Hmu eq_refl) (NA_of_NN_Al u Hn Ha) H1) as H1a.
      pose proof (run1_log (mpcsrs s0) u _ _ Hnm Hmu Hps H1a) as H1l.
      pose proof (run1_hi (mpcsrs s0) u _ _ Hnl Hmu Hps Hhn H1l) as H1m.
      pose proof (run1_upc (Hw := eq_refl) K (mpcsrs s0) u
                    (fun _ t => (((mid t /\ NN t) /\ AlPc t) /\ LRel (mpcsrs s0) u t) /\ HiRel (mpcsrs s0) u t)
                    (fun t => ((mid t /\ NN t) /\ getLog (getMachine (mpbase t)) = getLog (getMachine (mpbase u)))
                              /\ Rel (r_pmpcfg0 (mpcsrs s0)) (getMachine (mpbase u)) (getMachine (mpbase t)))
                    HK (conj Hmu Hcs) H1m) as H2.
      pose proof (sat_unch (Hw := eq_refl) mem0 xa0 (run1 RV32IM : M unit) u _ _ Hun H2) as H3.
      assert (Hs1 : sat_step (run1 RV32IM : M unit) u (fun t => mid t /\
                 ((PC K s0 t /\ Unch mem0 xa0 t /\ NN t /\ AlPc t /\ LogSame s0 t /\ MemLo s0 t /\ MemHi s0 t /\ HiNone t)
                  \/ mpmode t = Machine))).
      { unfold sat_step. eapply sat_weaken; [ | | exact H3 ].
        + intros r t ((((((Ht & Hn') & Ha') & (_ & Hl' & _)) & (_ & Hm1 & _)) & Hp) & Hu).
          assert (Hhi' : MemHi s0 t) by exact (RelM_trans _ _ _ _ Hhi Hm1).
          split; [exact Ht | left; exact (conj (PC_trans K _ _ _ Hpc Hp) (conj Hu (conj Hn' (conj Ha' (conj (eq_trans Hl' Hl)
            (conj (MemHi_MemLo s0 t Hhi') (conj Hhi' (HiNone_dom _ _ (proj1 Hm1) Hhn))))))))].
        + intros t (((((Ht & Hn') & _) & _) & Hm' & _) & Hu). split; [exact Ht | right; exact Hm']. }
      pose proof (HIs u mid HIu Hmu Hs) as Hs2.
      pose proof (proj2 (UStep_and u _ _ (conj Hmu Hs1) (conj Hmu Hs2))) as H4.
      unfold sat_step in H4 |- *. eapply sat_weaken; [ | | exact H4 ].
      + intros r t ((Ht & [Ha1 | Ha1]) & (_ & [Hb1 | Hb1])); (split; [exact Ht | ]);
          first [ (left; exact (conj Ha1 Hb1)) | (right; exact Ha1) | (right; exact Hb1) ].
      + intros t ((Ht & [Ha1 | Ha1]) & (_ & [Hb1 | Hb1])); (split; [exact Ht | ]);
          first [ (left; exact (conj Ha1 Hb1)) | (right; exact Ha1) | (right; exact Hb1) ].
    - intros u b HUu ((Hpc & Hun & Hn & Ha & Hl & Hlo & Hhi & Hhn) & HIu) Ht.
      exact (Hi u b HUu Hpc Hun Hn Ha Hl Hlo Hhi Hhn HIu Ht).
  Qed.

  Theorem UT_XSI_TAULHQI K mem0 xa0 s0 h0 lg (P : MPrivMachine -> Prop) Q (Inv : MPrivMachine -> Prop) :
    mpmode s0 = User -> mpcsrs s0 = of_hw h0 -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 -> NN s0 -> AlPc s0 ->
    NoMMIO (of_hw h0) -> StConf (of_hw h0) -> HiNone s0 -> Inv s0 ->
    (forall u mid, Inv u -> mpmode u = User -> sat_step (run1 RV32IM : M unit) u mid ->
       sat_step (run1 RV32IM : M unit) u (fun t => mid t /\ (Inv t \/ mpmode t = Machine))) ->
    UT s0 P ->
    (forall t, P t -> BC K (getMachine (mpbase s0)) (getMachine (mpbase t)) -> Unch mem0 xa0 t ->
       mpmode t = Machine /\ TrapAnyG (@site UC) lg h0 t) ->
    (forall sl t, PC K s0 sl -> TrapState h0 sl t -> TrapAnyG (@site UC) lg h0 t -> P t -> Unch mem0 xa0 t -> runsTo XSI t Q) ->
    (forall u b, UT u P -> PC K s0 u -> Unch mem0 xa0 u -> NN u -> AlPc u -> LogSame s0 u -> MemLo s0 u ->
       MemHi s0 u -> HiNone u -> Inv u -> irq_taken b u -> r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
    runsTo XSI s0 Q.
  Proof.
    intros Hm Hcs HK HU0 HN0 HA0 Hnm Hnl Hh0 HI0 HIs HUT HP Hc Hi.
    pose proof (UT_BCU K mem0 xa0 s0 _ Hm HK HU0 HUT) as HUT'.
    refine (UT_XSI_PCNALHI K mem0 xa0 s0 _ Q Inv Hm HK HU0 HN0 HA0 (eq_ind_r NoMMIO Hnm Hcs) (eq_ind_r StConf Hnl Hcs) Hh0 HI0 HIs HUT' _ _).
    - intros t (Ht & Hbc & Hun). destruct (HP t Ht Hbc Hun) as (_ & HT).
      destruct (TrapAnyG_PC K lg h0 s0 t Hcs Hm HT Hbc) as (sl & Hpc & HTS & HT').
      exact (Hc sl t Hpc HTS HT' Ht Hun).
    - intros u b HUu Hpc Hun Hnn Hal Hl Hlo Hhi Hhn HIu Ht.
      refine (Hi u b _ Hpc Hun Hnn Hal Hl Hlo Hhi Hhn HIu Ht).
      unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact HUu|].
      intros t (Ht0 & _). exact Ht0.
  Qed.
End GenQ.

Print Assumptions UT_XSI_TAULHQI.

Require Import KChain8 KLayout KExist KImageMem KImageLayout KImageBoot KImageEx KRTEmbed KRTEmbedQ KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV KUConNodeP KOutP KOutQ KGoodIB KLoopI KExitCsr KIrqCycle KNodeInv KTrapG KSiteExt KImageHex KReset KFinalC KIrqPend KResumeB KFrameL4c KIsoMem.
Require Import KOutQW KOutQS KOutQT KOutQI KOutQI2 KOutQI3 KOutQK KChain10 KOutQL KOutQM KOutQJ KOutQN.
Require Import processor.KernelBoot processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelProt processor.KernelPhase processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUSys
  processor.KernelUnch processor.KernelPmpProc.
Require Import riscv.Platform.Run riscv.Platform.MinimalMMIO.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Lemma unsigned_pcZ a : 0 <= a < 2 ^ 32 -> Zmod.unsigned (pcZ a) = a.
Proof. intros H. unfold pcZ, ZToReg. rewrite Zmod.unsigned_of_Z. apply Z.mod_small. exact H. Qed.

(** (b) Sous [ArmedHW] (pmpcfg0 = cfgP0) et [PmpPc], le processus courant de [AutoQI] est le producteur. *)
Lemma armed_prod k curp ctxs qs m0 h0 :
  AutoQI k curp ctxs qs m0 -> h_pmpcfg0 h0 = cfgP0 -> PmpPc (RiscvMachine.getPc m0) h0 -> W2N curp = 0%nat.
Proof.
  intros (py & cp & hv & rp & rv & q0n & q1n & HR & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8) Hc Hp.
  destruct (Rch_facts _ _ _ _ _ _ _ _ HR) as (Ht3 & _ & _ & Hcp3 & HP3 & _).
  unfold PmpPc, CfgOfPc in Hp. rewrite Hc in Hp. destruct Hp as (A & B & C).
  destruct (W2N curp) as [ | [ | [ | x ] ] ] eqn:E.
  - reflexivity.
  - exfalso. destruct (Q1 eq_refl) as (Hpc & _). rewrite Hpc, unsigned_pcZ in C by (destruct Hcp3 as [Za | [Zb | Zc] ]; lia).
    specialize (C ltac:(destruct Hcp3 as [Za | [Zb | Zc] ]; lia)). unfold cfgP0, cfgP1 in C. lia.
  - exfalso. rewrite (proj1 (Q3 eq_refl)), unsigned_pcZ in A by (destruct HP3 as [Za | [Zb | Zc] ]; lia).
    specialize (A ltac:(destruct HP3 as [Za | [Zb | Zc] ]; lia)). unfold cfgP0, cfgP2 in A. lia.
  - lia.
Qed.

Print Assumptions armed_prod.

Open Scope Z_scope.
Local Notation ic k := (Z.of_nat (k mod 20)).
Local Notation sPP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

Section StepQO.
  Local Notation TrapAny := (TrapAnyG (@site UC_img)).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem good2L_pre_armedQIFI (cs : CS) k : forall s, Good2L imgP cs s -> QInfoI k s -> Unch img_mem xs_img2 s -> ArmedS s -> HiNone s ->
    runsTo XSI s (PreM (fun s' => (QQLF cs s' /\ PhaseIso imgP s s') /\ (QInfoI k s' \/ QInfoI (S k) s'))).
  Proof.
    intros s Hg HQI HU Harm Hhn.
    pose proof (stat2_img E_pcode_ex) as HS2.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hust & Hctx & Hpcc & Habs).
    pose proof (Harm curp ctxs qs R m0 mc0 h0 Hs HD) as (HArm & Hcfg).
    destruct HArm as (Hc0 & Hmeie0 & Hmtvm0).
    subst s.
    destruct HQI as (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h2 & Hs2 & HD2 & Hlog & HA).
    injection Hs2 as Hm2 Hmc2 Hh. subst m2 mc2.
    destruct (Dyn_wit_uniq _ _ _ _ _ _ _ _ _ _ _ _ _ HD HD2) as (E1 & E2 & E3). subst curp2 ctxs2 qs2.
    clear HD2.
    pose proof (armed_prod k curp ctxs qs m0 h0 HA Hc0 Hpcc) as Hc.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    destruct HA as (py & cp & hv & rp & rv & q0n & q1n & HR & HQ).
    rewrite Hc in HR.
    pose proof HQ as HQ0.
    destruct HQ0 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
    destruct (Q5 Hc) as (n & j & Hpc & HOK & HRW & Hsite & Hpx).
    assert (Hpc2 : RiscvMachine.getPc m0 = pcZ n) by exact Hpc. clear Hpc. rename Hpc2 into Hpc.
    destruct (ProdPcOK_range _ _ _ HOK) as (Hnr & Hjr).
    assert (Hnot : Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false).
    { rewrite Hpc. apply reg_eqb_pcZ_false; lia. }
    assert (HUst : USt (pcZ n) (RiscvMachine.getRegs m0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                      (RiscvMachine.getLog m0) h0 s0).
    { refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj Hpc (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))).
      rewrite Hnpc, Hpc. reflexivity. }
    assert (HUTw : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                                   TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t)).
    { refine (user_ut Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hust s0 _).
      refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                                  TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                                  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
                                     PW n j (psite n) (RiscvMachine.getRegs mu)))).
    { unfold UT. eapply runsToNonDet.runsTo_weaken;
        [exact (user_ut_cpp_xw (RiscvMachine.getRegs m0) n j (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                  (RiscvMachine.getLog m0) h0 HE0 Hc0 HOK HRW s0 HUst)|].
      intros t (Ha1 & Ha2 & Ha3 & Ha4). refine (conj _ (conj Ha2 (pack_trap h0 n j _ t Ha1 Ha3 Ha4))).
      unfold phase_log. rewrite Hnot. exact Ha1. }
    assert (HPP : forall t, (TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                             TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t) ->
                    mpmode t = Machine /\ exists lg', TrapAny lg' h0 t).
    { intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) (ex_intro (fun lg0 => TrapAny lg0 h0 t) _ HTA)). }
    pose proof (node_pmppc_A _ h0 s0 HPP Hok Hpmp eq_refl eq_refl Hal HUTw) as HPc0.
    assert (HE0c : UEnv cfgP0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) h0) by (rewrite <- Hc0; exact HE0).
    assert (HInv0 : ProdNodeQ (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0
                      (siteI py) (ic (pidx k hv q1n rv q0n)) s0).
    { exists n, j, (RiscvMachine.getRegs m0). exact (conj HOK (conj HRW (conj HUst (conj Hsite Hpx)))). }
    refine (UT_XSI_TAULHQI (UC := UC_img) _ img_mem xs_img2 s0 h0
              (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) _ _
              (ProdNodeQ (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0
                      (siteI py) (ic (pidx k hv q1n rv q0n)))
              eq_refl eq_refl Hprot HU Hnn Hal (nommio_P0 h0 Hpmp Hc0) (StConf_of_hw h0 Hpmp) Hhn HInv0
              (fun u mid HI Hmu Hs => prodnodeq_step _ _ _ _ _ _ u mid HE0c HI Hmu Hs) HUT _ _ _).
    - intros t (HTA & _) _ _. exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (ksafeGWI2_img 0%nat curp ctxs qs R m0 mc0 h0 sl _ t ltac:(rewrite img_npn; lia) HD Hpmp (CtxAll_CtxAllI _ 0%nat _ Hctx) HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hl & HNW & HC & Hoff & HCKN & HX2) HUt' _.
      apply runsToNonDet.runsToDone.
      refine (conj (conj (or_introl (conj (Good2L_of_CycPostI _ cs 0%nat curp ctxs qs _ _ ltac:(rewrite img_npn; lia) ltac:(rewrite img_npn; lia) Hc Habs HC)
                  (conj HUt' Hoff))) (phiso_trapram imgP s0 t t' h0 eq_refl (proj1 (proj2 HPt)) (highsame_cycpost imgP 0%nat curp ctxs qs R m0 mc0 h0 t t' HS2 HD HC)))
                  _).
      left. exact (GoodOQIbase_QInfoI _ _ (prod_next k curp ctxs qs R m0 mc0 h0 t t' n j py cp hv rp rv q0n q1n HD Hc HR HQ Hlog Hpc HOK Hsite Hpx (proj2 (proj2 HPt)) Hl HNW)).
    - intros u b HUu Hpc' Hun Hnn' Hal' Hl Hlo HMH HHN HIu Ht.
      pose proof Hpc' as (Hbc & Hcs & Hmd).
      assert (Hcs' : mpcsrs u = of_hw h0) by exact Hcs.
      assert (HUu' : UT u (fun t0 => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t0 /\
                                     TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t0)).
      { unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact HUu|]. intros t0 (A1 & A2 & _). exact (conj A1 A2). }
      assert (HPcu : PmpPc (RiscvMachine.getPc (getMachine (mpbase u))) h0).
      { refine (node_pmppc_A _ h0 u HPP Hok Hpmp Hcs' Hmd Hal' HUu'). }
      assert (HUu0 : UT u (fun t0 => mpmode t0 = Machine /\ TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t0)).
      { unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact HUu'|]. intros t0 (A1 & _). exact (conj (TrapAny_mode _ _ _ A1) A1). }
      (* AutoQI à la machine interrompue *)
      destruct HIu as (nu & iu & regsu & HOKu & HRWu & (_ & mu & mcu & Hueq & Hpcu_ & _ & Hrgu_ & _ & _ & Hlgu_) & Hpsu & Hpxu).
      assert (Hmu : getMachine (mpbase u) = mu) by (rewrite Hueq; reflexivity).
      assert (HAu : AutoQI k curp ctxs qs (getMachine (mpbase u))).
      { rewrite Hmu. exists py, cp, hv, rp, rv, q0n, q1n. refine (conj (eq_ind_r (fun z => Rch z py cp hv rp rv q0n q1n) HR Hc) _).
        refine (conj (fun E => _) (conj Q2 (conj (fun E => _) (conj Q4 (conj (fun _ => _) (conj (fun E => _) (conj Q7 Q8))))))).
        - exfalso. lia.
        - exfalso. lia.
        - exists nu, iu. refine (conj Hpcu_ (conj _ (conj _ (conj Hpsu Hpxu)))); rewrite Hrgu_; assumption.
        - exfalso. lia. }
      assert (Hlogu : RiscvMachine.getLog (getMachine (mpbase u)) = outlog k).
      { rewrite Hmu, Hlgu_. exact Hlog. }
      assert (HIO : r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) (fun s' => (QQLF cs s' /\ PhaseIso imgP s0 s') /\ (QInfoI k s' \/ QInfoI (S k) s'))).
      {
        refine (irq_obligation (Kset_of imgP curp ctxs qs) s0 (IrqPostGW imgP curp ctxs qs u) _ u Hmtvm0 Hpc' Hun eq_refl
                  (ksafeGIW_img curp ctxs qs R m0 mc0 h0 u HD Hpmp Hctx Hhi Hpc' Hal' HPcu) _).
        intros t HPost HUt HI. apply runsToNonDet.runsToDone.
        destruct HPost as (curp' & ctxs' & qs' & R' & m & mc & h3 & HB & HX).
        assert (HPostG : IrqPostG imgP curp ctxs qs u t) by (exists curp', ctxs', qs', R', m, mc, h3; exact HB).
        assert (HPI : PhaseIso imgP s0 t)
          by exact (phiso_of imgP s0 u t (fun x Hown => proj2 HMH x Hown) (highsame_irqpost imgP curp ctxs qs R m0 mc0 h0 u t HS2 HD HPostG)).
        pose proof (irq_post_autoQI k curp ctxs qs u t curp' ctxs' qs' R' m mc h3 HAu Hc HB HX) as HAn.
        destruct HB as (Hsf & HD' & Hpmp2 & Hhi2 & Hnpc2 & Hust2 & Hctxi & HPc2 & HAbs & Hcur' & Hpcu & Hregu & Hx2u & Hlog2 & Hoff & Hfr & Hdom & HW0 & HCKN).
        assert (HQn : QInfoI k t).
        { exists curp', ctxs', qs', R', m, mc, h3. refine (conj Hsf (conj HD' (conj _ HAn))).
          rewrite Hlog2. exact Hlogu. }
        subst t.
        assert (Hn : (1 < pr_npn imgP)%nat) by (vm_compute; repeat constructor).
        assert (Hne : W2N curp' <> W2N curp).
        { rewrite Hcur'. intros E.
          destruct (Nat.lt_ge_cases (W2N curp + 1) (pr_npn imgP)) as [Hl' | Hge].
          - rewrite Nat.mod_small in E by exact Hl'. lia.
          - assert (Hq : (W2N curp + 1)%nat = pr_npn imgP) by lia. rewrite Hq in E. rewrite Nat.mod_same in E by lia. lia. }
        assert (Hcurlt : (W2N curp < pr_npn imgP)%nat) by (rewrite img_npn; lia).
        pose proof (KStepIC.Dyn_pmpdyn imgP curp ctxs qs R m0 mc0 h0 HD) as (_ & HPmpC).
        assert (HCKN' : CsrKeepN (of_hw h0) (of_hw h3)).
        { change (CsrKeepN (mpcsrs u) (of_hw h3)) in HCKN. rewrite Hcs' in HCKN. exact HCKN. }
        pose proof (CsrKeep_cycle _ _ _ (CsrKeep_refl _) Hmeie0 HCKN') as HCK.
        pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HCKN')))))) as Hmeie2.
        pose proof (UT_PuB_node h0 s0 u Hc0 HPc0 HPcu Hl HUu0) as HUTpb.
        assert (Hsm : pmpsame (mpcsrs u) (of_hw h0)).
        { rewrite Hcs'. exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))). }
        assert (HXa : forall a, In a (RiscvMachine.getXAddrs (getMachine (mpbase u))) -> Acc (of_hw h0) a -> XProg a).
        { intros a Hin Hacc. exact (xa_acc_prog h0 a Hpmp (proj1 Hun a Hin) Hacc). }
        pose proof (irq_acc_mem_lo curp ctxs qs R m0 mc0 h0 curp' ctxs' qs' R' m mc h3 u HS2 HD Hhi Hpmp HD' Hhi2 Hfr Hdom Hlo) as HM.
        assert (HPmpC' : PmpC (cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs' (bits.of_Z 32 0)))) h0).
        { rewrite (HW0 (W2N curp) Hcurlt). exact HPmpC. }
        refine (conj (conj _ HPI) (or_introl HQn)).
        right.
        refine (conj _ (conj HUt Hoff)). left.
        exists (W2N curp), curp', ctxs', qs', R', m, mc, h3, u, (of_hw h0), h0.
        refine (conj _ (conj Hne (conj (Hust2 Hne) (conj HPc2 (conj (AbsRun_trans _ _ _ _ Habs HAbs) Hc0))))).
        refine (conj eq_refl (conj HD' (conj Hpmp2 (conj Hhi2 (conj Hnpc2 (conj Hcurlt (conj Hctxi
                  (conj (CfgInj_W0Same _ _ _ HW0 Hcfg) (conj _ (conj HCK Hmeie2)))))))))).
        refine (conj Hmd (conj Hcs' (conj HUTpb (conj Hsm (conj Hpcu (conj Hregu (conj Hnn' (conj HXa (conj HM (conj HPmpC' Hx2u)))))))))).
      }
      destruct HIO as [Hv Hr]. refine (conj Hv _).
      apply runsToNonDet.runsToDone. exact (conj eq_refl Hr).
  Qed.
End StepQO.

Print Assumptions good2L_pre_armedQIFI.
