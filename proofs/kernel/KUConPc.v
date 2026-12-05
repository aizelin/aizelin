(** * Contrat du consommateur par pc (c2, point (1) : le lien « pc, registres, journal »).

    CONCEPTION.  [KUConLog] borne le journal d'un nœud interrompu sémantiquement, mais la reprise après interruption
    exige le journal FINAL de la phase à partir du pc du nœud.  Or [x11] n'est pas conservé entre 0x3068 et 0x3044 :
    0x3068 : a0 := a1 (v) ; 0x306c : ret ; 0x3030 : t6 := -1 ; 0x3034 : beq a0, t6 ; 0x3038 : lui a1 ; 0x303c : addi a1 ;
    0x3040 : a2 := a0 << 16 ; 0x3044 : sw a2, 0(a1) ; 0x3048 : jal sys_yield (aucun écrit).  Donc :
      [cons_ev w lg]     = mmioStoreEvent (port 0x1001200c) (regToInt32 w) :: lg      (le [sw] d'un mot w) ;
      [CPcSt n r]        : pc [n] de 0x3068 à 0x3048 et registres requis par l'étape (ra = 0x3030 en 0x3068/0x306c,
                           t6 = -1 en 0x3034, a1 = 0x10012000 en 0x303c, a1 = port en 0x3040/0x3044) ;
      [flogPc n r lg]    : journal à la trap suivante (0x3074), selon le pc :
        0x3068 -> cons_out (x11) lg ; 0x306c, 0x3030, 0x3034 -> cons_out (x10) lg ;
        0x3038, 0x303c, 0x3040 -> cons_ev (x10 << 16) lg ; 0x3044 -> cons_ev (x12) lg ; 0x3048 -> lg.
    ÉNONCÉ FINAL : [user_ut_cpc] : pour tout pc [n] avec [CPcSt n regs], PMP du consommateur et [UEnv], toute exécution
    utilisateur depuis [USt (pcZ n) regs mem xa lg h] atteint une trap en un [site] (0x3074) avec journal
    [flogPc n regs lg], mémoire reliée par [RamOnly] ; et [user_ut_pcs] l'étend à [USt3] (pc de reprise d'avant), avec
    [flogPc = phase_log] sur ces pc (0x3068 coïncide). *)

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
Require Import processor.KernelPmpProc processor.KernelUSysR.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope. Open Scope bool_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Section UConPc.
  Local Notation word := (bits 32).
  Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
  Local Notation UTaddi := (UT_addi (width := 32)).
  Local Notation UTlui := (UT_lui (width := 32)).
  Local Notation UTslli := (UT_slli (width := 32)).
  Local Notation UTjal := (UT_jal (width := 32)).
  Local Notation UTjalr := (UT_jalr (width := 32)).
  Local Notation UTbeqt := (UT_beq_taken (width := 32)).
  Local Notation UTbeqn := (UT_beq_not (width := 32)).
  Local Notation UTswm := (UT_sw_mmio (width := 32)).
  Local Notation UTecall := (UT_ecall (Hw := eq_refl)).

  Definition cons_ev (w : word) (lg : list LogItem) : list LogItem :=
    mmioStoreEvent (n := 4) (pcZ 0x1001200c) (regToInt32 w) :: lg.

  Definition CPcSt (n : Z) (r : regsT) : Prop :=
    (n = 0x3068 /\ getReg r 1 = pcZ 0x3030) \/ (n = 0x306c /\ getReg r 1 = pcZ 0x3030) \/ n = 0x3030 \/
    (n = 0x3034 /\ getReg r 31 = ZToReg (-1)) \/ n = 0x3038 \/ (n = 0x303c /\ getReg r 11 = ZToReg 268509184) \/
    (n = 0x3040 /\ getReg r 11 = ZToReg 268509196) \/ (n = 0x3044 /\ getReg r 11 = ZToReg 268509196) \/ n = 0x3048.

  Definition flogPc (n : Z) (r : regsT) (lg : list LogItem) : list LogItem :=
    if (Z.eqb n 0x3068) then cons_out (getReg r 11) lg
    else if (Z.eqb n 0x306c) || (Z.eqb n 0x3030) || (Z.eqb n 0x3034) then cons_out (getReg r 10) lg
    else if (Z.eqb n 0x3038) || (Z.eqb n 0x303c) || (Z.eqb n 0x3040) then cons_ev (Utility.sll (getReg r 10) 16) lg
    else if (Z.eqb n 0x3044) then cons_ev (getReg r 12) lg
    else lg.

  Definition Fin (n : Z) (regs : regsT) mem xa lg h (LG : list LogItem) :=
    UTs (USt (pcZ n) regs mem xa lg h)
        (TrapAt 0x3074 (fun r => CYieldRp r) (fun m x => UEnv cfgP1 m x h /\ RamOnly cfgP1 mem xa m x) LG h).

  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Lemma pc3048 regs mem xa lg h : UEnv cfgP1 mem xa h -> Fin 0x3048 regs mem xa lg h lg.
  Proof.
    intros HE. eapply UTs_weak; [exact (cphase_tailR regs mem xa lg h _ HE eq_refl)|].
    intros t (m & mc & H1 & H2 & H3 & H4 & H5). exists m, mc.
    exact (conj H1 (conj H2 (conj (proj1 H3) (conj H4 H5)))).
  Qed.

  Ltac cfetch HC HX k :=
    split;
    [ eapply (fetchable_nth _ _ cons_prog (pcZ 0x3000) k _ _ HC HX); [reflexivity | vm_compute; reflexivity]
    | match goal with
      | [Hp: PmpC ?c ?h0 |- pmp_fetchR (of_hw ?h0) User (regToZ_unsigned (pcZ ?n)) = true] =>
          apply (gate_code_fetch c h0 n); [first [left; split; [reflexivity | lia] | right; split; [reflexivity | lia] ] | exact Hp]
      end ].

  Ltac fin_start HE :=
    pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HC & HX & Hl0 & _ & _).

  Lemma pc3044 regs mem xa lg h w : UEnv cfgP1 mem xa h -> getReg regs 11 = ZToReg 268509196 -> getReg regs 12 = w ->
    Fin 0x3044 regs mem xa lg h (cons_ev w lg).
  Proof.
    intros HE H11 H12. fin_start HE.
    eapply UTswm;
      [ cfetch HC HX 17%nat
      | rewrite H11, add_ZToReg32; exact (gate_mmio h Hpmp)
      | rewrite H11, add_ZToReg32; exact (store_none_led _ _ Hl0)
      | rewrite H11, add_ZToReg32; exact (proj1 Hled)
      | rewrite H11, add_ZToReg32; exact (proj2 Hled)
      | ].
    rewrite H11, H12, add_ZToReg32. pcn 0x3048.
    eapply UTs_weak; [eapply (cphase_tailR _ _ _ _ _ _ (UEnv_mmio cfgP1 _ _ _ HE) eq_refl) | ].
    intros t (m & mc & H1 & H2 & H3 & H4 & H5). exists m, mc.
    refine (conj H1 (conj H2 (conj (proj1 H3) (conj _ H5)))).
    destruct H4 as (HE' & HR'). exact (conj HE' (RamOnly_trans _ _ _ _ _ _ _ (RamOnly_led _ mem xa) HR')).
  Qed.

  Lemma pc3040 regs mem xa lg h v : UEnv cfgP1 mem xa h -> getReg regs 11 = ZToReg 268509196 -> getReg regs 10 = v ->
    Fin 0x3040 regs mem xa lg h (cons_ev (Utility.sll v 16) lg).
  Proof.
    intros HE H11 H10. fin_start HE.
    eapply UTslli; [cfetch HC HX 16%nat | ]. pcn 0x3044.
    apply pc3044; [exact HE | rsimp; exact H11 | rsimp; rewrite H10; reflexivity].
  Qed.

  Lemma pc303c regs mem xa lg h v : UEnv cfgP1 mem xa h -> getReg regs 11 = ZToReg 268509184 -> getReg regs 10 = v ->
    Fin 0x303c regs mem xa lg h (cons_ev (Utility.sll v 16) lg).
  Proof.
    intros HE H11 H10. fin_start HE.
    eapply UTaddi; [cfetch HC HX 15%nat | ]. pcn 0x3040.
    apply pc3040; [exact HE | rsimp; rewrite H11; repeat rewrite add_ZToReg32; reflexivity | rsimp; exact H10].
  Qed.

  Lemma pc3038 regs mem xa lg h v : UEnv cfgP1 mem xa h -> getReg regs 10 = v ->
    Fin 0x3038 regs mem xa lg h (cons_ev (Utility.sll v 16) lg).
  Proof.
    intros HE H10. fin_start HE.
    eapply UTlui; [cfetch HC HX 14%nat | ]. pcn 0x303c.
    apply pc303c; [exact HE | rsimp; repeat rewrite add_ZToReg32; reflexivity | rsimp; exact H10].
  Qed.

  Lemma pc3034 regs mem xa lg h v : UEnv cfgP1 mem xa h -> getReg regs 31 = ZToReg (-1) -> getReg regs 10 = v ->
    Fin 0x3034 regs mem xa lg h (cons_out v lg).
  Proof.
    intros HE H31 H10. fin_start HE.
    unfold cons_out. destruct (Utility.reg_eqb v (ZToReg (-1))) eqn:Hb.
    - eapply UTbeqt; [cfetch HC HX 13%nat | rewrite H31, H10; exact Hb | vm_compute; reflexivity | ].
      pcn 0x3048. apply pc3048. exact HE.
    - eapply UTbeqn; [cfetch HC HX 13%nat | rewrite H31, H10; exact Hb | ]. pcn 0x3038.
      apply pc3038; [exact HE | exact H10].
  Qed.

  Lemma pc3030 regs mem xa lg h v : UEnv cfgP1 mem xa h -> getReg regs 10 = v ->
    Fin 0x3030 regs mem xa lg h (cons_out v lg).
  Proof.
    intros HE H10. fin_start HE.
    eapply UTaddi; [cfetch HC HX 12%nat | ]. pcn 0x3034.
    apply pc3034; [exact HE | rsimp; repeat rewrite add_ZToReg32; reflexivity | rsimp; exact H10].
  Qed.

  Lemma pc306c regs mem xa lg h v : UEnv cfgP1 mem xa h -> getReg regs 1 = pcZ 0x3030 -> getReg regs 10 = v ->
    Fin 0x306c regs mem xa lg h (cons_out v lg).
  Proof.
    intros HE Hra H10. fin_start HE.
    eapply UTjalr; [cfetch HC HX 27%nat | rsimp; rewrite Hra; vm_compute; reflexivity | ].
    rewrite setReg_0; rsimp; rewrite Hra; pcn 0x3030.
    apply pc3030; [exact HE | rsimp; exact H10].
  Qed.

  Lemma pc3068 regs mem xa lg h : UEnv cfgP1 mem xa h -> getReg regs 1 = pcZ 0x3030 ->
    Fin 0x3068 regs mem xa lg h (cons_out (getReg regs 11) lg).
  Proof.
    intros HE Hra. fin_start HE.
    assert (Ha0: Utility.add (getReg regs 11) (ZToReg 0) = getReg regs 11) by exact (add_of_Z0 _).
    eapply UTaddi; [cfetch HC HX 26%nat | ]. pcn 0x306c.
    apply pc306c; [exact HE | rsimp; exact Hra | rsimp; exact Ha0].
  Qed.

  Lemma fin_conc n regs mem xa lg h LG :
    Fin n regs mem xa lg h LG -> h_pmpcfg0 h = cfgP1 -> 0x3000 <= n ->
    UTs (USt (pcZ n) regs mem xa lg h) (fun t => TrapAny LG h t /\ TrapRam h mem xa t).
  Proof.
    intros HF Hc1 Hn. eapply UTs_weak; [exact HF|].
    intros t Ht. split.
    - refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => eq_rect _ (fun c => UEnv c m x h) (proj1 H) _ (eq_sym Hc1)) _ _).
      + intros r Hr'. right; right; right; left. exact (conj eq_refl Hr').
      + apply cfgpc1; [lia | exact Hc1].
    - exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (fun m x H => eq_rect _ (fun c => RamOnly c mem xa m x) (proj2 H) _ (eq_sym Hc1))).
  Qed.

  (** Énoncé final : [user_ut] du consommateur par pc intermédiaire de la phase 0x3068 -> trap de 0x3074. *)
  Theorem user_ut_cpc regs n mem xa lg h :
    UEnv (h_pmpcfg0 h) mem xa h -> h_pmpcfg0 h = cfgP1 -> CPcSt n regs ->
    UTs (USt (pcZ n) regs mem xa lg h) (fun t => TrapAny (flogPc n regs lg) h t /\ TrapRam h mem xa t).
  Proof.
    intros HE0 Hc1 H.
    assert (HE : UEnv cfgP1 mem xa h) by (rewrite <- Hc1; exact HE0).
    destruct H as [(-> & Hra) | [(-> & Hra) | [-> | [(-> & H31) | [-> | [(-> & H11) | [(-> & H11) | [(-> & H11) | ->] ] ] ] ] ] ] ].
    - exact (fin_conc _ _ _ _ _ _ _ (pc3068 regs mem xa lg h HE Hra) Hc1 ltac:(lia)).
    - exact (fin_conc _ _ _ _ _ _ _ (pc306c regs mem xa lg h _ HE Hra eq_refl) Hc1 ltac:(lia)).
    - exact (fin_conc _ _ _ _ _ _ _ (pc3030 regs mem xa lg h _ HE eq_refl) Hc1 ltac:(lia)).
    - exact (fin_conc _ _ _ _ _ _ _ (pc3034 regs mem xa lg h _ HE H31 eq_refl) Hc1 ltac:(lia)).
    - exact (fin_conc _ _ _ _ _ _ _ (pc3038 regs mem xa lg h _ HE eq_refl) Hc1 ltac:(lia)).
    - exact (fin_conc _ _ _ _ _ _ _ (pc303c regs mem xa lg h _ HE H11 eq_refl) Hc1 ltac:(lia)).
    - exact (fin_conc _ _ _ _ _ _ _ (pc3040 regs mem xa lg h _ HE H11 eq_refl) Hc1 ltac:(lia)).
    - exact (fin_conc _ _ _ _ _ _ _ (pc3044 regs mem xa lg h _ HE H11 eq_refl) Hc1 ltac:(lia)).
    - exact (fin_conc _ _ _ _ _ _ _ (pc3048 regs mem xa lg h HE) Hc1 ltac:(lia)).
  Qed.
End UConPc.

Print Assumptions user_ut_cpc.
