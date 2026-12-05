(** * Contrat du producteur par pc avec a0/a1 au site d'envoi (c2, point (4), étape (ii-a)).

    Étend [KUConPcP] : [ProdRegsV] = [ProdRegs] + a0 = 0 de 0x2034 à 0x2074 et a1 = [msgw i] en 0x2044, 0x2070, 0x2074
    (le code du producteur : 0x2030 [a0 := 0], 0x2040 [lbu a1], rien n'écrit a0/a1 jusqu'à l'[ecall] de 0x2074).
    [user_ut_cpp_xv] : comme [user_ut_cpp_x], plus, quand le site est 0x2074, [TrapSV] : a0 = 0, a1 = [msgw (px8 n i)]
    et s0 = [px8 n i] à la trap, ce qu'exigent [decode_send] et [agree_send]. *)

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
Require Import KUConPcP.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope. Open Scope bool_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Section UConPcPV.
  Local Notation word := (bits 32).
  Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).
  Local Notation UTaddi := (UT_addi (width := 32)).
  Local Notation UTadd := (UT_add (width := 32)).
  Local Notation UTauipc := (UT_auipc (width := 32)).
  Local Notation UTjal := (UT_jal (width := 32)).
  Local Notation UTjalr := (UT_jalr (width := 32)).
  Local Notation UTlbu := (UT_lbu (width := 32)).
  Local Notation UTecall := (UT_ecall (Hw := eq_refl)).

  (** ** Prédicats *)

  (** [ProdRegs] plus : a0 = 0 de 0x2034 à 0x2074 (posé en 0x2030, rien ne l'écrit avant l'[ecall] de 0x2074) ;
      a1 = [msgw i] en 0x2044, 0x2070, 0x2074 (posé par le [lbu] de 0x2040, conservé par [jal] et [addi a7]). *)
  Definition ProdRegsV (n : Z) (r : regsT) (i : Z) : Prop :=
    ProdRegs n r i /\
    (0x2034 <= n <= 0x2074 -> getReg r 10 = ZToReg 0) /\
    ((n = 0x2044 \/ n = 0x2070 \/ n = 0x2074) -> getReg r 11 = msgw i).

  Definition TrapSV (h : HW) (x : Z) : MPrivMachine -> Prop :=
    fun t => exists m mc, TrapState h (sP m mc (of_hw h) User) t /\
      RiscvMachine.getPc m = pcZ 0x2074 /\ SendV x (RiscvMachine.getRegs m).

  Ltac pfetV HC HX k :=
    split;
    [ eapply (fetchable_nth _ _ prod_prog (pcZ 0x2000) k _ _ HC HX); [reflexivity | vm_compute; reflexivity]
    | match goal with
      | [Hp: PmpC ?c ?h0 |- pmp_fetchR (of_hw ?h0) User (regToZ_unsigned (pcZ ?n)) = true] =>
          apply (gate_code_fetch c h0 n); [first [left; split; [reflexivity | lia] | right; split; [reflexivity | lia] ] | exact Hp]
      end ].

  Ltac pstartV HE :=
    pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).

  Ltac rgV := rsimp; repeat rewrite add_ZToReg32; first [reflexivity | (unfold pcZ; reflexivity)].

  (** ** Côté send avec a0, a1 *)

  Lemma S74v regs mem xa lg h x : UEnv cfgP0 mem xa h -> getReg regs 17 = ZToReg 1 -> getReg regs 1 = pcZ 0x2048 ->
    getReg regs 8 = ZToReg x -> 0 <= x <= 19 -> getReg regs 10 = ZToReg 0 -> getReg regs 11 = msgw x ->
    UTs (USt (pcZ 0x2074) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV x r) (EqEnv mem xa) lg h).
  Proof.
    intros HE H17 Hra H8 Hs H10 H11. pstartV HE.
    eapply UTecall; [pfetV HC HX 29%nat | ].
    ftrap. exact (conj (conj H17 (conj Hra (ex_intro _ x (conj H8 Hs)))) (conj H8 (conj H10 H11))).
  Qed.

  Lemma S70v regs mem xa lg h x : UEnv cfgP0 mem xa h -> getReg regs 1 = pcZ 0x2048 ->
    getReg regs 8 = ZToReg x -> 0 <= x <= 19 -> getReg regs 10 = ZToReg 0 -> getReg regs 11 = msgw x ->
    UTs (USt (pcZ 0x2070) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV x r) (EqEnv mem xa) lg h).
  Proof.
    intros HE Hra H8 Hs H10 H11. pstartV HE.
    eapply UTaddi; [pfetV HC HX 28%nat | ]. pcn 0x2074.
    apply S74v; [exact HE | rgV | rsimp; exact Hra | rsimp; exact H8 | exact Hs | rsimp; exact H10 | rsimp; exact H11].
  Qed.

  Lemma S44v regs mem xa lg h x : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg x -> 0 <= x <= 19 ->
    getReg regs 10 = ZToReg 0 -> getReg regs 11 = msgw x ->
    UTs (USt (pcZ 0x2044) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV x r) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs H10 H11. pstartV HE.
    eapply UTjal; [pfetV HC HX 17%nat | vm_compute; reflexivity | ]. pcn 0x2070.
    apply S70v; [exact HE | rgV | rsimp; exact H8 | exact Hs | rsimp; exact H10 | rsimp; exact H11].
  Qed.

  Lemma S40v regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    getReg regs 13 = ZToReg (0x20a0 + s) -> getReg regs 10 = ZToReg 0 ->
    UTs (USt (pcZ 0x2040) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV s r) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs H13 H10. pstartV HE.
    pose proof (Hmsg s ltac:(lia)) as Hz0.
    eapply (UTlbu _ _ _ _ _ _ _ _ _ (msgz s));
      [ pfetV HC HX 16%nat
      | rsimp; rewrite H13; rewrite add_ZToReg32;
        apply (gate_code_load cfgP0); [left; split; [reflexivity | lia] | exact Hpmp | lia]
      | rsimp; rewrite H13; rewrite add_ZToReg32;
        replace (0x20a0 + s + 0) with (0x20a0 + s) by lia; exact Hz0
      | ].
    pcn 0x2044.
    apply S44v; [exact HE | rsimp; exact H8 | exact Hs | rsimp; exact H10 | rgV].
  Qed.

  Lemma S3cv regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    getReg regs 11 = ZToReg 0x20a0 -> getReg regs 10 = ZToReg 0 ->
    UTs (USt (pcZ 0x203c) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV s r) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs H11 H10. pstartV HE.
    eapply UTadd; [pfetV HC HX 15%nat | ]. pcn 0x2040.
    apply S40v; [exact HE | rsimp; exact H8 | exact Hs | rsimp; rewrite H11, H8; rgV | rsimp; exact H10].
  Qed.

  Lemma S38v regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    getReg regs 11 = ZToReg 0x2034 -> getReg regs 10 = ZToReg 0 ->
    UTs (USt (pcZ 0x2038) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV s r) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs H11 H10. pstartV HE.
    eapply UTaddi; [pfetV HC HX 14%nat | ]. pcn 0x203c.
    apply S3cv; [exact HE | rsimp; exact H8 | exact Hs | rsimp; rewrite H11; rgV | rsimp; exact H10].
  Qed.

  Lemma S34v regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    getReg regs 10 = ZToReg 0 ->
    UTs (USt (pcZ 0x2034) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV s r) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs H10. pstartV HE.
    eapply UTauipc; [pfetV HC HX 13%nat | ]. pcn 0x2038.
    apply S38v; [exact HE | rsimp; exact H8 | exact Hs | rgV | rsimp; exact H10].
  Qed.

  Lemma S6cv regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    UTs (USt (pcZ 0x206c) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV s r) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs. pstartV HE.
    eapply UTjal; [pfetV HC HX 27%nat | vm_compute; reflexivity | ]. pcn 0x2030.
    apply (phase_loop_top _ _ _ _ _ s); [exact HE | rsimp; exact H8 | exact Hs].
  Qed.

  (** ** Conclusions *)

  Lemma conc_SV regs n mem xa lg h x pe xx y :
    pe = 0x2074 -> xx = x -> y = x ->
    UTs (USt (pcZ n) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV x r) (EqEnv mem xa) lg h) ->
    UEnv cfgP0 mem xa h -> h_pmpcfg0 h = cfgP0 ->
    UTs (USt (pcZ n) regs mem xa lg h)
      (fun t => TrapAny lg h t /\ TrapRam h mem xa t /\ TrapSx h pe xx t /\ (pe = 0x2074 -> TrapSV h y t)).
  Proof.
    intros -> -> -> HU HE Hc0. eapply UTs_weak; [exact HU|]. intros t Ht.
    refine (conj _ (conj _ (conj _ _))).
    - refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x' H => eq_rect _ (fun c => UEnv c m x' h) (EqEnv_UEnv _ _ _ _ HE m x' H) _ (eq_sym Hc0)) _ _).
      + intros r Hr'. left. exact (conj eq_refl (proj1 Hr')).
      + apply cfgpc0; [lia | exact Hc0].
    - exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa)).
    - destruct Ht as (m & mc & H1 & H2 & H3 & _). exists m, mc. exact (conj H1 (conj H2 (proj1 (proj2 H3)))).
    - intros _. destruct Ht as (m & mc & H1 & H2 & H3 & _). exists m, mc. exact (conj H1 (conj H2 (proj2 H3))).
  Qed.

  Lemma conc_YV regs n mem xa lg h x pe xx y :
    pe = 0x2094 -> xx = x ->
    UTs (USt (pcZ n) regs mem xa lg h) (TrapAt 0x2094 (Ry x) (EqEnv mem xa) lg h) ->
    UEnv cfgP0 mem xa h -> h_pmpcfg0 h = cfgP0 ->
    UTs (USt (pcZ n) regs mem xa lg h)
      (fun t => TrapAny lg h t /\ TrapRam h mem xa t /\ TrapSx h pe xx t /\ (pe = 0x2074 -> TrapSV h y t)).
  Proof.
    intros -> -> HU HE Hc0. eapply UTs_weak; [exact HU|]. intros t Ht.
    refine (conj _ (conj _ (conj _ _))).
    - refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x' H => eq_rect _ (fun c => UEnv c m x' h) (EqEnv_UEnv _ _ _ _ HE m x' H) _ (eq_sym Hc0)) _ _).
      + intros r Hr'. right; left. exact (conj eq_refl (proj1 Hr')).
      + apply cfgpc0; [lia | exact Hc0].
    - exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa)).
    - destruct Ht as (m & mc & H1 & H2 & H3 & _). exists m, mc. exact (conj H1 (conj H2 (proj2 H3))).
    - intro H. exfalso. lia.
  Qed.

  Ltac cSV x := eapply (conc_SV _ _ _ _ _ _ x); [vm_compute; reflexivity | vm_compute; reflexivity | vm_compute; reflexivity | | assumption | assumption].
  Ltac cYV x := eapply (conc_YV _ _ _ _ _ _ x); [vm_compute; reflexivity | vm_compute; reflexivity | | assumption | assumption].

  (** Énoncé : comme [user_ut_cpp_x], plus [SendV (px8 n i)] à la trap quand le site est 0x2074. *)
  Theorem user_ut_cpp_xv regs n i mem xa lg h :
    UEnv (h_pmpcfg0 h) mem xa h -> h_pmpcfg0 h = cfgP0 ->
    ProdPcOK n (getReg regs 8) i -> ProdRegsV n regs i ->
    UTs (USt (pcZ n) regs mem xa lg h)
        (fun t => TrapAny (flogPcP n regs lg) h t /\ TrapRam h mem xa t /\ TrapSx h (psite n) (px8 n i) t /\
                  (psite n = 0x2074 -> TrapSV h (px8 n i) t)).
  Proof.
    intros HE0 Hc0 Hok (HR & V10 & V11). unfold flogPcP.
    assert (HE : UEnv cfgP0 mem xa h) by (rewrite <- Hc0; exact HE0).
    destruct HR as (R38 & R3c & R40 & R4c & R50 & R54 & R58 & R70 & R74 & R78 & R90 & R94 & R98).
    destruct Hok as (Hi & [ (Hn & H8) | [ (-> & H8 & Hne) | [ (Hn & H8) | (-> & Hi19) ] ] ]).
    - destruct Hn as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ] ] ] ] ] ] ] ] ].
      + cSV i. exact (phase_loop_top _ _ _ _ _ _ HE H8 Hi).
      + cSV i. exact (S34v _ _ _ _ _ _ HE H8 Hi (V10 ltac:(lia))).
      + cSV i. exact (S38v _ _ _ _ _ _ HE H8 Hi (R38 eq_refl) (V10 ltac:(lia))).
      + cSV i. exact (S3cv _ _ _ _ _ _ HE H8 Hi (R3c eq_refl) (V10 ltac:(lia))).
      + cSV i. exact (S40v _ _ _ _ _ _ HE H8 Hi (R40 eq_refl) (V10 ltac:(lia))).
      + cSV i. exact (S44v _ _ _ _ _ _ HE H8 Hi (V10 ltac:(lia)) (V11 ltac:(lia))).
      + cYV (nextz i). exact (Y48 _ _ _ _ _ _ HE H8 Hi).
      + cYV (nextz i). exact (Y4c _ _ _ _ _ _ HE H8 Hi (R4c eq_refl)).
      + cYV (nextz i). exact (Y50 _ _ _ _ _ _ HE H8 Hi (R50 eq_refl)).
      + cYV (nextz i). exact (Y54 _ _ _ _ _ _ HE H8 Hi (R54 eq_refl)).
      + cYV (nextz i). exact (Y58 _ _ _ _ _ _ HE H8 Hi (R58 eq_refl)).
      + cSV i. exact (S70v _ _ _ _ _ _ HE (R70 eq_refl) H8 Hi (V10 ltac:(lia)) (V11 ltac:(lia))).
      + cSV i. exact (S74v _ _ _ _ _ _ HE (proj1 (R74 eq_refl)) (proj2 (R74 eq_refl)) H8 Hi (V10 ltac:(lia)) (V11 ltac:(lia))).
      + cYV (nextz i). exact (Y78 _ _ _ _ _ _ HE (R78 eq_refl) H8 Hi).
    - assert (E : nextz i = i + 1) by (unfold nextz; rewrite (proj2 (Z.eqb_neq i 19) Hne); reflexivity).
      cYV (nextz i). rewrite E.
      exact (Y5c _ _ _ _ _ _ HE H8 ltac:(lia)).
    - pose proof (nextz_rng i Hi) as Hr.
      destruct Hn as [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ].
      + cYV (nextz i). exact (Y60 _ _ _ _ _ _ HE H8 Hr).
      + cYV (nextz i). exact (Y68 _ _ _ _ _ _ HE H8 Hr).
      + cSV (nextz i). exact (S6cv _ _ _ _ _ _ HE H8 Hr).
      + cYV (nextz i). exact (Y90 _ _ _ _ _ _ HE (R90 eq_refl) H8 Hr).
      + cYV (nextz i). exact (Y94 _ _ _ _ _ _ HE (proj1 (R94 eq_refl)) (proj2 (R94 eq_refl)) H8 Hr).
      + cSV (nextz i). exact (phase_yield_resume _ _ _ _ _ _ HE (R98 eq_refl) H8 Hr).
    - subst i. cYV 0. exact (Y64 _ _ _ _ _ HE).
  Qed.
End UConPcPV.

Print Assumptions user_ut_cpp_xv.
