(** * Contrat du producteur par pc (c2, point (4), étape (i)).

    Pendant à [KUConPc] pour le processus 0 (code dans [0x2000, 0x3000), PMP [cfgP0], aucun écrit MMIO) : un nœud
    interrompu du producteur est repris à un pc quelconque de la boucle 0x2030-0x2098, pas seulement aux trois points
    de [USt3].  Le code (index = (pc - 0x2000)/4) :
      0x2030 a0 := 0 ; 0x2034 auipc a1 ; 0x2038 a1 += 108 ; 0x203c a3 := a1 + s0 ; 0x2040 lbu a1, 0(a3) ;
      0x2044 jal ra, sys_send (0x2070) ; 0x2048 auipc a2 ; 0x204c a2 += 88 ; 0x2050 a5 := a2 + s0 ; 0x2054 lbu a4, 1(a5) ;
      0x2058 beq a4, 0, 0x2064 ; 0x205c s0 += 1 ; 0x2060 jal 0x2068 ; 0x2064 s0 := 0 ; 0x2068 jal ra, sys_yield (0x2090) ;
      0x206c jal 0x2030 ; 0x2070 a7 := 1 ; 0x2074 ecall (send) ; 0x2078 ret ; 0x2090 a7 := 0 ; 0x2094 ecall (yield) ;
      0x2098 ret.
    [i] est l'indice du caractère du cycle en cours (celui que 0x2074 envoie) : s0 vaut [i] de 0x2030 à 0x205c et de
    0x2070 à 0x2078, [nextz i] de 0x2060 à 0x206c et de 0x2090 à 0x2098 (0x2064 : [i = 19], s0 quelconque).
    ÉNONCÉ FINAL : [user_ut_cpp] : pour tout pc [n] avec [ProdPcSt n regs i] (s0 = [ProdPcOK], autres registres
    [ProdRegs]), PMP du producteur et [UEnv], toute exécution utilisateur depuis [USt (pcZ n) regs mem xa lg h] atteint une
    trap en un site de [TrapSite] avec le journal [lg] INCHANGÉ ([flogPcP = lg] : le producteur n'écrit jamais en MMIO),
    mémoire reliée par [RamOnly].  [user_ut_cpp_x] précise le site ([psite]) et la valeur de s0 à la trap ([px8]).
    Hors périmètre : le prologue 0x2004-0x202c (sp, rangements) et 0x2000 (déjà dans [USt3]), 0x200c-0x2014. *)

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

Section UConPcP.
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

  (** ** Les prédicats d'entrée *)

  (** s0 attendu selon le pc de boucle ; [i] est l'indice du cycle (0 à 19). *)
  Definition ProdPcOK (n : Z) (x8 : word) (i : Z) : Prop :=
    0 <= i <= 19 /\
    ( ((n = 0x2030 \/ n = 0x2034 \/ n = 0x2038 \/ n = 0x203c \/ n = 0x2040 \/ n = 0x2044 \/ n = 0x2048 \/ n = 0x204c \/
       n = 0x2050 \/ n = 0x2054 \/ n = 0x2058 \/ n = 0x2070 \/ n = 0x2074 \/ n = 0x2078) /\ x8 = ZToReg i)
    \/ (n = 0x205c /\ x8 = ZToReg i /\ i <> 19)
    \/ ((n = 0x2060 \/ n = 0x2068 \/ n = 0x206c \/ n = 0x2090 \/ n = 0x2094 \/ n = 0x2098) /\ x8 = ZToReg (nextz i))
    \/ (n = 0x2064 /\ i = 19) ).

  (** Les autres registres requis par le pc (a1, a2, a3, a4, a5, a7, ra). *)
  Definition ProdRegs (n : Z) (r : regsT) (i : Z) : Prop :=
    (n = 0x2038 -> getReg r 11 = ZToReg 0x2034) /\
    (n = 0x203c -> getReg r 11 = ZToReg 0x20a0) /\
    (n = 0x2040 -> getReg r 13 = ZToReg (0x20a0 + i)) /\
    (n = 0x204c -> getReg r 12 = ZToReg 0x2048) /\
    (n = 0x2050 -> getReg r 12 = ZToReg 0x20a0) /\
    (n = 0x2054 -> getReg r 15 = ZToReg (0x20a0 + i)) /\
    (n = 0x2058 -> Utility.reg_eqb (getReg r 14) (ZToReg 0) = Z.eqb i 19) /\
    (n = 0x2070 -> getReg r 1 = pcZ 0x2048) /\
    (n = 0x2074 -> getReg r 17 = ZToReg 1 /\ getReg r 1 = pcZ 0x2048) /\
    (n = 0x2078 -> getReg r 1 = pcZ 0x2048) /\
    (n = 0x2090 -> getReg r 1 = pcZ 0x206c) /\
    (n = 0x2094 -> getReg r 17 = ZToReg 0 /\ getReg r 1 = pcZ 0x206c) /\
    (n = 0x2098 -> getReg r 1 = pcZ 0x206c).

  Definition ProdPcSt (n : Z) (r : regsT) (i : Z) : Prop := ProdPcOK n (getReg r 8) i /\ ProdRegs n r i.

  (** Le journal à la trap suivante : inchangé (aucun écrit MMIO du producteur). *)
  Definition flogPcP (n : Z) (r : regsT) (lg : list LogItem) : list LogItem := lg.

  (** Site de la trap et s0 à la trap. *)
  Definition psite (n : Z) : Z :=
    if (Z.leb n 0x2044) || (Z.eqb n 0x2070) || (Z.eqb n 0x2074) || (Z.eqb n 0x206c) || (Z.eqb n 0x2098) then 0x2074 else 0x2094.
  Definition px8 (n i : Z) : Z :=
    if (Z.leb n 0x2044) || (Z.eqb n 0x2070) || (Z.eqb n 0x2074) then i else nextz i.

  Definition TrapSx (h : HW) (pcE x : Z) : MPrivMachine -> Prop :=
    fun t => exists m mc, TrapState h (sP m mc (of_hw h) User) t /\
      RiscvMachine.getPc m = pcZ pcE /\ getReg (RiscvMachine.getRegs m) 8 = ZToReg x.

  Lemma nextz_rng s : 0 <= s <= 19 -> 0 <= nextz s <= 19.
  Proof. intros H. unfold nextz. destruct (Z.eqb s 19) eqn:E; [lia | apply Z.eqb_neq in E; lia]. Qed.

  Definition Rs (x : Z) (r : regsT) : Prop := SendRp r /\ getReg r 8 = ZToReg x.
  Definition Ry (x : Z) (r : regsT) : Prop := YieldRp r /\ getReg r 8 = ZToReg x.

  Lemma TrapAt_Rp pcE (Rp Rp' : regsT -> Prop) E lg h t :
    (forall r, Rp r -> Rp' r) -> TrapAt pcE Rp E lg h t -> TrapAt pcE Rp' E lg h t.
  Proof.
    intros HR (m & mc & H1 & H2 & H3 & H4 & H5). exists m, mc.
    exact (conj H1 (conj H2 (conj (HR _ H3) (conj H4 H5)))).
  Qed.

  Lemma UTsRp Q pcE (Rp Rp' : regsT -> Prop) E lg h :
    UTs Q (TrapAt pcE Rp E lg h) -> (forall r, Rp r -> Rp' r) -> UTs Q (TrapAt pcE Rp' E lg h).
  Proof. intros H HR. eapply UTs_weak; [exact H|]. intros t Ht. exact (TrapAt_Rp _ _ _ _ _ _ _ HR Ht). Qed.

  Ltac pfet HC HX k :=
    split;
    [ eapply (fetchable_nth _ _ prod_prog (pcZ 0x2000) k _ _ HC HX); [reflexivity | vm_compute; reflexivity]
    | match goal with
      | [Hp: PmpC ?c ?h0 |- pmp_fetchR (of_hw ?h0) User (regToZ_unsigned (pcZ ?n)) = true] =>
          apply (gate_code_fetch c h0 n); [first [left; split; [reflexivity | lia] | right; split; [reflexivity | lia] ] | exact Hp]
      end ].

  Ltac pstart HE :=
    pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).

  Ltac rg := rsimp; repeat rewrite add_ZToReg32; first [reflexivity | (unfold pcZ; reflexivity)].

  (** ** Côté yield *)

  Lemma Y94 regs mem xa lg h x : UEnv cfgP0 mem xa h -> getReg regs 17 = ZToReg 0 -> getReg regs 1 = pcZ 0x206c ->
    getReg regs 8 = ZToReg x -> 0 <= x <= 19 ->
    UTs (USt (pcZ 0x2094) regs mem xa lg h) (TrapAt 0x2094 (Ry x) (EqEnv mem xa) lg h).
  Proof.
    intros HE H17 Hra H8 Hs. pstart HE.
    eapply UTecall; [pfet HC HX 37%nat | ].
    ftrap. exact (conj (conj H17 (conj Hra (ex_intro _ x (conj H8 Hs)))) H8).
  Qed.

  Lemma Y90 regs mem xa lg h x : UEnv cfgP0 mem xa h -> getReg regs 1 = pcZ 0x206c -> getReg regs 8 = ZToReg x -> 0 <= x <= 19 ->
    UTs (USt (pcZ 0x2090) regs mem xa lg h) (TrapAt 0x2094 (Ry x) (EqEnv mem xa) lg h).
  Proof.
    intros HE Hra H8 Hs. pstart HE.
    eapply UTaddi; [pfet HC HX 36%nat | ]. pcn 0x2094.
    apply Y94; [exact HE | rg | rsimp; exact Hra | rsimp; exact H8 | exact Hs].
  Qed.

  Lemma Y68 regs mem xa lg h x : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg x -> 0 <= x <= 19 ->
    UTs (USt (pcZ 0x2068) regs mem xa lg h) (TrapAt 0x2094 (Ry x) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs. pstart HE.
    eapply UTjal; [pfet HC HX 26%nat | vm_compute; reflexivity | ]. pcn 0x2090.
    apply Y90; [exact HE | rg | rsimp; exact H8 | exact Hs].
  Qed.

  Lemma Y64 regs mem xa lg h : UEnv cfgP0 mem xa h ->
    UTs (USt (pcZ 0x2064) regs mem xa lg h) (TrapAt 0x2094 (Ry 0) (EqEnv mem xa) lg h).
  Proof.
    intros HE. pstart HE.
    eapply UTaddi; [pfet HC HX 25%nat | ]. pcn 0x2068.
    apply Y68; [exact HE | rg | lia].
  Qed.

  Lemma Y60 regs mem xa lg h x : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg x -> 0 <= x <= 19 ->
    UTs (USt (pcZ 0x2060) regs mem xa lg h) (TrapAt 0x2094 (Ry x) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs. pstart HE.
    eapply UTjal; [pfet HC HX 24%nat | vm_compute; reflexivity | ]. pcn 0x2068.
    apply Y68; [exact HE | rsimp; exact H8 | exact Hs].
  Qed.

  Lemma Y5c regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 18 ->
    UTs (USt (pcZ 0x205c) regs mem xa lg h) (TrapAt 0x2094 (Ry (s + 1)) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs. pstart HE.
    eapply UTaddi; [pfet HC HX 23%nat | ]. pcn 0x2060.
    apply Y60; [exact HE | rsimp; rewrite H8; rg | lia].
  Qed.

  Lemma Y58 regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    Utility.reg_eqb (getReg regs 14) (ZToReg 0) = Z.eqb s 19 ->
    UTs (USt (pcZ 0x2058) regs mem xa lg h) (TrapAt 0x2094 (Ry (nextz s)) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs H14.
    eapply UTsRp; [exact (phase_beq regs mem xa lg h s (getReg regs 11) HE H8 Hs H14 eq_refl) | ].
    intros r (H1 & H2 & _). exact (conj H1 H2).
  Qed.

  Lemma Y54 regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    getReg regs 15 = ZToReg (0x20a0 + s) ->
    UTs (USt (pcZ 0x2054) regs mem xa lg h) (TrapAt 0x2094 (Ry (nextz s)) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs H15. pstart HE.
    pose proof (Hmsg (s + 1) ltac:(lia)) as Hz1.
    eapply (UTlbu _ _ _ _ _ _ _ _ _ (msgz (s + 1)));
      [ pfet HC HX 21%nat
      | rsimp; rewrite H15; rewrite add_ZToReg32;
        apply (gate_code_load cfgP0); [left; split; [reflexivity | lia] | exact Hpmp | lia]
      | rsimp; rewrite H15; rewrite add_ZToReg32;
        replace (0x20a0 + s + 1) with (0x20a0 + (s + 1)) by lia; exact Hz1
      | ].
    pcn 0x2058.
    apply Y58; [exact HE | rsimp; exact H8 | exact Hs | rsimp; exact (msgw_next_zero s Hs)].
  Qed.

  Lemma Y50 regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    getReg regs 12 = ZToReg 0x20a0 ->
    UTs (USt (pcZ 0x2050) regs mem xa lg h) (TrapAt 0x2094 (Ry (nextz s)) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs H12. pstart HE.
    eapply UTadd; [pfet HC HX 20%nat | ]. pcn 0x2054.
    apply Y54; [exact HE | rsimp; exact H8 | exact Hs | rsimp; rewrite H12, H8; rg].
  Qed.

  Lemma Y4c regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    getReg regs 12 = ZToReg 0x2048 ->
    UTs (USt (pcZ 0x204c) regs mem xa lg h) (TrapAt 0x2094 (Ry (nextz s)) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs H12. pstart HE.
    eapply UTaddi; [pfet HC HX 19%nat | ]. pcn 0x2050.
    apply Y50; [exact HE | rsimp; exact H8 | exact Hs | rsimp; rewrite H12; rg].
  Qed.

  Lemma Y48 regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    UTs (USt (pcZ 0x2048) regs mem xa lg h) (TrapAt 0x2094 (Ry (nextz s)) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs. pstart HE.
    eapply UTauipc; [pfet HC HX 18%nat | ]. pcn 0x204c.
    apply Y4c; [exact HE | rsimp; exact H8 | exact Hs | rg].
  Qed.

  (** ** Côté send *)

  Lemma S74 regs mem xa lg h x : UEnv cfgP0 mem xa h -> getReg regs 17 = ZToReg 1 -> getReg regs 1 = pcZ 0x2048 ->
    getReg regs 8 = ZToReg x -> 0 <= x <= 19 ->
    UTs (USt (pcZ 0x2074) regs mem xa lg h) (TrapAt 0x2074 (Rs x) (EqEnv mem xa) lg h).
  Proof.
    intros HE H17 Hra H8 Hs. pstart HE.
    eapply UTecall; [pfet HC HX 29%nat | ].
    ftrap. exact (conj (conj H17 (conj Hra (ex_intro _ x (conj H8 Hs)))) H8).
  Qed.

  Lemma S70 regs mem xa lg h x : UEnv cfgP0 mem xa h -> getReg regs 1 = pcZ 0x2048 ->
    getReg regs 8 = ZToReg x -> 0 <= x <= 19 ->
    UTs (USt (pcZ 0x2070) regs mem xa lg h) (TrapAt 0x2074 (Rs x) (EqEnv mem xa) lg h).
  Proof.
    intros HE Hra H8 Hs. pstart HE.
    eapply UTaddi; [pfet HC HX 28%nat | ]. pcn 0x2074.
    apply S74; [exact HE | rg | rsimp; exact Hra | rsimp; exact H8 | exact Hs].
  Qed.

  Lemma S44 regs mem xa lg h x : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg x -> 0 <= x <= 19 ->
    UTs (USt (pcZ 0x2044) regs mem xa lg h) (TrapAt 0x2074 (Rs x) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs. pstart HE.
    eapply UTjal; [pfet HC HX 17%nat | vm_compute; reflexivity | ]. pcn 0x2070.
    apply S70; [exact HE | rg | rsimp; exact H8 | exact Hs].
  Qed.

  Lemma S40 regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    getReg regs 13 = ZToReg (0x20a0 + s) ->
    UTs (USt (pcZ 0x2040) regs mem xa lg h) (TrapAt 0x2074 (Rs s) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs H13. pstart HE.
    pose proof (Hmsg s ltac:(lia)) as Hz0.
    eapply (UTlbu _ _ _ _ _ _ _ _ _ (msgz s));
      [ pfet HC HX 16%nat
      | rsimp; rewrite H13; rewrite add_ZToReg32;
        apply (gate_code_load cfgP0); [left; split; [reflexivity | lia] | exact Hpmp | lia]
      | rsimp; rewrite H13; rewrite add_ZToReg32;
        replace (0x20a0 + s + 0) with (0x20a0 + s) by lia; exact Hz0
      | ].
    pcn 0x2044.
    apply S44; [exact HE | rsimp; exact H8 | exact Hs].
  Qed.

  Lemma S3c regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    getReg regs 11 = ZToReg 0x20a0 ->
    UTs (USt (pcZ 0x203c) regs mem xa lg h) (TrapAt 0x2074 (Rs s) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs H11. pstart HE.
    eapply UTadd; [pfet HC HX 15%nat | ]. pcn 0x2040.
    apply S40; [exact HE | rsimp; exact H8 | exact Hs | rsimp; rewrite H11, H8; rg].
  Qed.

  Lemma S38 regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    getReg regs 11 = ZToReg 0x2034 ->
    UTs (USt (pcZ 0x2038) regs mem xa lg h) (TrapAt 0x2074 (Rs s) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs H11. pstart HE.
    eapply UTaddi; [pfet HC HX 14%nat | ]. pcn 0x203c.
    apply S3c; [exact HE | rsimp; exact H8 | exact Hs | rsimp; rewrite H11; rg].
  Qed.

  Lemma S34 regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    UTs (USt (pcZ 0x2034) regs mem xa lg h) (TrapAt 0x2074 (Rs s) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs. pstart HE.
    eapply UTauipc; [pfet HC HX 13%nat | ]. pcn 0x2038.
    apply S38; [exact HE | rsimp; exact H8 | exact Hs | rg].
  Qed.

  Lemma S30 regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    UTs (USt (pcZ 0x2030) regs mem xa lg h) (TrapAt 0x2074 (Rs s) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs.
    eapply UTsRp; [exact (phase_loop_top regs mem xa lg h s HE H8 Hs) | ].
    intros r (H1 & H2 & _). exact (conj H1 H2).
  Qed.

  Lemma S6c regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    UTs (USt (pcZ 0x206c) regs mem xa lg h) (TrapAt 0x2074 (Rs s) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs. pstart HE.
    eapply UTjal; [pfet HC HX 27%nat | vm_compute; reflexivity | ]. pcn 0x2030.
    apply S30; [exact HE | rsimp; exact H8 | exact Hs].
  Qed.

  Lemma S98 regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 1 = pcZ 0x206c -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    UTs (USt (pcZ 0x2098) regs mem xa lg h) (TrapAt 0x2074 (Rs s) (EqEnv mem xa) lg h).
  Proof.
    intros HE Hra H8 Hs.
    eapply UTsRp; [exact (phase_yield_resume regs mem xa lg h s HE Hra H8 Hs) | ].
    intros r (H1 & H2 & _). exact (conj H1 H2).
  Qed.

  Lemma Y78 regs mem xa lg h s : UEnv cfgP0 mem xa h -> getReg regs 1 = pcZ 0x2048 -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    UTs (USt (pcZ 0x2078) regs mem xa lg h) (TrapAt 0x2094 (Ry (nextz s)) (EqEnv mem xa) lg h).
  Proof.
    intros HE Hra H8 Hs.
    eapply UTsRp; [exact (phase_send_resume regs mem xa lg h s (getReg regs 11) HE Hra H8 Hs eq_refl) | ].
    intros r (H1 & H2 & _). exact (conj H1 H2).
  Qed.

  (** ** Conclusion : [TrapAny] ∧ [TrapRam] ∧ site et s0 *)

  Lemma conc_S regs n mem xa lg h x pe xx :
    pe = 0x2074 -> xx = x ->
    UTs (USt (pcZ n) regs mem xa lg h) (TrapAt 0x2074 (Rs x) (EqEnv mem xa) lg h) ->
    UEnv cfgP0 mem xa h -> h_pmpcfg0 h = cfgP0 ->
    UTs (USt (pcZ n) regs mem xa lg h) (fun t => TrapAny lg h t /\ TrapRam h mem xa t /\ TrapSx h pe xx t).
  Proof.
    intros -> -> HU HE Hc0. eapply UTs_weak; [exact HU|]. intros t Ht.
    refine (conj _ (conj _ _)).
    - refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x' H => eq_rect _ (fun c => UEnv c m x' h) (EqEnv_UEnv _ _ _ _ HE m x' H) _ (eq_sym Hc0)) _ _).
      + intros r Hr'. left. exact (conj eq_refl (proj1 Hr')).
      + apply cfgpc0; [lia | exact Hc0].
    - exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa)).
    - destruct Ht as (m & mc & H1 & H2 & H3 & _). exists m, mc. exact (conj H1 (conj H2 (proj2 H3))).
  Qed.

  Lemma conc_Y regs n mem xa lg h x pe xx :
    pe = 0x2094 -> xx = x ->
    UTs (USt (pcZ n) regs mem xa lg h) (TrapAt 0x2094 (Ry x) (EqEnv mem xa) lg h) ->
    UEnv cfgP0 mem xa h -> h_pmpcfg0 h = cfgP0 ->
    UTs (USt (pcZ n) regs mem xa lg h) (fun t => TrapAny lg h t /\ TrapRam h mem xa t /\ TrapSx h pe xx t).
  Proof.
    intros -> -> HU HE Hc0. eapply UTs_weak; [exact HU|]. intros t Ht.
    refine (conj _ (conj _ _)).
    - refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x' H => eq_rect _ (fun c => UEnv c m x' h) (EqEnv_UEnv _ _ _ _ HE m x' H) _ (eq_sym Hc0)) _ _).
      + intros r Hr'. right; left. exact (conj eq_refl (proj1 Hr')).
      + apply cfgpc0; [lia | exact Hc0].
    - exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa)).
    - destruct Ht as (m & mc & H1 & H2 & H3 & _). exists m, mc. exact (conj H1 (conj H2 (proj2 H3))).
  Qed.

  Ltac cS x := eapply (conc_S _ _ _ _ _ _ x); [vm_compute; reflexivity | vm_compute; reflexivity | | assumption | assumption].
  Ltac cY x := eapply (conc_Y _ _ _ _ _ _ x); [vm_compute; reflexivity | vm_compute; reflexivity | | assumption | assumption].

  (** Énoncé fort : site et s0 à la trap. *)
  Theorem user_ut_cpp_x regs n i mem xa lg h :
    UEnv (h_pmpcfg0 h) mem xa h -> h_pmpcfg0 h = cfgP0 -> ProdPcSt n regs i ->
    UTs (USt (pcZ n) regs mem xa lg h)
        (fun t => TrapAny (flogPcP n regs lg) h t /\ TrapRam h mem xa t /\ TrapSx h (psite n) (px8 n i) t).
  Proof.
    intros HE0 Hc0 (Hok & HR). unfold flogPcP.
    assert (HE : UEnv cfgP0 mem xa h) by (rewrite <- Hc0; exact HE0).
    destruct HR as (R38 & R3c & R40 & R4c & R50 & R54 & R58 & R70 & R74 & R78 & R90 & R94 & R98).
    destruct Hok as (Hi & [ (Hn & H8) | [ (-> & H8 & Hne) | [ (Hn & H8) | (-> & Hi19) ] ] ]).
    - destruct Hn as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ] ] ] ] ] ] ] ] ].
      + cS i. exact (S30 _ _ _ _ _ _ HE H8 Hi).
      + cS i. exact (S34 _ _ _ _ _ _ HE H8 Hi).
      + cS i. exact (S38 _ _ _ _ _ _ HE H8 Hi (R38 eq_refl)).
      + cS i. exact (S3c _ _ _ _ _ _ HE H8 Hi (R3c eq_refl)).
      + cS i. exact (S40 _ _ _ _ _ _ HE H8 Hi (R40 eq_refl)).
      + cS i. exact (S44 _ _ _ _ _ _ HE H8 Hi).
      + cY (nextz i). exact (Y48 _ _ _ _ _ _ HE H8 Hi).
      + cY (nextz i). exact (Y4c _ _ _ _ _ _ HE H8 Hi (R4c eq_refl)).
      + cY (nextz i). exact (Y50 _ _ _ _ _ _ HE H8 Hi (R50 eq_refl)).
      + cY (nextz i). exact (Y54 _ _ _ _ _ _ HE H8 Hi (R54 eq_refl)).
      + cY (nextz i). exact (Y58 _ _ _ _ _ _ HE H8 Hi (R58 eq_refl)).
      + cS i. exact (S70 _ _ _ _ _ _ HE (R70 eq_refl) H8 Hi).
      + cS i. exact (S74 _ _ _ _ _ _ HE (proj1 (R74 eq_refl)) (proj2 (R74 eq_refl)) H8 Hi).
      + cY (nextz i). exact (Y78 _ _ _ _ _ _ HE (R78 eq_refl) H8 Hi).
    - assert (E : nextz i = i + 1) by (unfold nextz; rewrite (proj2 (Z.eqb_neq i 19) Hne); reflexivity).
      cY (nextz i). rewrite E.
      exact (Y5c _ _ _ _ _ _ HE H8 ltac:(lia)).
    - pose proof (nextz_rng i Hi) as Hr.
      destruct Hn as [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ].
      + cY (nextz i). exact (Y60 _ _ _ _ _ _ HE H8 Hr).
      + cY (nextz i). exact (Y68 _ _ _ _ _ _ HE H8 Hr).
      + cS (nextz i). exact (S6c _ _ _ _ _ _ HE H8 Hr).
      + cY (nextz i). exact (Y90 _ _ _ _ _ _ HE (R90 eq_refl) H8 Hr).
      + cY (nextz i). exact (Y94 _ _ _ _ _ _ HE (proj1 (R94 eq_refl)) (proj2 (R94 eq_refl)) H8 Hr).
      + cS (nextz i). exact (S98 _ _ _ _ _ _ HE (R98 eq_refl) H8 Hr).
    - subst i. cY 0. exact (Y64 _ _ _ _ _ HE).
  Qed.

  (** Énoncé demandé : journal [flogPcP = lg], [TrapAny] et [TrapRam]. *)
  Theorem user_ut_cpp regs n i mem xa lg h :
    UEnv (h_pmpcfg0 h) mem xa h -> h_pmpcfg0 h = cfgP0 -> ProdPcSt n regs i ->
    UTs (USt (pcZ n) regs mem xa lg h) (fun t => TrapAny (flogPcP n regs lg) h t /\ TrapRam h mem xa t).
  Proof.
    intros HE Hc Hs. eapply UTs_weak; [exact (user_ut_cpp_x regs n i mem xa lg h HE Hc Hs)|].
    intros t (H1 & H2 & _). exact (conj H1 H2).
  Qed.
End UConPcP.

Print Assumptions user_ut_cpp.
Print Assumptions user_ut_cpp_x.
