(** * T14 lot 2 : phases du producteur avec compte (engendré par scripts/mk-utn.py à partir de KernelUProd.v). *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PmpSpec.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelTrip.
Require Import processor.KernelMem.
Require Import coqutil.Datatypes.List.
Require Import coqutil.Word.LittleEndianList.
Require Import processor.KernelSaves.
Require Import processor.KernelEntry.
Require Import processor.KernelProgs.
Require Import processor.KernelPmpProc.
Import ListNotations.

Require Import processor.KernelUT processor.KernelUProd processor.KernelUTN processor.KernelCount.
Import ListNotations.

Local Open Scope Z_scope.

Ltac pcnN_dummy := idtac.
Ltac pcnN N :=
  lazymatch goal with
  | |- UTsN _ (USt ?p ?r ?m ?x ?lg ?h) ?P =>
      let E := fresh "E" in
      assert (E : p = pcZ N) by (vm_compute; reflexivity);
      rewrite E; clear E
  end.


Section ProdN.
  Context {BW: Bitwidth 32}.
  Local Notation word := (bits 32).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  (** Un [sw sp, rs2, off] vers la pile : la suite reçoit n'importe quel nouvel état de mémoire qui conserve l'environnement. *)
  Lemma sw_stack_uN {n: nat} c regs mem xa lg h pc rs2 off sp0 P :
    UEnv c mem xa h -> ufetchable h pc mem xa (IInstruction (Sw 2 rs2 off)) ->
    getReg regs 2 = ZToReg sp0 ->
    ((c = cfgP0 /\ 0x4000 <= sp0 + off /\ sp0 + off + 4 <= 0x6000) \/ (c = cfgP1 /\ 0x6000 <= sp0 + off /\ sp0 + off + 4 <= 0x8000)) ->
    (sp0 + off) mod 4 = 0 ->
    (forall mem' xa', UEnv c mem' xa' h -> UTsN n (USt (Zmod.add pc 4) regs mem' xa' lg h) P) ->
    UTsN (S n) (USt pc regs mem xa lg h) P.
  Proof.
    intros HE Hf Hsp Hrg Ho2 Hk. pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    assert (Ho0: 0x4000 <= sp0 + off) by (destruct Hrg as [(_ & A & _) | (_ & A & _)]; lia).
    assert (Ho1: sp0 + off + 4 <= 0x8000) by (destruct Hrg as [(_ & _ & A) | (_ & _ & A)]; lia).
    destruct (ram_load4_Z mem (sp0 + off)) as (z & Hz4); [exact Hram|lia|lia|].
    eapply (UTN_sw (width := 32));
      [ exact Hf
      | rewrite Hsp, add_ZToReg32; apply (gate_data c); [exact Hpmp | right; reflexivity | destruct Hrg as [(Hc & A & B) | (Hc & A & B)]; [left | right]; (split; [exact Hc | split; lia]) | lia]
      | rewrite Hsp, add_ZToReg32; exact (store4_ok _ _ _ _ Hz4)
      | ].
    rewrite Hsp, add_ZToReg32. apply Hk.
    assert (Hu: Zmod.unsigned (ZToReg (sp0 + off) : word) = sp0 + off)
      by (apply unsigned_ZToReg32; change (2 ^ 32) with 4294967296; lia).
    apply (UEnv_store c); [exact HE | apply length_le_split | rewrite Hu; (Z.div_mod_to_equations; lia) | rewrite Hu; lia | rewrite Hu; lia].
  Qed.

  Local Notation UTaddi := (UTN_addi (width := 32)).
  Local Notation UTadd := (UTN_add (width := 32)).
  Local Notation UTlui := (UTN_lui (width := 32)).
  Local Notation UTauipc := (UTN_auipc (width := 32)).
  Local Notation UTslli := (UTN_slli (width := 32)).
  Local Notation UTjal := (UTN_jal (width := 32)).
  Local Notation UTjalr := (UTN_jalr (width := 32)).
  Local Notation UTbeqt := (UTN_beq_taken (width := 32)).
  Local Notation UTbeqn := (UTN_beq_not (width := 32)).
  Local Notation UTlbu := (UTN_lbu (width := 32)).
  Local Notation UTsw := (UTN_sw (width := 32)).
  Local Notation UTecall := (UTN_ecall (Hw := eq_refl)).

  Ltac pfetch HC HX k :=
    split;
    [ eapply (fetchable_nth _ _ prod_prog (pcZ 0x2000) k _ _ HC HX); [reflexivity | vm_compute; reflexivity]
    | match goal with
      | [Hp: PmpC ?c ?h0 |- pmp_fetchR (of_hw ?h0) User (regToZ_unsigned (pcZ ?n)) = true] =>
          apply (gate_code_fetch c h0 n); [first [left; split; [reflexivity | lia] | right; split; [reflexivity | lia]] | exact Hp]
      end ].

  (** Registres au point d'arrêt de l'[ecall] de [sys_yield] : [a7 = 0], [ra] vers la boucle, [s0] dans [0, 19]. *)

  (** De [0x2068] (appel de [sys_yield]) jusqu'à l'[ecall] de [0x2094]. *)
  Lemma phaseN_tail regs mem xa lg h s' a :
    UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s' -> 0 <= s' <= 19 -> getReg regs 11 = a ->
    UTsN 3 (USt (pcZ 0x2068) regs mem xa lg h)
        (TrapAt 0x2094 (fun r => YieldRp r /\ getReg r 8 = ZToReg s' /\ getReg r 11 = a) (EqEnv mem xa) lg h).
  Proof.
    intros (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _) H8 Hs H11.
    eapply UTjal; [pfetch HC HX 26%nat | vm_compute; reflexivity | ]. pcnN 0x2090.
    eapply UTaddi; [pfetch HC HX 36%nat | ]. pcnN 0x2094.
    eapply UTecall; [pfetch HC HX 37%nat | ].
    ftrap. unfold YieldRp. rsimp. repeat rewrite add_ZToReg32.
    refine (conj (conj eq_refl (conj eq_refl (ex_intro _ s' (conj _ Hs)))) (conj _ _));
      rsimp; first [exact H8 | exact H11].
  Qed.

  (** Après le [lbu] de [0x2054] : la branche de [0x2058] ; a4 (l'octet suivant de [msg]) est nul exactement pour
      l'indice 19. *)
  Lemma phaseN_beq regs mem xa lg h s a :
    UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    Utility.reg_eqb (getReg regs 14) (ZToReg 0) = Z.eqb s 19 -> getReg regs 11 = a ->
    UTsN 6 (USt (pcZ 0x2058) regs mem xa lg h) (TrapAt 0x2094 (fun r => YieldRp r /\ YieldV s a r) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs H14 H11. pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    destruct (Utility.reg_eqb (getReg regs 14) (getReg regs 0)) eqn:Hb.
    - assert (E19: s = 19).
      { rewrite getReg_x0' in Hb. rewrite Hb in H14. symmetry in H14. apply Z.eqb_eq in H14. exact H14. }
      subst s.
      eapply UTbeqt; [pfetch HC HX 22%nat | exact Hb | vm_compute; reflexivity | ]. pcnN 0x2064.
      eapply UTaddi; [pfetch HC HX 25%nat | ]. pcnN 0x2068.
      eapply UTsN_monoR; [ eapply (phaseN_tail _ _ _ _ _ 0 a); [exact HE | rsimp; repeat rewrite add_ZToReg32; reflexivity | lia | rsimp; exact H11] | lia ].
    - assert (Hn: s <> 19).
      { intro E. subst s. rewrite getReg_x0' in Hb. rewrite Hb in H14. discriminate H14. }
      eapply UTbeqn; [pfetch HC HX 22%nat | exact Hb | ]. pcnN 0x205c.
      eapply UTaddi; [pfetch HC HX 23%nat | ]. pcnN 0x2060.
      eapply UTjal; [pfetch HC HX 24%nat | vm_compute; reflexivity | ]. pcnN 0x2068.
      assert (En: nextz s = s + 1) by (unfold nextz; rewrite (proj2 (Z.eqb_neq s 19) Hn); reflexivity).
      unfold YieldV. rewrite En.
      eapply (phaseN_tail _ _ _ _ _ (s + 1) a); [exact HE | | lia | rsimp; exact H11].
      rsimp. rewrite H8. repeat rewrite add_ZToReg32. reflexivity.
  Qed.

  (** Reprise du producteur à [0x2078] (retour de [sys_send]) jusqu'à l'[ecall] de [sys_yield]. *)
  Lemma phaseN_send_resume regs mem xa lg h s a :
    UEnv cfgP0 mem xa h ->
    getReg regs 1 = pcZ 0x2048 -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 -> getReg regs 11 = a ->
    UTsN 11 (USt (pcZ 0x2078) regs mem xa lg h) (TrapAt 0x2094 (fun r => YieldRp r /\ YieldV s a r) (EqEnv mem xa) lg h).
  Proof.
    intros HE Hra Hs0 Hs H11. pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    eapply UTjalr; [pfetch HC HX 30%nat | rewrite Hra; vm_compute; reflexivity | ].
    rewrite setReg_0, Hra. pcnN 0x2048.
    eapply UTauipc; [pfetch HC HX 18%nat | ]. pcnN 0x204c.
    eapply UTaddi; [pfetch HC HX 19%nat | ]. pcnN 0x2050.
    eapply UTadd; [pfetch HC HX 20%nat | ]. pcnN 0x2054.
    pose proof (Hmsg (s + 1) ltac:(lia)) as Hz1.
    eapply (UTlbu _ _ _ _ _ _ _ _ _ (msgz (s + 1)));
      [ pfetch HC HX 21%nat
      | rsimp; rewrite Hs0; unfold pcZ; rewrite !add_ZToReg32;
        apply (gate_code_load cfgP0); [left; split; [reflexivity | lia] | exact Hpmp | lia]
      | rsimp; rewrite Hs0; unfold pcZ in *; rewrite !add_ZToReg32;
        replace (0 + 8264 + 88 + s + 1) with (0x20a0 + (s + 1)) by lia; exact Hz1
      | ].
    pcnN 0x2058.
    eapply (phaseN_beq _ _ _ _ _ s a); [exact HE | rsimp; rewrite Hs0; reflexivity | exact Hs | | rsimp; exact H11].
    rsimp. exact (msgw_next_zero s Hs).
  Qed.

  (** Registres au point d'arrêt de l'[ecall] de [sys_send] : [a7 = 1], [ra] vers la suite, [s0] dans [0, 19]. *)

  (** De [0x2030] (haut de boucle) jusqu'à l'[ecall] de [sys_send] à [0x2074]. *)
  Lemma phaseN_loop_top regs mem xa lg h s :
    UEnv cfgP0 mem xa h -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    UTsN 8 (USt (pcZ 0x2030) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV s r) (EqEnv mem xa) lg h).
  Proof.
    intros HE H8 Hs. pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    eapply UTaddi; [pfetch HC HX 12%nat | ]. pcnN 0x2034.
    eapply UTauipc; [pfetch HC HX 13%nat | ]. pcnN 0x2038.
    eapply UTaddi; [pfetch HC HX 14%nat | ]. pcnN 0x203c.
    eapply UTadd; [pfetch HC HX 15%nat | ]. pcnN 0x2040.
    pose proof (Hmsg s ltac:(lia)) as Hz0.
    eapply (UTlbu _ _ _ _ _ _ _ _ _ (msgz s));
      [ pfetch HC HX 16%nat
      | rsimp; rewrite H8; unfold pcZ; rewrite !add_ZToReg32;
        apply (gate_code_load cfgP0); [left; split; [reflexivity | lia] | exact Hpmp | lia]
      | rsimp; rewrite H8; unfold pcZ in *; rewrite !add_ZToReg32;
        replace (0 + 8244 + 108 + s + 0) with (0x20a0 + s) by lia; exact Hz0
      | ].
    pcnN 0x2044.
    eapply UTjal; [pfetch HC HX 17%nat | vm_compute; reflexivity | ]. pcnN 0x2070.
    eapply UTaddi; [pfetch HC HX 28%nat | ]. pcnN 0x2074.
    eapply UTecall; [pfetch HC HX 29%nat | ].
    ftrap. unfold SendRp, SendV. rsimp. repeat rewrite add_ZToReg32.
    refine (conj (conj eq_refl (conj eq_refl (ex_intro _ s (conj _ Hs)))) (conj _ (conj _ _)));
      rsimp; repeat rewrite add_ZToReg32; first [exact H8 | reflexivity].
  Qed.

  (** Reprise du producteur à [0x2098] (retour de [sys_yield]) jusqu'à l'[ecall] de [sys_send]. *)
  Lemma phaseN_yield_resume regs mem xa lg h s :
    UEnv cfgP0 mem xa h -> getReg regs 1 = pcZ 0x206c -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    UTsN 10 (USt (pcZ 0x2098) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV s r) (EqEnv mem xa) lg h).
  Proof.
    intros HE Hra H8 Hs. pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    eapply UTjalr; [pfetch HC HX 38%nat | rewrite Hra; vm_compute; reflexivity | ].
    rewrite setReg_0, Hra. pcnN 0x206c.
    eapply UTjal; [pfetch HC HX 27%nat | vm_compute; reflexivity | ]. pcnN 0x2030.
    eapply (phaseN_loop_top _ _ _ _ _ s); [exact HE | rsimp; exact H8 | exact Hs].
  Qed.

  (** Départ du producteur à [0x2000] : prologue (sp = 0x5ff0, trois rangements), puis la boucle jusqu'au premier
      [ecall] ([sys_send]). *)
  Lemma phaseN_start regs mem xa lg h :
    UEnv cfgP0 mem xa h ->
    UTsN 17 (USt (pcZ 0x2000) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV 0 r) (fun m x => UEnv cfgP0 m x h) lg h).
  Proof.
    intros HE. pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    eapply UTauipc; [pfetch HC HX 0%nat | ]. pcnN 0x2004.
    eapply UTaddi; [pfetch HC HX 1%nat | ]. pcnN 0x2008.
    eapply UTjal; [pfetch HC HX 2%nat | vm_compute; reflexivity | ]. pcnN 0x2018.
    eapply UTaddi; [pfetch HC HX 6%nat | ]. pcnN 0x201c.
    eapply UTaddi; [pfetch HC HX 7%nat | ]. pcnN 0x2020.
    lazymatch goal with |- UTsN _ (USt ?p ?r ?m ?x ?lg ?hh) ?P =>
      assert (Hsp: getReg r 2 = ZToReg 24560) by (rsimp; repeat rewrite add_ZToReg32; reflexivity);
      revert Hsp; generalize r; intros R Hsp end.
    eapply (sw_stack_uN cfgP0 _ _ _ _ _ _ 30 0 24560); [exact HE | pfetch HC HX 8%nat | exact Hsp | (left; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem1 xa1 HE1. pcnN 0x2024. pose proof HE1 as (HC1 & HX1 & _).
    eapply (sw_stack_uN cfgP0 _ _ _ _ _ _ 1 4 24560); [exact HE1 | pfetch HC1 HX1 9%nat | exact Hsp | (left; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem2 xa2 HE2. pcnN 0x2028. pose proof HE2 as (HC2 & HX2 & _).
    eapply (sw_stack_uN cfgP0 _ _ _ _ _ _ 8 8 24560); [exact HE2 | pfetch HC2 HX2 10%nat | exact Hsp | (left; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem3 xa3 HE3. pcnN 0x202c.
    pose proof HE3 as (HC3 & HX3 & _).
    eapply UTaddi; [pfetch HC3 HX3 11%nat | ]. pcnN 0x2030.
    refine (UTsN_weak _ _ _ _ (phaseN_loop_top _ _ _ _ _ 0 HE3 _ _) _).
    - rsimp. repeat rewrite add_ZToReg32. reflexivity.
    - lia.
    - intros t (m & mc & Ht & Hpc & Hr & (Em & Ex) & Hl). exists m, mc.
      refine (conj Ht (conj Hpc (conj Hr (conj _ Hl)))). rewrite Em, Ex. exact HE3.
  Qed.
End ProdN.
