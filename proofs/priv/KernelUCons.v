(** * J7 : phases du consommateur (code machine de [KernelProgs.cons_prog], à partir de 0x3000).

    Le consommateur appelle [sys_recv] (a7 = 2, endpoint 0), écrit le caractère reçu sur le port de sortie
    (registre LED, [0x1001200c], rangement d'un mot dans un périphérique) quand il n'est pas −1, puis cède la main
    ([sys_yield]) et recommence.  Chaque phase est une suite droite entre deux [ecall] ; l'état utilisateur
    entre deux phases est porté par les registres (sauvés dans le contexte par le noyau) et la mémoire. *)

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
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.KernelModel.
Require Import processor.KernelConf2.
Require Import processor.KernelPhase.
Require Import processor.KernelUT.
Require Import processor.KernelUProd.
Import ListNotations.

Local Open Scope Z_scope.

Section Cons.
  Context {BW: Bitwidth 32}.
  Local Notation word := (bits 32).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Local Notation UTaddi := (UT_addi (width := 32)).
  Local Notation UTadd := (UT_add (width := 32)).
  Local Notation UTlui := (UT_lui (width := 32)).
  Local Notation UTauipc := (UT_auipc (width := 32)).
  Local Notation UTslli := (UT_slli (width := 32)).
  Local Notation UTjal := (UT_jal (width := 32)).
  Local Notation UTjalr := (UT_jalr (width := 32)).
  Local Notation UTbeqt := (UT_beq_taken (width := 32)).
  Local Notation UTbeqn := (UT_beq_not (width := 32)).
  Local Notation UTsw := (UT_sw (width := 32)).
  Local Notation UTswm := (UT_sw_mmio (width := 32)).
  Local Notation UTecall := (UT_ecall (Hw := eq_refl)).

  (** Le port de sortie est un périphérique de la plateforme (hypothèse sur le système, voir [docs/tcb.md]). *)
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** L'environnement du consommateur : le code est en mémoire et exécutable, la PMP est celle de [boot.s], la RAM
      utilisateur est présente, le port de sortie n'est pas dans la mémoire. *)
  Definition CEnv (mem: Mem) (xa: XAddrs) (h: HW) : Prop :=
    CodeAt mem (pcZ 0x3000) cons_prog /\ XAt xa (pcZ 0x3000) 31 /\ PmpBoot h /\ RamMapped mem /\
    map.get mem (pcZ 0x1001200c) = None.

  Ltac cfetch HC HX k :=
    eapply (fetchable_nth _ _ cons_prog (pcZ 0x3000) k _ _ HC HX); [reflexivity | vm_compute; reflexivity].

  Lemma get_store_above (m: Mem) (a b: word) bs :
    length bs = 4%nat -> Zmod.unsigned a + 4 <= Zmod.unsigned b ->
    map.get (Map.Memory.unchecked_store_bytes m a bs) b = map.get m b.
  Proof.
    intros Hl Hle. rewrite get_unchecked_store.
    destruct (nth_error bs _) as [x|] eqn:E; [exfalso|reflexivity].
    apply nth_error_Some_bound_index in E. rewrite Hl in E.
    rewrite Zmod.unsigned_sub in E.
    assert (Ra: 0 <= Zmod.unsigned a < 2 ^ 32) by (apply bits.unsigned_range; lia).
    assert (Rb: 0 <= Zmod.unsigned b < 2 ^ 32) by (apply bits.unsigned_range; lia).
    change (2 ^ 32) with 4294967296 in *.
    rewrite Z.mod_small in E by lia. lia.
  Qed.

  (** Un rangement dans la RAM utilisateur conserve l'environnement du consommateur. *)
  Lemma CEnv_store (mem: Mem) (xa: XAddrs) h (a: word) bs :
    CEnv mem xa h -> length bs = 4%nat -> Zmod.unsigned a mod 4 = 0 ->
    0x4000 <= Zmod.unsigned a -> Zmod.unsigned a + 4 <= 0x8000 ->
    CEnv (Map.Memory.unchecked_store_bytes mem a bs) (invalidateWrittenXAddrs 4 a xa) h.
  Proof.
    intros (HC & HX & Hpmp & Hram & Hled0) Hl Ha Hlo Hhi.
    assert (Hf: FarCode a (pcZ 0x3000) 31).
    { refine (FarCode_of_Z (Hw := eq_refl) a Ha 31 (pcZ 0x3000) _ _ _).
      - unfold pcZ. rewrite unsigned_ZToReg32 by lia. reflexivity.
      - unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia.
      - unfold pcZ. rewrite unsigned_ZToReg32 by lia. right. lia. }
    refine (conj _ (conj _ (conj Hpmp (conj _ _)))).
    - exact (CodeAt_store_far (Hw := eq_refl) mem a bs cons_prog Hl _ Hf HC).
    - exact (XAt_invalidate_far (Hw := eq_refl) a xa 31 _ Hf HX).
    - exact (ram_store_mapped _ _ _ Hram).
    - rewrite (get_store_above mem a _ bs Hl); [exact Hled0|].
      unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia.
  Qed.

  (** Un [sw sp, rs2, off] vers la pile (sp = 0x7ff0). *)
  Lemma sw_stack_c regs mem xa h pc idx rs2 off P :
    CEnv mem xa h -> nth_error cons_prog idx = Some (IInstruction (Sw 2 rs2 off)) -> pc = adv (pcZ 0x3000) idx ->
    getReg regs 2 = ZToReg 32752 -> 0 <= off -> off + 4 <= 16 -> off mod 4 = 0 ->
    (forall mem' xa', CEnv mem' xa' h -> UTs (USt (Zmod.add pc 4) regs mem' xa' h) P) ->
    UTs (USt pc regs mem xa h) P.
  Proof.
    intros HE Hn Hpc Hsp Ho0 Ho1 Ho2 Hk. pose proof HE as (HC & HX & Hpmp & Hram & Hl0).
    destruct (ram_load4_Z mem (32752 + off)) as (z & Hz4); [exact Hram|lia|lia|].
    eapply UTsw;
      [ exact (fetchable_nth _ _ cons_prog (pcZ 0x3000) idx _ _ HC HX Hn Hpc)
      | rewrite Hsp, add_ZToReg32; apply gate_data; [exact Hpmp | right; reflexivity | lia | lia | lia]
      | rewrite Hsp, add_ZToReg32; exact (store4_ok _ _ _ _ Hz4)
      | ].
    rewrite Hsp, add_ZToReg32. apply Hk.
    assert (Hu: Zmod.unsigned (ZToReg (32752 + off) : word) = 32752 + off)
      by (apply unsigned_ZToReg32; change (2 ^ 32) with 4294967296; lia).
    apply CEnv_store; [exact HE | apply length_le_split | rewrite Hu; (Z.div_mod_to_equations; lia) | rewrite Hu; lia | rewrite Hu; lia].
  Qed.

  (** La PMP de [boot.s] permet d'écrire un mot sur le port de sortie. *)
  Lemma gate_mmio h :
    PmpBoot h -> pmp_gate Execute (of_hw h) User Store (regToZ_unsigned (ZToReg 0x1001200c : word)) 4 = true.
  Proof.
    intros (E0 & E1 & E2 & E3 & E4).
    cbv [pmp_gate pmp_okR of_hw]. cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3].
    rewrite E0, E1, E2, E3, E4. vm_compute. reflexivity.
  Qed.

  Lemma add_of_Z0 (b: word) : Zmod.add b (bits.of_Z 32 0) = b.
  Proof.
    apply Zmod.unsigned_inj. rewrite Zmod.unsigned_add, bits.unsigned_of_Z_small by lia.
    rewrite Z.add_0_r. apply Z.mod_small.
    assert (Rb: 0 <= Zmod.unsigned b < 2 ^ 32) by (apply bits.unsigned_range; lia).
    change (2 ^ 32) with 4294967296 in *. lia.
  Qed.

  (** Un mot écrit à une adresse absente de la mémoire : [store_bytes] échoue. *)
  Lemma store_none_led (mem: Mem) v :
    map.get mem (pcZ 0x1001200c) = None -> Memory.store_bytes 4 mem (pcZ 0x1001200c) v = None.
  Proof.
    intros H. cbv [Memory.store_bytes Map.Memory.store_Z Map.Memory.store_bytes].
    rewrite length_le_split.
    cbv [Map.Memory.load_bytes Map.Memory.footprint]. cbn [seq List.map Z.of_nat Pos.of_succ_nat].
    rewrite add_of_Z0, H. reflexivity.
  Qed.

  (** Le rangement sur le port de sortie conserve l'environnement (la mémoire ne change pas ; seuls les
      [xaddrs] du port, absents du code, sont retirés). *)
  Lemma CEnv_mmio (mem: Mem) (xa: XAddrs) h :
    CEnv mem xa h -> CEnv mem (invalidateWrittenXAddrs 4 (pcZ 0x1001200c) xa) h.
  Proof.
    intros (HC & HX & Hpmp & Hram & Hl0).
    assert (Hf: FarCode (pcZ 0x1001200c) (pcZ 0x3000) 31).
    { refine (FarCode_of_Z (Hw := eq_refl) (pcZ 0x1001200c) _ 31 (pcZ 0x3000) _ _ _).
      - unfold pcZ. rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia). reflexivity.
      - unfold pcZ. rewrite unsigned_ZToReg32 by lia. reflexivity.
      - unfold pcZ. rewrite unsigned_ZToReg32 by lia. change (2 ^ 32) with 4294967296. lia.
      - unfold pcZ. rewrite !unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia). right. lia. }
    refine (conj HC (conj _ (conj Hpmp (conj Hram Hl0)))).
    exact (XAt_invalidate_far (Hw := eq_refl) _ xa 31 _ Hf HX).
  Qed.

  (** Registres aux points d'arrêt : [sys_recv] (a7 = 2, ra vers la suite de l'appel) et [sys_yield]. *)
  Definition RecvRp (r: Registers) : Prop := getReg r 17 = ZToReg 2 /\ getReg r 1 = pcZ 0x3030.
  Definition CYieldRp (r: Registers) : Prop := getReg r 17 = ZToReg 0 /\ getReg r 1 = pcZ 0x304c.

  (** De [0x3048] (appel de [sys_yield]) jusqu'à l'[ecall] de [0x3074]. *)
  Lemma cphase_tail regs mem xa h :
    CEnv mem xa h ->
    UTs (USt (pcZ 0x3048) regs mem xa h) (TrapAt 0x3074 CYieldRp (fun m x => CEnv m x h) h).
  Proof.
    intros HE. pose proof HE as (HC & HX & Hpmp & Hram & Hl0).
    eapply UTjal; [cfetch HC HX 18%nat | vm_compute; reflexivity | ]. pcn 0x3070.
    eapply UTaddi; [cfetch HC HX 28%nat | ]. pcn 0x3074.
    eapply UTecall; [cfetch HC HX 29%nat | ].
    ftrap.
    - unfold CYieldRp. rsimp. repeat rewrite add_ZToReg32. refine (conj eq_refl eq_refl).
    - rewrite Hm, Hx. exact HE.
  Qed.

  (** Reprise après [sys_recv] à [0x3068] : le caractère reçu est dans a1, il est écrit sur le port s'il n'est pas −1. *)
  Lemma cphase_after_recv regs mem xa h :
    CEnv mem xa h -> getReg regs 1 = pcZ 0x3030 ->
    UTs (USt (pcZ 0x3068) regs mem xa h) (TrapAt 0x3074 CYieldRp (fun m x => CEnv m x h) h).
  Proof.
    intros HE Hra. pose proof HE as (HC & HX & Hpmp & Hram & Hl0).
    eapply UTaddi; [cfetch HC HX 26%nat | ]. pcn 0x306c.
    eapply UTjalr; [cfetch HC HX 27%nat | rsimp; rewrite Hra; vm_compute; reflexivity | ].
    rewrite setReg_0. rsimp. rewrite Hra. pcn 0x3030.
    eapply UTaddi; [cfetch HC HX 12%nat | ]. pcn 0x3034.
    lazymatch goal with |- UTs (USt ?p ?r ?m ?x ?hh) ?P =>
      destruct (Utility.reg_eqb (getReg r 10) (getReg r 31)) eqn:Hb;
      [ eapply UTbeqt; [cfetch HC HX 13%nat | exact Hb | vm_compute; reflexivity | ]
      | eapply UTbeqn; [cfetch HC HX 13%nat | exact Hb | ] ]
    end.
    - pcn 0x3048. apply cphase_tail. exact HE.
    - pcn 0x3038.
      eapply UTlui; [cfetch HC HX 14%nat | ]. pcn 0x303c.
      eapply UTaddi; [cfetch HC HX 15%nat | ]. pcn 0x3040.
      eapply UTslli; [cfetch HC HX 16%nat | ]. pcn 0x3044.
      lazymatch goal with |- UTs (USt ?p ?r ?m ?x ?hh) ?P =>
        assert (Hr11: getReg r 11 = ZToReg 268509196) by (rsimp; repeat rewrite add_ZToReg32; reflexivity);
        revert Hr11; generalize r; intros R Hr11 end.
      eapply UTswm;
        [ cfetch HC HX 17%nat
        | rewrite Hr11, add_ZToReg32; exact (gate_mmio h Hpmp)
        | rewrite Hr11, add_ZToReg32; exact (store_none_led _ _ Hl0)
        | rewrite Hr11, add_ZToReg32; exact (proj1 Hled)
        | rewrite Hr11, add_ZToReg32; exact (proj2 Hled)
        | ].
      rewrite Hr11, add_ZToReg32. pcn 0x3048.
      apply cphase_tail. exact (CEnv_mmio _ _ _ HE).
  Qed.

  (** Du haut de la boucle [0x3028] jusqu'à l'[ecall] de [sys_recv] à [0x3064]. *)
  Lemma cphase_loop_top regs mem xa h :
    CEnv mem xa h ->
    UTs (USt (pcZ 0x3028) regs mem xa h) (TrapAt 0x3064 RecvRp (EqEnv mem xa) h).
  Proof.
    intros HE. pose proof HE as (HC & HX & Hpmp & Hram & Hl0).
    eapply UTaddi; [cfetch HC HX 10%nat | ]. pcn 0x302c.
    eapply UTjal; [cfetch HC HX 11%nat | vm_compute; reflexivity | ]. pcn 0x305c.
    eapply UTaddi; [cfetch HC HX 23%nat | ]. pcn 0x3060.
    eapply UTaddi; [cfetch HC HX 24%nat | ]. pcn 0x3064.
    eapply UTecall; [cfetch HC HX 25%nat | ].
    ftrap. unfold RecvRp. rsimp. repeat rewrite add_ZToReg32.
    refine (conj eq_refl eq_refl).
  Qed.

  (** Reprise après [sys_yield] à [0x3078]. *)
  Lemma cphase_yield_resume regs mem xa h :
    CEnv mem xa h -> getReg regs 1 = pcZ 0x304c ->
    UTs (USt (pcZ 0x3078) regs mem xa h) (TrapAt 0x3064 RecvRp (EqEnv mem xa) h).
  Proof.
    intros HE Hra. pose proof HE as (HC & HX & Hpmp & Hram & Hl0).
    eapply UTjalr; [cfetch HC HX 30%nat | rewrite Hra; vm_compute; reflexivity | ].
    rewrite setReg_0, Hra. pcn 0x304c.
    eapply UTjal; [cfetch HC HX 19%nat | vm_compute; reflexivity | ]. pcn 0x3028.
    apply cphase_loop_top. exact HE.
  Qed.

  (** Départ du consommateur à [0x3000] : prologue (sp = 0x7ff0, deux rangements), puis jusqu'au premier [ecall]. *)
  Lemma cphase_start regs mem xa h :
    CEnv mem xa h ->
    UTs (USt (pcZ 0x3000) regs mem xa h) (TrapAt 0x3064 RecvRp (fun m x => CEnv m x h) h).
  Proof.
    intros HE. pose proof HE as (HC & HX & Hpmp & Hram & Hl0).
    eapply UTauipc; [cfetch HC HX 0%nat | ]. pcn 0x3004.
    eapply UTaddi; [cfetch HC HX 1%nat | ]. pcn 0x3008.
    eapply UTjal; [cfetch HC HX 2%nat | vm_compute; reflexivity | ]. pcn 0x3018.
    eapply UTaddi; [cfetch HC HX 6%nat | ]. pcn 0x301c.
    eapply UTaddi; [cfetch HC HX 7%nat | ]. pcn 0x3020.
    lazymatch goal with |- UTs (USt ?p ?r ?m ?x ?hh) ?P =>
      assert (Hsp: getReg r 2 = ZToReg 32752) by (rsimp; repeat rewrite add_ZToReg32; reflexivity);
      revert Hsp; generalize r; intros R Hsp end.
    eapply (sw_stack_c _ _ _ _ _ 8%nat 30 0); [exact HE | reflexivity | reflexivity | exact Hsp | lia | lia | reflexivity | ].
    intros mem1 xa1 HE1. pcn 0x3024.
    eapply (sw_stack_c _ _ _ _ _ 9%nat 1 4); [exact HE1 | reflexivity | reflexivity | exact Hsp | lia | lia | reflexivity | ].
    intros mem2 xa2 HE2. pcn 0x3028.
    refine (UTs_weak _ _ _ (cphase_loop_top _ _ _ _ HE2) _).
    intros t (m & mc & Ht & Hpc & Hr & Em & Ex). exists m, mc.
    refine (conj Ht (conj Hpc (conj Hr _))). rewrite Em, Ex. exact HE2.
  Qed.
End Cons.
