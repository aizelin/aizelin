(** * A5.1 : la phase utilisateur reliée à la trap réelle.

    [KernelUSys.user_UT] dit que toute exécution des deux programmes depuis un point de reprise se termine par une
    trap ([TrapAny]), mais pas que l'état d'avant la trap est relié à l'état de départ de la phase : c'est ce qui
    manquait pour appliquer [KChain9.KSafeG] à la trap réellement atteinte.  Ici :
    - [RamOnly c mem0 xa0 mem xa] : même domaine, rien de changé sous 0x4000 ni hors de la pile du processus de
      configuration PMP [c] ([OwnSt c] : [0x4000, 0x6000) pour [cfgP0], [0x6000, 0x8000) pour [cfgP1]), adresses
      exécutables seulement retirées (et conservées sous 0x4000) ;
    - les versions [*R] des lemmes de phase qui modifient la mémoire ([sw_stack_u], [phase_start], [cphase_tail],
      [cphase_after_recv], [cphase_start]) portent [RamOnly] jusqu'à la trap ; les autres finissent par [EqEnv] ;
    - [user_UTR] : [user_UT] avec, à la trap, l'état d'avant la trap relié par [RamOnly] à l'état de départ ;
    - [UT_regs] : le long de toute exécution, les registres définis au départ restent définis (aucune action ne
      retire un registre). *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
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
Require Import processor.KernelConf processor.KernelConf2.
Require Import processor.KernelPhase.
Require Import processor.KernelUT.
Require Import processor.KernelUProd processor.KernelUCons processor.KernelPmpProc processor.KernelUSys processor.KernelUIdle.
Import ListNotations.

Local Open Scope Z_scope.

Section SysR.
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
  Local Notation UTlbu := (UT_lbu (width := 32)).
  Local Notation UTsw := (UT_sw (width := 32)).
  Local Notation UTswm := (UT_sw_mmio (width := 32)).
  Local Notation UTecall := (UT_ecall (Hw := eq_refl)).

  (** ** La mémoire n'a changé qu'au-dessus de 0x4000 *)
  Definition Low (x: word) : Prop := Zmod.unsigned x < 0x4000.

  (** C4 : la pile du processus dont [c] est la configuration PMP : seuls ces octets de RAM peuvent changer. *)
  Definition OwnSt (c: Z) (x: word) : Prop :=
    (c = cfgP0 /\ 0x4000 <= Zmod.unsigned x < 0x6000) \/ (c = cfgP1 /\ 0x6000 <= Zmod.unsigned x < 0x8000).

  Definition RamOnly (c: Z) (mem0: Mem) (xa0: XAddrs) (mem: Mem) (xa: XAddrs) : Prop :=
    map.same_domain mem0 mem /\ (forall x, Low x -> map.get mem x = map.get mem0 x) /\
    (forall x, In x xa -> In x xa0) /\ (forall x, Low x -> In x xa0 -> In x xa) /\
    (forall x, ~ OwnSt c x -> map.get mem x = map.get mem0 x).

  Lemma RamOnly_refl c mem xa : RamOnly c mem xa mem xa.
  Proof.
    exact (conj (map.same_domain_refl _) (conj (fun _ _ => eq_refl) (conj (fun _ H => H) (conj (fun _ _ H => H)
             (fun _ _ => eq_refl))))).
  Qed.

  Lemma RamOnly_trans c m1 x1 m2 x2 m3 x3 : RamOnly c m1 x1 m2 x2 -> RamOnly c m2 x2 m3 x3 -> RamOnly c m1 x1 m3 x3.
  Proof.
    intros (A1 & A2 & A3 & A4 & A5) (B1 & B2 & B3 & B4 & B5).
    refine (conj (map.same_domain_trans _ _ _ A1 B1) (conj _ (conj _ (conj _ _)))).
    - intros x Hx. rewrite (B2 x Hx). exact (A2 x Hx).
    - intros x Hx. exact (A3 x (B3 x Hx)).
    - intros x Hl Hx. exact (B4 x Hl (A4 x Hl Hx)).
    - intros x Hx. rewrite (B5 x Hx). exact (A5 x Hx).
  Qed.

  Lemma not_inwin_own c (a x: word) :
    ~ OwnSt c x ->
    (c = cfgP0 /\ 0x4000 <= Zmod.unsigned a /\ Zmod.unsigned a + 4 <= 0x6000) \/
    (c = cfgP1 /\ 0x6000 <= Zmod.unsigned a /\ Zmod.unsigned a + 4 <= 0x8000) ->
    ~ inwin (width := 32) a x 4.
  Proof.
    intros Hx Ha Hw. apply Hx. unfold OwnSt. unfold inwin in Hw. rewrite Zmod.unsigned_sub in Hw.
    pose proof (Zmod.unsigned_range x) as Rx. pose proof (Zmod.unsigned_range a) as Ra.
    change (Z.pow 2 32) with 4294967296 in *. change (Z.of_nat 4) with 4 in Hw.
    destruct Ha as [(Hc & A1 & A2) | (Hc & A1 & A2)]; [left | right]; (split; [exact Hc|]);
      Z.div_mod_to_equations; lia.
  Qed.

  Lemma not_inwin_low (a x: word) n :
    Low x -> 0x4000 <= Zmod.unsigned a -> Zmod.unsigned a + Z.of_nat n <= 2 ^ 32 -> ~ inwin (width := 32) a x n.
  Proof.
    intros Hx Ha Hb. unfold inwin, Low in *. rewrite Zmod.unsigned_sub.
    pose proof (Zmod.unsigned_range x) as Rx. pose proof (Zmod.unsigned_range a) as Ra.
    change (Z.pow 2 32) with 4294967296 in *. Z.div_mod_to_equations. lia.
  Qed.

  Lemma inv_keep_low n (a: word) xa x :
    Low x -> 0x4000 <= Zmod.unsigned a -> Zmod.unsigned a + Z.of_nat n <= 2 ^ 32 -> In x xa ->
    In x (invalidateWrittenXAddrs n a xa).
  Proof.
    intros Hx Ha Hb Hin. apply (inv_keep (Hw := eq_refl)); [exact Hin|].
    refine (not_inwin_footprint (Hw := eq_refl) a x n _ (not_inwin_low a x n Hx Ha Hb)).
    change (2 ^ 32) with 4294967296 in *. lia.
  Qed.

  (** Un rangement de 4 octets au-dessus de 0x4000. *)
  Lemma RamOnly_store c (mem: Mem) (xa: XAddrs) (a: word) v mem' :
    Memory.store_bytes 4 mem a v = Some mem' ->
    (c = cfgP0 /\ 0x4000 <= Zmod.unsigned a /\ Zmod.unsigned a + 4 <= 0x6000) \/
    (c = cfgP1 /\ 0x6000 <= Zmod.unsigned a /\ Zmod.unsigned a + 4 <= 0x8000) ->
    RamOnly c mem xa mem' (invalidateWrittenXAddrs 4 a xa).
  Proof.
    intros Hs Hrg.
    assert (Ha : 0x4000 <= Zmod.unsigned a) by (destruct Hrg as [(_ & A & _) | (_ & A & _)]; lia).
    assert (Hb : Zmod.unsigned a + Z.of_nat 4 <= 2 ^ 32)
      by (apply (Z.le_trans _ 0x8000);
          [ change (Z.of_nat 4) with 4; destruct Hrg as [(_ & _ & A) | (_ & _ & A)]; lia | vm_compute; intro E; discriminate E ]).
    refine (conj (Memory.store_bytes_preserves_domain _ _ _ _ _ Hs) (conj _ (conj _ (conj _ _)))).
    - intros x Hx. exact (store_bytes_other (Hw := eq_refl) 4 _ _ a v x Hs (not_inwin_low a x 4 Hx Ha Hb)).
    - intros x Hx. exact (inv_sub (width := 32) _ _ _ _ Hx).
    - intros x Hx Hin. exact (inv_keep_low 4 a xa x Hx Ha Hb Hin).
    - intros x Hx. exact (store_bytes_other (Hw := eq_refl) 4 _ _ a v x Hs (not_inwin_own c a x Hx Hrg)).
  Qed.

  (** Les adresses exécutables du port de sortie sont retirées ; la mémoire ne change pas. *)
  Lemma RamOnly_led c (mem: Mem) (xa: XAddrs) :
    RamOnly c mem xa mem (invalidateWrittenXAddrs 4 (pcZ 0x1001200c) xa).
  Proof.
    assert (Hu : Zmod.unsigned (pcZ 0x1001200c : word) = 0x1001200c)
      by (unfold pcZ; apply unsigned_ZToReg32; change (2 ^ 32) with 4294967296; lia).
    refine (conj (map.same_domain_refl _) (conj (fun _ _ => eq_refl) (conj _ (conj _ (fun _ _ => eq_refl))))).
    - intros x Hx. exact (inv_sub (width := 32) _ _ _ _ Hx).
    - intros x Hx Hin. apply inv_keep_low; [exact Hx | rewrite Hu; lia | rewrite Hu; change (2 ^ 32) with 4294967296; lia | exact Hin].
  Qed.

  Lemma EqEnv_RamOnly c mem xa m x : EqEnv mem xa m x -> RamOnly c mem xa m x.
  Proof. intros (-> & ->). exact (RamOnly_refl _ _ _). Qed.

  (** L'état d'avant la trap, relié à l'état de départ. *)
  Definition TrapRam (h: HW) (mem0: Mem) (xa0: XAddrs) (t: MPrivMachine) : Prop :=
    exists m mc, TrapState h (sP m mc (of_hw h) User) t /\
      RamOnly (h_pmpcfg0 h) mem0 xa0 m.(RiscvMachine.getMem) m.(RiscvMachine.getXAddrs).

  Lemma TrapAt_ram pcE Rp (E: Mem -> @XAddrs 32 -> Prop) lg h t mem0 xa0 :
    TrapAt pcE Rp E lg h t -> (forall m x, E m x -> RamOnly (h_pmpcfg0 h) mem0 xa0 m x) -> TrapRam h mem0 xa0 t.
  Proof. intros (m & mc & H1 & _ & _ & H4 & _) HE. exists m, mc. exact (conj H1 (HE _ _ H4)). Qed.

  (** ** Les lemmes de phase qui changent la mémoire, avec [RamOnly] *)
  Lemma sw_stack_uR c regs mem xa lg h pc rs2 off sp0 P :
    UEnv c mem xa h -> ufetchable h pc mem xa (IInstruction (Sw 2 rs2 off)) ->
    getReg regs 2 = ZToReg sp0 ->
    ((c = cfgP0 /\ 0x4000 <= sp0 + off /\ sp0 + off + 4 <= 0x6000) \/ (c = cfgP1 /\ 0x6000 <= sp0 + off /\ sp0 + off + 4 <= 0x8000)) ->
    (sp0 + off) mod 4 = 0 ->
    (forall mem' xa', UEnv c mem' xa' h -> RamOnly c mem xa mem' xa' -> UTs (USt (Zmod.add pc 4) regs mem' xa' lg h) P) ->
    UTs (USt pc regs mem xa lg h) P.
  Proof.
    intros HE Hf Hsp Hrg Ho2 Hk. pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    assert (Ho0: 0x4000 <= sp0 + off) by (destruct Hrg as [(_ & A & _) | (_ & A & _)]; lia).
    assert (Ho1: sp0 + off + 4 <= 0x8000) by (destruct Hrg as [(_ & _ & A) | (_ & _ & A)]; lia).
    destruct (ram_load4_Z mem (sp0 + off)) as (z & Hz4); [exact Hram|lia|lia|].
    eapply UTsw;
      [ exact Hf
      | rewrite Hsp, add_ZToReg32; apply (gate_data c); [exact Hpmp | right; reflexivity | destruct Hrg as [(Hc & A & B) | (Hc & A & B)]; [left | right]; (split; [exact Hc | split; lia]) | lia]
      | rewrite Hsp, add_ZToReg32; exact (store4_ok _ _ _ _ Hz4)
      | ].
    rewrite Hsp, add_ZToReg32.
    assert (Hu: Zmod.unsigned (ZToReg (sp0 + off) : word) = sp0 + off)
      by (apply unsigned_ZToReg32; change (2 ^ 32) with 4294967296; lia).
    refine (Hk _ _ _ _).
    - apply (UEnv_store c); [exact HE | apply length_le_split | rewrite Hu; (Z.div_mod_to_equations; lia) | rewrite Hu; lia | rewrite Hu; lia].
    - refine (RamOnly_store c _ _ _ _ _ (store4_ok _ _ _ _ Hz4) _). rewrite Hu.
      destruct Hrg as [(Hc & A & B) | (Hc & A & B)]; [left | right]; (split; [exact Hc | lia]).
  Qed.

  Ltac pfetch HC HX k :=
    split;
    [ eapply (fetchable_nth _ _ prod_prog (pcZ 0x2000) k _ _ HC HX); [reflexivity | vm_compute; reflexivity]
    | match goal with
      | [Hp: PmpC ?c ?h0 |- pmp_fetchR (of_hw ?h0) User (regToZ_unsigned (pcZ ?n)) = true] =>
          apply (gate_code_fetch c h0 n); [first [left; split; [reflexivity | lia] | right; split; [reflexivity | lia]] | exact Hp]
      end ].

  Ltac cfetch HC HX k :=
    split;
    [ eapply (fetchable_nth _ _ cons_prog (pcZ 0x3000) k _ _ HC HX); [reflexivity | vm_compute; reflexivity]
    | match goal with
      | [Hp: PmpC ?c ?h0 |- pmp_fetchR (of_hw ?h0) User (regToZ_unsigned (pcZ ?n)) = true] =>
          apply (gate_code_fetch c h0 n); [first [left; split; [reflexivity | lia] | right; split; [reflexivity | lia]] | exact Hp]
      end ].

  Lemma phase_startR regs mem xa lg h :
    UEnv cfgP0 mem xa h ->
    UTs (USt (pcZ 0x2000) regs mem xa lg h) (TrapAt 0x2074 (fun r => SendRp r /\ SendV 0 r) (fun m x => UEnv cfgP0 m x h /\ RamOnly cfgP0 mem xa m x) lg h).
  Proof.
    intros HE. pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    eapply UTauipc; [pfetch HC HX 0%nat | ]. pcn 0x2004.
    eapply UTaddi; [pfetch HC HX 1%nat | ]. pcn 0x2008.
    eapply UTjal; [pfetch HC HX 2%nat | vm_compute; reflexivity | ]. pcn 0x2018.
    eapply UTaddi; [pfetch HC HX 6%nat | ]. pcn 0x201c.
    eapply UTaddi; [pfetch HC HX 7%nat | ]. pcn 0x2020.
    lazymatch goal with |- UTs (USt ?p ?r ?m ?x ?lg ?hh) ?P =>
      assert (Hsp: getReg r 2 = ZToReg 24560) by (rsimp; repeat rewrite add_ZToReg32; reflexivity);
      revert Hsp; generalize r; intros R Hsp end.
    eapply (sw_stack_uR cfgP0 _ _ _ _ _ _ 30 0 24560); [exact HE | pfetch HC HX 8%nat | exact Hsp | (left; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem1 xa1 HE1 HR1. pcn 0x2024. pose proof HE1 as (HC1 & HX1 & _).
    eapply (sw_stack_uR cfgP0 _ _ _ _ _ _ 1 4 24560); [exact HE1 | pfetch HC1 HX1 9%nat | exact Hsp | (left; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem2 xa2 HE2 HR2. pcn 0x2028. pose proof HE2 as (HC2 & HX2 & _).
    eapply (sw_stack_uR cfgP0 _ _ _ _ _ _ 8 8 24560); [exact HE2 | pfetch HC2 HX2 10%nat | exact Hsp | (left; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem3 xa3 HE3 HR3. pcn 0x202c.
    pose proof HE3 as (HC3 & HX3 & _).
    eapply UTaddi; [pfetch HC3 HX3 11%nat | ]. pcn 0x2030.
    refine (UTs_weak _ _ _ (phase_loop_top _ _ _ _ _ 0 HE3 _ _) _).
    - rsimp. repeat rewrite add_ZToReg32. reflexivity.
    - lia.
    - intros t (m & mc & Ht & Hpc & Hr & (Em & Ex) & Hl). exists m, mc.
      refine (conj Ht (conj Hpc (conj Hr (conj _ Hl)))). rewrite Em, Ex.
      exact (conj HE3 (RamOnly_trans _ _ _ _ _ _ _ HR1 (RamOnly_trans _ _ _ _ _ _ _ HR2 HR3))).
  Qed.

  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Lemma cphase_tailR regs mem xa lg h a :
    UEnv cfgP1 mem xa h -> getReg regs 11 = a ->
    UTs (USt (pcZ 0x3048) regs mem xa lg h) (TrapAt 0x3074 (fun r => CYieldRp r /\ getReg r 11 = a) (fun m x => UEnv cfgP1 m x h /\ RamOnly cfgP1 mem xa m x) lg h).
  Proof.
    intros HE H11. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HC & HX & Hl0 & _ & _).
    eapply UTjal; [cfetch HC HX 18%nat | vm_compute; reflexivity | ]. pcn 0x3070.
    eapply UTaddi; [cfetch HC HX 28%nat | ]. pcn 0x3074.
    eapply UTecall; [cfetch HC HX 29%nat | ].
    ftrap.
    - unfold CYieldRp. rsimp. repeat rewrite add_ZToReg32. refine (conj (conj eq_refl eq_refl) _); rsimp; exact H11.
    - rewrite Hm, Hx. exact (conj HE (RamOnly_refl _ _ _)).
  Qed.

  Lemma cphase_after_recvR regs mem xa lg h :
    UEnv cfgP1 mem xa h -> getReg regs 1 = pcZ 0x3030 ->
    UTs (USt (pcZ 0x3068) regs mem xa lg h)
        (TrapAt 0x3074 (fun r => CYieldRp r /\ getReg r 11 = cy_a (getReg regs 11)) (fun m x => UEnv cfgP1 m x h /\ RamOnly cfgP1 mem xa m x) (cons_out (getReg regs 11) lg) h).
  Proof.
    intros HE Hra. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HC & HX & Hl0 & _ & _).
    assert (Ha0: Utility.add (getReg regs 11) (ZToReg 0) = getReg regs 11) by exact (add_of_Z0 _).
    unfold cons_out, cy_a. destruct (Utility.reg_eqb (getReg regs 11) (ZToReg (-1))) eqn:Hb.
    all: eapply UTaddi; [cfetch HC HX 26%nat | ]; pcn 0x306c;
      eapply UTjalr; [cfetch HC HX 27%nat | rsimp; rewrite Hra; vm_compute; reflexivity | ];
      rewrite setReg_0; rsimp; rewrite Hra; pcn 0x3030;
      eapply UTaddi; [cfetch HC HX 12%nat | ]; pcn 0x3034.
    - eapply UTbeqt; [cfetch HC HX 13%nat | rsimp; repeat rewrite add_ZToReg32; rewrite Ha0; exact Hb | vm_compute; reflexivity | ].
      pcn 0x3048. eapply cphase_tailR; [exact HE | rsimp; reflexivity].
    - eapply UTbeqn; [cfetch HC HX 13%nat | rsimp; repeat rewrite add_ZToReg32; rewrite Ha0; exact Hb | ].
      pcn 0x3038.
      eapply UTlui; [cfetch HC HX 14%nat | ]. pcn 0x303c.
      eapply UTaddi; [cfetch HC HX 15%nat | ]. pcn 0x3040.
      eapply UTslli; [cfetch HC HX 16%nat | ]. pcn 0x3044.
      lazymatch goal with |- UTs (USt ?p ?r ?m ?x ?lg ?hh) ?P =>
        assert (Hr11: getReg r 11 = ZToReg 268509196) by (rsimp; repeat rewrite add_ZToReg32; reflexivity);
        assert (Hr12: getReg r 12 = Utility.sll (getReg regs 11) 16) by (rsimp; rewrite Ha0; reflexivity);
        revert Hr11 Hr12; generalize r; intros R Hr11 Hr12 end.
      eapply UTswm;
        [ cfetch HC HX 17%nat
        | rewrite Hr11, add_ZToReg32; exact (gate_mmio h Hpmp)
        | rewrite Hr11, add_ZToReg32; exact (store_none_led _ _ Hl0)
        | rewrite Hr11, add_ZToReg32; exact (proj1 Hled)
        | rewrite Hr11, add_ZToReg32; exact (proj2 Hled)
        | ].
      rewrite Hr11, Hr12, add_ZToReg32. pcn 0x3048.
      eapply UTs_weak; [eapply cphase_tailR; [exact (UEnv_mmio cfgP1 _ _ _ HE) | first [exact Hr11 | (rsimp; exact Hr11)]] | ].
      intros t Ht. refine (TrapAt_weak _ _ _ _ _ _ _ Ht _).
      intros m x (HE' & HR'). exact (conj HE' (RamOnly_trans _ _ _ _ _ _ _ (RamOnly_led _ mem xa) HR')).
  Qed.

  Lemma cphase_startR regs mem xa lg h :
    UEnv cfgP1 mem xa h ->
    UTs (USt (pcZ 0x3000) regs mem xa lg h) (TrapAt 0x3064 (fun r => RecvRp r /\ RecvV r) (fun m x => UEnv cfgP1 m x h /\ RamOnly cfgP1 mem xa m x) lg h).
  Proof.
    intros HE. pose proof HE as (HCp & HXp & Hpmp & Hmsg & Hz & Hram & HC & HX & Hl0 & _ & _).
    eapply UTauipc; [cfetch HC HX 0%nat | ]. pcn 0x3004.
    eapply UTaddi; [cfetch HC HX 1%nat | ]. pcn 0x3008.
    eapply UTjal; [cfetch HC HX 2%nat | vm_compute; reflexivity | ]. pcn 0x3018.
    eapply UTaddi; [cfetch HC HX 6%nat | ]. pcn 0x301c.
    eapply UTaddi; [cfetch HC HX 7%nat | ]. pcn 0x3020.
    lazymatch goal with |- UTs (USt ?p ?r ?m ?x ?lg ?hh) ?P =>
      assert (Hsp: getReg r 2 = ZToReg 32752) by (rsimp; repeat rewrite add_ZToReg32; reflexivity);
      revert Hsp; generalize r; intros R Hsp end.
    eapply (sw_stack_uR cfgP1 _ _ _ _ _ _ 30 0 32752); [exact HE | cfetch HC HX 8%nat | exact Hsp | (right; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem1 xa1 HE1 HR1. pcn 0x3024. pose proof HE1 as (HCp1 & HXp1 & Hpmp1 & Hmsg1 & Hz1 & Hram1 & HC1 & HX1 & Hl1 & _ & _).
    eapply (sw_stack_uR cfgP1 _ _ _ _ _ _ 1 4 32752); [exact HE1 | cfetch HC1 HX1 9%nat | exact Hsp | (right; split; [reflexivity | split; lia]) | reflexivity | ].
    intros mem2 xa2 HE2 HR2. pcn 0x3028.
    refine (UTs_weak _ _ _ (cphase_loop_top _ _ _ _ _ HE2) _).
    intros t Ht. refine (TrapAt_weak _ _ _ _ _ _ _ Ht _).
    intros m x Hq. refine (conj (EqEnv_UEnv cfgP1 _ _ _ HE2 m x Hq) _).
    exact (RamOnly_trans _ _ _ _ _ _ _ HR1 (RamOnly_trans _ _ _ _ _ _ _ HR2 (EqEnv_RamOnly _ _ _ _ _ Hq))).
  Qed.

  (** ** [user_UT] avec l'état d'avant la trap relié à l'état de départ *)
  Lemma user_UTR regs pc mem xa lg h :
    UEnv (h_pmpcfg0 h) mem xa h -> PmpPc pc h -> USt3 pc (getReg regs 1) (getReg regs 8) ->
    UTs (USt pc regs mem xa lg h) (fun t => TrapAny (phase_log pc regs lg) h t /\ TrapRam h mem xa t).
  Proof.
    intros HE (Hp2 & Hp0 & Hp1) H.
    assert (key: forall c, h_pmpcfg0 h = c -> UEnv c mem xa h) by (intros c Hc; rewrite <- Hc; exact HE).
    assert (lift: forall c m x, h_pmpcfg0 h = c -> UEnv c m x h -> UEnv (h_pmpcfg0 h) m x h)
      by (intros c m x Hc HH; rewrite Hc; exact HH).
    assert (Hu: forall v, 0 <= v < 2 ^ 32 -> Zmod.unsigned (pcZ v) = v)
      by (intros v Hv; unfold pcZ; apply unsigned_ZToReg32; exact Hv).
    destruct H as [-> | [(-> & Hra & s & Hs & Hr) | [(-> & Hra & s & Hs & Hr) | [-> | [(-> & Hra) | [(-> & Hra) | [-> | [-> | ->]]]]]]]].
    - assert (Hc0: h_pmpcfg0 h = cfgP0) by (apply Hp0; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (phase_startR regs mem xa lg h (key _ Hc0))|].
      intros t Ht. split; [|exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (fun m x H => eq_rect_r (fun c => RamOnly c mem xa m x) (proj2 H) Hc0))].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc0 (proj1 H)) _ _);
      [ (intros r Hr; left; exact (conj eq_refl (proj1 Hr)))
      | apply cfgpc0; [lia | exact Hc0] ].
    - assert (Hc0: h_pmpcfg0 h = cfgP0) by (apply Hp0; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (phase_send_resume regs mem xa lg h s (getReg regs 11) (key _ Hc0) Hra Hs Hr eq_refl)|].
      intros t Ht. split; [|exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa))].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc0 (EqEnv_UEnv _ _ _ _ (key _ Hc0) m x H)) _ _);
      [ (intros r Hr'; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc0; [lia | exact Hc0] ].
    - assert (Hc0: h_pmpcfg0 h = cfgP0) by (apply Hp0; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (phase_yield_resume regs mem xa lg h s (key _ Hc0) Hra Hs Hr)|].
      intros t Ht. split; [|exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa))].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc0 (EqEnv_UEnv _ _ _ _ (key _ Hc0) m x H)) _ _);
      [ (intros r Hr'; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc0; [lia | exact Hc0] ].
    - assert (Hc1: h_pmpcfg0 h = cfgP1) by (apply Hp1; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (cphase_startR regs mem xa lg h (key _ Hc1))|].
      intros t Ht. split; [|exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (fun m x H => eq_rect_r (fun c => RamOnly c mem xa m x) (proj2 H) Hc1))].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc1 (proj1 H)) _ _);
      [ (intros r Hr'; right; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc1; [lia | exact Hc1] ].
    - assert (Hc1: h_pmpcfg0 h = cfgP1) by (apply Hp1; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (cphase_after_recvR regs mem xa lg h (key _ Hc1) Hra)|].
      intros t Ht. split; [|exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (fun m x H => eq_rect_r (fun c => RamOnly c mem xa m x) (proj2 H) Hc1))].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc1 (proj1 H)) _ _);
      [ (intros r Hr'; right; right; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc1; [lia | exact Hc1] ].
    - assert (Hc1: h_pmpcfg0 h = cfgP1) by (apply Hp1; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (cphase_yield_resume regs mem xa lg h (key _ Hc1) Hra)|].
      intros t Ht. split; [|exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa))].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc1 (EqEnv_UEnv _ _ _ _ (key _ Hc1) m x H)) _ _);
      [ (intros r Hr'; right; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc1; [lia | exact Hc1] ].
    - assert (Hc2: h_pmpcfg0 h = cfgP2) by (apply Hp2; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (iphase_start regs mem xa lg h (key _ Hc2))|].
      intros t Ht. split; [|exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa))].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
      [ (intros r Hr'; right; right; right; right; left; exact (conj eq_refl Hr'))
      | apply cfgpc2; [lia | exact Hc2] ].
    - assert (Hc2: h_pmpcfg0 h = cfgP2) by (apply Hp2; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (iphase_resume regs mem xa lg h (key _ Hc2))|].
      intros t Ht. unfold RelAfter in Ht. split; [|destruct (Utility.reg_eqb (getReg regs 11) (ZToReg (-1))); exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa))].
      destruct (Utility.reg_eqb (getReg regs 11) (ZToReg (-1))).
      + refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
        [ (intros r Hr'; right; right; right; right; left; exact (conj eq_refl Hr'))
        | apply cfgpc2; [lia | exact Hc2] ].
      + refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
        [ (intros r Hr'; right; right; right; right; right; exact (conj eq_refl (ex_intro (fun v => RelSendRp v r) _ Hr')))
        | apply cfgpc2; [lia | exact Hc2] ].
    - assert (Hc2: h_pmpcfg0 h = cfgP2) by (apply Hp2; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (iphase_resume2 regs mem xa lg h (key _ Hc2))|].
      intros t Ht. split; [|exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa))].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
      [ (intros r Hr'; right; right; right; right; left; exact (conj eq_refl Hr'))
      | apply cfgpc2; [lia | exact Hc2] ].
  Qed.

  (** ** C6 : l'adresse de l'[ecall] et les valeurs des registres à la trap, selon le point de reprise *)
  Definition ValsAt (pc: word) (regs: Registers) (pcE: Z) (r: Registers) : Prop :=
    (pc = pcZ 0x2000 -> pcE = 0x2074 /\ SendRp r /\ SendV 0 r) /\
    (pc = pcZ 0x2078 -> pcE = 0x2094 /\ YieldRp r /\ YieldV (Zmod.unsigned (getReg regs 8)) (getReg regs 11) r) /\
    (pc = pcZ 0x2098 -> pcE = 0x2074 /\ SendRp r /\ SendV (Zmod.unsigned (getReg regs 8)) r) /\
    (pc = pcZ 0x3000 \/ pc = pcZ 0x3078 -> pcE = 0x3064 /\ RecvRp r /\ RecvV r) /\
    (pc = pcZ 0x3068 -> pcE = 0x3074 /\ CYieldRp r /\ getReg r 11 = cy_a (getReg regs 11)) /\
    (pc = pcZ 0x1C00 \/ pc = pcZ 0x1C24 -> pcE = 0x1C0C /\ RelRecvRp r) /\
    (pc = pcZ 0x1C10 -> (Utility.reg_eqb (getReg regs 11) (ZToReg (-1)) = true -> pcE = 0x1C0C /\ RelRecvRp r) /\
                        (Utility.reg_eqb (getReg regs 11) (ZToReg (-1)) = false -> pcE = 0x1C20 /\ RelSendRp (getReg regs 11) r)).

  Definition TrapVal (pc: word) (regs: Registers) (h: HW) (t: MPrivMachine) : Prop :=
    exists m mc pcE, TrapState h (sP m mc (of_hw h) User) t /\ m.(RiscvMachine.getPc) = pcZ pcE /\
      ValsAt pc regs pcE m.(RiscvMachine.getRegs).

  Lemma pcZ_neq a b : 0 <= a < 2 ^ 32 -> 0 <= b < 2 ^ 32 -> a <> b -> pcZ a <> pcZ b.
  Proof.
    intros Ha Hb Hab E. apply Hab. apply (f_equal Zmod.unsigned) in E. unfold pcZ in E.
    rewrite !unsigned_ZToReg32 in E by assumption. exact E.
  Qed.

  Lemma TrapAt_val pcE Rp E lg h t pc0 regs0 :
    TrapAt pcE Rp E lg h t -> (forall r, Rp r -> ValsAt pc0 regs0 pcE r) -> TrapVal pc0 regs0 h t.
  Proof. intros (m & mc & H1 & H2 & H3 & _) HW. exists m, mc, pcE. exact (conj H1 (conj H2 (HW _ H3))). Qed.

  Ltac vals_neq := intros ?E; exfalso; revert E; apply pcZ_neq; lia.
  Ltac vals_hit Hv Hs := split; [reflexivity | first [exact Hv | rewrite Hs, unsigned_ZToReg32 by lia; exact Hv]].
  Ltac vals Hv Hs :=
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))));
    [ first [ intros _; vals_hit Hv Hs | vals_neq ]
    | first [ intros _; vals_hit Hv Hs | vals_neq ]
    | first [ intros _; vals_hit Hv Hs | vals_neq ]
    | intros [?E | ?E]; first [ vals_hit Hv Hs | exfalso; revert E; apply pcZ_neq; lia ]
    | first [ intros _; vals_hit Hv Hs | vals_neq ]
    | intros [?E | ?E]; exfalso; revert E; apply pcZ_neq; lia
    | vals_neq ].
  Ltac valsI Hv :=
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))));
    [ vals_neq | vals_neq | vals_neq
    | intros [?E | ?E]; exfalso; revert E; apply pcZ_neq; lia
    | vals_neq
    | intros [?E | ?E]; (split; [reflexivity | exact Hv])
    | vals_neq ].
  Ltac valsJ Hv :=
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))));
    [ vals_neq | vals_neq | vals_neq
    | intros [?E | ?E]; exfalso; revert E; apply pcZ_neq; lia
    | vals_neq
    | intros [?E | ?E]; exfalso; revert E; apply pcZ_neq; lia
    | intros _; (split; [reflexivity | exact Hv]) ].

  Ltac valsJt Hb Hv :=
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))));
    [ vals_neq | vals_neq | vals_neq
    | intros [?E | ?E]; exfalso; revert E; apply pcZ_neq; lia
    | vals_neq
    | intros [?E | ?E]; exfalso; revert E; apply pcZ_neq; lia
    | intros _; split; [ intros _; split; [reflexivity | exact Hv] | intros Hb'; rewrite Hb in Hb'; discriminate Hb' ] ].
  Ltac valsJf Hb Hv :=
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))));
    [ vals_neq | vals_neq | vals_neq
    | intros [?E | ?E]; exfalso; revert E; apply pcZ_neq; lia
    | vals_neq
    | intros [?E | ?E]; exfalso; revert E; apply pcZ_neq; lia
    | intros _; split; [ intros Hb'; rewrite Hb in Hb'; discriminate Hb' | intros _; split; [reflexivity | exact Hv] ] ].

  (** [user_UTR] avec, en plus, les valeurs des registres à la trap ([TrapVal]). *)
  Lemma user_UTRV regs pc mem xa lg h :
    UEnv (h_pmpcfg0 h) mem xa h -> PmpPc pc h -> USt3 pc (getReg regs 1) (getReg regs 8) ->
    UTs (USt pc regs mem xa lg h)
        (fun t => TrapAny (phase_log pc regs lg) h t /\ TrapRam h mem xa t /\ TrapVal pc regs h t).
  Proof.
    intros HE (Hp2 & Hp0 & Hp1) H.
    assert (key: forall c, h_pmpcfg0 h = c -> UEnv c mem xa h) by (intros c Hc; rewrite <- Hc; exact HE).
    assert (lift: forall c m x, h_pmpcfg0 h = c -> UEnv c m x h -> UEnv (h_pmpcfg0 h) m x h)
      by (intros c m x Hc HH; rewrite Hc; exact HH).
    assert (Hu: forall v, 0 <= v < 2 ^ 32 -> Zmod.unsigned (pcZ v) = v)
      by (intros v Hv; unfold pcZ; apply unsigned_ZToReg32; exact Hv).
    destruct H as [-> | [(-> & Hra & s & Hs & Hr) | [(-> & Hra & s & Hs & Hr) | [-> | [(-> & Hra) | [(-> & Hra) | [-> | [-> | ->]]]]]]]].
    - assert (Hc0: h_pmpcfg0 h = cfgP0) by (apply Hp0; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (phase_startR regs mem xa lg h (key _ Hc0))|].
      intros t Ht. split; [|split; [exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (fun m x H => eq_rect_r (fun c => RamOnly c mem xa m x) (proj2 H) Hc0))
                                   | refine (TrapAt_val _ _ _ _ _ _ _ _ Ht _); intros r Hv; vals Hv Hv ] ].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc0 (proj1 H)) _ _);
      [ (intros r Hr; left; exact (conj eq_refl (proj1 Hr)))
      | apply cfgpc0; [lia | exact Hc0] ].
    - assert (Hc0: h_pmpcfg0 h = cfgP0) by (apply Hp0; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (phase_send_resume regs mem xa lg h s (getReg regs 11) (key _ Hc0) Hra Hs Hr eq_refl)|].
      intros t Ht. split; [|split; [exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa))
                                   | refine (TrapAt_val _ _ _ _ _ _ _ _ Ht _); intros r Hv; vals Hv Hs ] ].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc0 (EqEnv_UEnv _ _ _ _ (key _ Hc0) m x H)) _ _);
      [ (intros r Hr'; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc0; [lia | exact Hc0] ].
    - assert (Hc0: h_pmpcfg0 h = cfgP0) by (apply Hp0; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (phase_yield_resume regs mem xa lg h s (key _ Hc0) Hra Hs Hr)|].
      intros t Ht. split; [|split; [exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa))
                                   | refine (TrapAt_val _ _ _ _ _ _ _ _ Ht _); intros r Hv; vals Hv Hs ] ].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc0 (EqEnv_UEnv _ _ _ _ (key _ Hc0) m x H)) _ _);
      [ (intros r Hr'; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc0; [lia | exact Hc0] ].
    - assert (Hc1: h_pmpcfg0 h = cfgP1) by (apply Hp1; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (cphase_startR regs mem xa lg h (key _ Hc1))|].
      intros t Ht. split; [|split; [exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (fun m x H => eq_rect_r (fun c => RamOnly c mem xa m x) (proj2 H) Hc1))
                                   | refine (TrapAt_val _ _ _ _ _ _ _ _ Ht _); intros r Hv; vals Hv Hv ] ].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc1 (proj1 H)) _ _);
      [ (intros r Hr'; right; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc1; [lia | exact Hc1] ].
    - assert (Hc1: h_pmpcfg0 h = cfgP1) by (apply Hp1; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (cphase_after_recvR regs mem xa lg h (key _ Hc1) Hra)|].
      intros t Ht. split; [|split; [exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (fun m x H => eq_rect_r (fun c => RamOnly c mem xa m x) (proj2 H) Hc1))
                                   | refine (TrapAt_val _ _ _ _ _ _ _ _ Ht _); intros r Hv; vals Hv Hv ] ].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc1 (proj1 H)) _ _);
      [ (intros r Hr'; right; right; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc1; [lia | exact Hc1] ].
    - assert (Hc1: h_pmpcfg0 h = cfgP1) by (apply Hp1; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (cphase_yield_resume regs mem xa lg h (key _ Hc1) Hra)|].
      intros t Ht. split; [|split; [exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa))
                                   | refine (TrapAt_val _ _ _ _ _ _ _ _ Ht _); intros r Hv; vals Hv Hv ] ].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc1 (EqEnv_UEnv _ _ _ _ (key _ Hc1) m x H)) _ _);
      [ (intros r Hr'; right; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc1; [lia | exact Hc1] ].
    - assert (Hc2: h_pmpcfg0 h = cfgP2) by (apply Hp2; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (iphase_start regs mem xa lg h (key _ Hc2))|].
      intros t Ht. split; [|split; [exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa))
                                   | refine (TrapAt_val _ _ _ _ _ _ _ _ Ht _); intros r Hv; valsI Hv ] ].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
      [ (intros r Hr'; right; right; right; right; left; exact (conj eq_refl Hr'))
      | apply cfgpc2; [lia | exact Hc2] ].
    - assert (Hc2: h_pmpcfg0 h = cfgP2) by (apply Hp2; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (iphase_resume regs mem xa lg h (key _ Hc2))|].
      intros t Ht. unfold RelAfter in Ht. destruct (Utility.reg_eqb (getReg regs 11) (ZToReg (-1))) eqn:Hb.
      + split; [|split; [exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa))
                        | refine (TrapAt_val _ _ _ _ _ _ _ _ Ht _); intros r Hv; valsJt Hb Hv ] ].
        refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
        [ (intros r Hr'; right; right; right; right; left; exact (conj eq_refl Hr'))
        | apply cfgpc2; [lia | exact Hc2] ].
      + split; [|split; [exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa))
                        | refine (TrapAt_val _ _ _ _ _ _ _ _ Ht _); intros r Hv; valsJf Hb Hv ] ].
        refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
        [ (intros r Hr'; right; right; right; right; right; exact (conj eq_refl (ex_intro (fun v => RelSendRp v r) _ Hr')))
        | apply cfgpc2; [lia | exact Hc2] ].
    - assert (Hc2: h_pmpcfg0 h = cfgP2) by (apply Hp2; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (iphase_resume2 regs mem xa lg h (key _ Hc2))|].
      intros t Ht. split; [|split; [exact (TrapAt_ram _ _ _ _ _ _ _ _ Ht (EqEnv_RamOnly _ mem xa))
                                   | refine (TrapAt_val _ _ _ _ _ _ _ _ Ht _); intros r Hv; valsI Hv ] ].
      refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
      [ (intros r Hr'; right; right; right; right; left; exact (conj eq_refl Hr'))
      | apply cfgpc2; [lia | exact Hc2] ].
  Qed.
End SysR.

(** ** Les registres définis au départ restent définis le long de toute exécution *)
Require Import coqutil.Tactics.Tactics.

Section RegsR.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  Definition RM (r0 r: Registers) : Prop := forall x, (exists v, map.get r0 x = Some v) -> exists v, map.get r x = Some v.
  Definition RMs (s s': MPrivMachine) : Prop :=
    RM s.(mpbase).(getMachine).(RiscvMachine.getRegs) s'.(mpbase).(getMachine).(RiscvMachine.getRegs).

  Lemma RM_refl r : RM r r.
  Proof. intros x H. exact H. Qed.

  Lemma RM_trans r1 r2 r3 : RM r1 r2 -> RM r2 r3 -> RM r1 r3.
  Proof. intros A B x H. exact (B x (A x H)). Qed.

  Lemma RM_setReg r reg v : RM r (MinimalMMIO.setReg reg v r).
  Proof. intros x H. exact (setReg_defined r reg v x H). Qed.

  Lemma interpret_action_RM a (b: RiscvMachine) postF postA :
    MinimalMMIO.interpret_action a b postF postA ->
    MinimalMMIO.interpret_action a b (fun r b' => postF r b' /\ RM b.(RiscvMachine.getRegs) b'.(RiscvMachine.getRegs))
                                     (fun b' => postA b' /\ RM b.(RiscvMachine.getRegs) b'.(RiscvMachine.getRegs)).
  Proof.
    destruct b, a; cbn; cbv [MinimalMMIO.store MinimalMMIO.nonmem_load MinimalMMIO.nonmem_store]; cbn;
      repeat destruct_one_match;
      intuition eauto using RM_refl, RM_setReg.
  Qed.

  Lemma interpret_priv_RM a (s: PrivMachine) postF postA :
    interpret_priv a s postF postA ->
    interpret_priv a s (fun r s' => postF r s' /\ RM s.(pbase).(RiscvMachine.getRegs) s'.(pbase).(RiscvMachine.getRegs))
                       (fun s' => postA s' /\ RM s.(pbase).(RiscvMachine.getRegs) s'.(pbase).(RiscvMachine.getRegs)).
  Proof.
    intros H. destruct s as [b cs md].
    destruct a; cbn [interpret_priv pcsrs pmode pbase] in H |- *;
      try first
        [ (destruct (regs_get cs _); [exact (conj H (RM_refl _)) | contradiction])
        | (destruct (regs_set cs _ _); [exact (conj H (RM_refl _)) | contradiction])
        | (destruct H as [Hok H]; refine (conj Hok (conj H _)); destruct b; exact (RM_refl _))
        | (destruct (pmp_gate _ cs md _ _ _);
           [ (eapply interpret_action_weaken_post; [| | exact (interpret_action_RM _ _ _ _ H)];
              [ intros r b' [A B]; exact (conj A B) | intros b' [A B]; exact (conj A B) ])
           | (refine (conj H _); destruct b; exact (RM_refl _)) ])
        | exact (conj H (RM_refl _))
        | (eapply interpret_action_weaken_post; [| | exact (interpret_action_RM _ _ _ _ H)];
           [ intros r b' [A B]; exact (conj A B) | intros b' [A B]; exact (conj A B) ]) ].
  Qed.

  Lemma sat_RM {A} (m: M A) :
    forall (s: MPrivMachine) (PF: A -> MPrivMachine -> Prop) PA,
    mcomp_sat_priv m s PF PA ->
    mcomp_sat_priv m s (fun r s' => PF r s' /\ RMs s s') (fun s' => PA s' /\ RMs s s').
  Proof.
    induction m as [a k IH | x]; intros s PF PA H.
    - cbv [mcomp_sat_priv free.interpret] in H |- *.
      cbn [free.interpret_fix free.interpret_body] in H |- *.
      cbv [interp_action_priv] in H |- *.
      eapply (interpret_priv_weaken_post _ _ _ _ _); [| | exact (interpret_priv_RM _ _ _ _ H)].
      + intros r p (Hk & Hr).
        pose proof (IH r (rewrap a s p) PF PA Hk) as Hk'.
        eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [| | exact Hk'].
        * intros v s' (A1 & B1). refine (conj A1 (RM_trans _ _ _ _ B1)). exact Hr.
        * intros s' (A1 & B1). refine (conj A1 (RM_trans _ _ _ _ B1)). exact Hr.
      + intros p (Hp & Hr). exact (conj Hp Hr).
    - exact (conj H (RM_refl _)).
  Qed.

  (** Le long de toute exécution utilisateur, les registres définis au départ restent définis. *)
  Lemma UT_RM s P : UT s P -> UT s (fun t => P t /\ RMs s t).
  Proof.
    unfold UT. induction 1 as [s P HP | s P mid Hstep Hmid IH].
    - apply runsToDone. exact (conj HP (RM_refl _)).
    - destruct Hstep as [Hu Hsat].
      apply (runsToStep _ _ _ (fun s' => mid s' /\ RMs s s')).
      + split; [exact Hu|]. exact (sat_RM _ s _ _ Hsat).
      + intros s' (Hm & Hr).
        eapply runsTo_weaken; [exact (IH s' Hm)|].
        intros t (Ht & Hr'). exact (conj Ht (RM_trans _ _ _ Hr Hr')).
  Qed.
End RegsR.

(** ** C6 : le journal des entrées-sorties ne fait que croître, et tout pas a au moins une issue *)
Section LogR.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  (** [LogExt l l'] : [l'] prolonge [l] (de nouveaux événements en tête). *)
  Definition LogExt (l l': list LogItem) : Prop := exists ev, l' = ev ++ l.
  Definition LEs (s s': MPrivMachine) : Prop :=
    LogExt s.(mpbase).(getMachine).(RiscvMachine.getLog) s'.(mpbase).(getMachine).(RiscvMachine.getLog).

  Lemma LogExt_refl l : LogExt l l.
  Proof. exists nil. reflexivity. Qed.

  Lemma LogExt_trans l1 l2 l3 : LogExt l1 l2 -> LogExt l2 l3 -> LogExt l1 l3.
  Proof. intros (e1 & ->) (e2 & ->). exists (e2 ++ e1). rewrite app_assoc. reflexivity. Qed.

  Lemma LogExt_cons l x : LogExt l (x :: l).
  Proof. exists (x :: nil). reflexivity. Qed.

  Lemma interpret_action_LE a (b: RiscvMachine) postF postA :
    MinimalMMIO.interpret_action a b postF postA ->
    MinimalMMIO.interpret_action a b (fun r b' => postF r b' /\ LogExt b.(RiscvMachine.getLog) b'.(RiscvMachine.getLog))
                                     (fun b' => postA b' /\ LogExt b.(RiscvMachine.getLog) b'.(RiscvMachine.getLog)).
  Proof.
    destruct b, a; cbn; cbv [MinimalMMIO.store MinimalMMIO.nonmem_load MinimalMMIO.nonmem_store]; cbn;
      repeat destruct_one_match;
      intuition eauto using LogExt_refl, LogExt_cons.
  Qed.

  Lemma interpret_priv_LE a (s: PrivMachine) postF postA :
    interpret_priv a s postF postA ->
    interpret_priv a s (fun r s' => postF r s' /\ LogExt s.(pbase).(RiscvMachine.getLog) s'.(pbase).(RiscvMachine.getLog))
                       (fun s' => postA s' /\ LogExt s.(pbase).(RiscvMachine.getLog) s'.(pbase).(RiscvMachine.getLog)).
  Proof.
    intros H. destruct s as [b cs md].
    destruct a; cbn [interpret_priv pcsrs pmode pbase] in H |- *;
      try first
        [ (destruct (regs_get cs _); [exact (conj H (LogExt_refl _)) | contradiction])
        | (destruct (regs_set cs _ _); [exact (conj H (LogExt_refl _)) | contradiction])
        | (destruct H as [Hok H]; refine (conj Hok (conj H _)); destruct b; exact (LogExt_refl _))
        | (destruct (pmp_gate _ cs md _ _ _);
           [ (eapply interpret_action_weaken_post; [| | exact (interpret_action_LE _ _ _ _ H)];
              [ intros r b' [A B]; exact (conj A B) | intros b' [A B]; exact (conj A B) ])
           | (refine (conj H _); destruct b; exact (LogExt_refl _)) ])
        | exact (conj H (LogExt_refl _))
        | (eapply interpret_action_weaken_post; [| | exact (interpret_action_LE _ _ _ _ H)];
           [ intros r b' [A B]; exact (conj A B) | intros b' [A B]; exact (conj A B) ]) ].
  Qed.

  Lemma sat_LE {A} (m: M A) :
    forall (s: MPrivMachine) (PF: A -> MPrivMachine -> Prop) PA,
    mcomp_sat_priv m s PF PA ->
    mcomp_sat_priv m s (fun r s' => PF r s' /\ LEs s s') (fun s' => PA s' /\ LEs s s').
  Proof.
    induction m as [a k IH | x]; intros s PF PA H.
    - cbv [mcomp_sat_priv free.interpret] in H |- *.
      cbn [free.interpret_fix free.interpret_body] in H |- *.
      cbv [interp_action_priv] in H |- *.
      eapply (interpret_priv_weaken_post _ _ _ _ _); [| | exact (interpret_priv_LE _ _ _ _ H)].
      + intros r p (Hk & Hr).
        pose proof (IH r (rewrap a s p) PF PA Hk) as Hk'.
        eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [| | exact Hk'].
        * intros v s' (A1 & B1). refine (conj A1 (LogExt_trans _ _ _ _ B1)). exact Hr.
        * intros s' (A1 & B1). refine (conj A1 (LogExt_trans _ _ _ _ B1)). exact Hr.
      + intros p (Hp & Hr). exact (conj Hp Hr).
    - exact (conj H (LogExt_refl _)).
  Qed.

  Lemma interpret_action_nv a (b: RiscvMachine) postF postA :
    MinimalMMIO.interpret_action a b postF postA -> (exists r b', postF r b') \/ (exists b', postA b').
  Proof.
    destruct b, a; cbn; cbv [MinimalMMIO.store MinimalMMIO.nonmem_load MinimalMMIO.nonmem_store]; cbn;
      repeat destruct_one_match; intros H;
      repeat match goal with
             | H: _ /\ _ |- _ => destruct H
             | H: exists _, _ |- _ => destruct H
             end;
      first [ left; eexists _, _; eassumption
            | right; eexists; eassumption
            | contradiction
            | left; eexists _, _; eauto ].
  Qed.

  Lemma interpret_priv_nv a (s: PrivMachine) postF postA :
    interpret_priv a s postF postA -> (exists r s', postF r s') \/ (exists s', postA s').
  Proof.
    intros H. destruct s as [b cs md].
    destruct a; cbn [interpret_priv pcsrs pmode pbase] in H;
      try first
        [ (destruct (regs_get cs _); [left; eexists _, _; exact H | contradiction])
        | (destruct (regs_set cs _ _); [left; eexists _, _; exact H | contradiction])
        | (destruct H as [_ H]; right; eexists; exact H)
        | (destruct (pmp_gate _ cs md _ _ _);
           [ (destruct (interpret_action_nv _ _ _ _ H) as [(r & b' & Hb) | (b' & Hb)];
              [left; eexists _, _; exact Hb | right; eexists; exact Hb])
           | right; eexists; exact H ])
        | (left; eexists _, _; exact H)
        | (destruct (interpret_action_nv _ _ _ _ H) as [(r & b' & Hb) | (b' & Hb)];
           [left; eexists _, _; exact Hb | right; eexists; exact Hb]) ].
  Qed.

  Lemma sat_nv {A} (m: M A) :
    forall (s: MPrivMachine) (PF: A -> MPrivMachine -> Prop) PA,
    mcomp_sat_priv m s PF PA -> (exists r s', PF r s') \/ (exists s', PA s').
  Proof.
    induction m as [a k IH | x]; intros s PF PA H.
    - cbv [mcomp_sat_priv free.interpret] in H.
      cbn [free.interpret_fix free.interpret_body] in H.
      cbv [interp_action_priv] in H.
      destruct (interpret_priv_nv _ _ _ _ H) as [(r & p & Hk) | (p & Hp)].
      + exact (IH r (rewrap a s p) PF PA Hk).
      + right. eexists. exact Hp.
    - left. exists x, s. exact H.
  Qed.

  (** Tout pas a une issue, et toute issue prolonge le journal. *)
  Lemma sat_step_nv (m: M unit) s post : sat_step m s post -> exists s', post s'.
  Proof. intros H. destruct (sat_nv m s _ _ H) as [(_ & s' & H') | (s' & H')]; exists s'; exact H'. Qed.

  Lemma sat_step_LE (m: M unit) s post : sat_step m s post -> sat_step m s (fun s' => post s' /\ LEs s s').
  Proof. intros H. exact (sat_LE m s _ _ H). Qed.
End LogR.
