(** * Interruptions, phase 2, lot L3 : transport de [UT] sans égalité des traces de fuite (variante [KUtRelC]).

    Copie de [KUtRelB] (module [C]) où la relation de machines [BRelT] n'impose plus [getTrace b1 = getTrace b2] :
    l'exécution ne lit jamais la trace de fuite, et aucun invariant de la boucle ne la fixe (le noyau compilé ne la
    contraint qu'après oubli).  [C.ut_rel] : [UT s1 P] donne [UT s2 P'] pour [s2] relié à [s1] (journaux, CSR à
    [mscratch], [mtie], [msie] près, registres, pc, mémoire et adresses exécutables égaux), sans condition sur les
    traces. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Tactics.Tactics.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.CSR riscv.Spec.LeakageOfInstr.
Require riscv.Spec.CSRSpec riscv.Spec.CSRGetSet riscv.Spec.ExecuteCSR.
Require Import riscv.Utility.Monads. Import MonadNotations.
Require Import riscv.Spec.CSRField.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.PmpSpec processor.PrivPlatform processor.CsrSpec processor.KernelConf processor.KernelConf2
  processor.Transfer processor.KernelUT processor.KernelMie processor.KernelMieRun processor.KernelPhase
  processor.KernelUserCsr processor.KernelUserNI.
Require Import KUtRel.
Require KUserPC.
Import ListNotations.

Local Open Scope Z_scope.
Module C.
Section ALL.
  Variables X1 X2 : Z * Z * Z.

  Definition tieOf (c: PrivRegs) : Z * Z * Z := (r_mscratch c, r_mtie c, r_msie c).
  Definition erase (c: PrivRegs) : PrivRegs :=
    mkPrivRegs 0 0 0 (r_mtvb c) (r_mtvm c) 0 0 (r_mie c) 0 0 0 0 (r_meie c) (r_msip c)
               (r_pmpcfg0 c) (r_pmpaddr0 c) (r_pmpaddr1 c) (r_pmpaddr2 c) (r_pmpaddr3 c) (r_tw c) (r_mprv c).
  Definition CsrRel (c1 c2: PrivRegs) : Prop := erase c1 = erase c2 /\ tieOf c1 = X1 /\ tieOf c2 = X2.

  Lemma tie_trap_final md c : tieOf (trap_final md c) = tieOf c. Proof. destruct c; reflexivity. Qed.
  Lemma tie_pmp_fault_final md pc addr cause c : tieOf (pmp_fault_final md pc addr cause c) = tieOf c.
  Proof. destruct c; reflexivity. Qed.
  Lemma tie_raise_regs c pc code info : tieOf (raise_regs c pc code info) = tieOf c. Proof. destruct c; reflexivity. Qed.

  Lemma erase_trap_final md c1 c2 : erase c1 = erase c2 -> erase (trap_final md c1) = erase (trap_final md c2).
  Proof. unfold erase. destruct c1, c2. cbn. intros H. injection H as. subst. reflexivity. Qed.
  Lemma erase_pmp_fault_final md pc addr cause c1 c2 :
    erase c1 = erase c2 -> erase (pmp_fault_final md pc addr cause c1) = erase (pmp_fault_final md pc addr cause c2).
  Proof. unfold erase. destruct c1, c2. cbn. intros H. injection H as. subst. reflexivity. Qed.
  Lemma erase_raise_regs c1 c2 pc code info :
    erase c1 = erase c2 -> erase (raise_regs c1 pc code info) = erase (raise_regs c2 pc code info).
  Proof. unfold raise_regs, erase. destruct c1, c2. cbn. intros H. injection H as. subst. reflexivity. Qed.

  Lemma CsrRel_trap_final md c1 c2 : CsrRel c1 c2 -> CsrRel (trap_final md c1) (trap_final md c2).
  Proof. intros (H & T1 & T2). refine (conj (erase_trap_final md c1 c2 H) (conj _ _)); rewrite tie_trap_final; assumption. Qed.
  Lemma CsrRel_pmp_fault_final md pc addr cause c1 c2 :
    CsrRel c1 c2 -> CsrRel (pmp_fault_final md pc addr cause c1) (pmp_fault_final md pc addr cause c2).
  Proof.
    intros (H & T1 & T2). refine (conj (erase_pmp_fault_final md pc addr cause c1 c2 H) (conj _ _));
      rewrite tie_pmp_fault_final; assumption.
  Qed.
  Lemma CsrRel_raise_regs c1 c2 pc code info :
    CsrRel c1 c2 -> CsrRel (raise_regs c1 pc code info) (raise_regs c2 pc code info).
  Proof.
    intros (H & T1 & T2). refine (conj (erase_raise_regs c1 c2 pc code info H) (conj _ _)); rewrite tie_raise_regs; assumption.
  Qed.

  (** Égalité des CSR à [mscratch], [mtie] et [msie] près (états de mode M après un trap : [trap_final] fixe tous les
      autres champs). *)
  Definition setscr (c: PrivRegs) (v: Z) : PrivRegs :=
    mkPrivRegs v (r_mepc c) (r_mtval c) (r_mtvb c) (r_mtvm c) (r_mcc c) (r_mci c) (r_mie c) (r_mpie c) (r_mpp c)
      0 0 (r_meie c) (r_msip c) (r_pmpcfg0 c) (r_pmpaddr0 c) (r_pmpaddr1 c) (r_pmpaddr2 c)
      (r_pmpaddr3 c) (r_tw c) (r_mprv c).
  Definition CsrRelM (c1 c2: PrivRegs) : Prop := setscr c1 0 = setscr c2 0.

  Lemma vmu md (c1 c2: PrivRegs) : md = User -> md = Machine -> CsrRelM c1 c2.
  Proof. intros -> H. discriminate H. Qed.

  Lemma CsrRelM_raise md c1 c2 pc code info : CsrRel c1 c2 ->
    CsrRelM (trap_final md (raise_regs c1 pc code info)) (trap_final md (raise_regs c2 pc code info)).
  Proof.
    intros (H & _ & _). unfold erase in H. unfold raise_regs, CsrRelM. destruct c1, c2. cbn in H. injection H as. subst.
    cbn. reflexivity.
  Qed.

  Lemma CsrRelM_pmp_fault_final md pc addr cause c1 c2 : CsrRel c1 c2 ->
    CsrRelM (pmp_fault_final md pc addr cause c1) (pmp_fault_final md pc addr cause c2).
  Proof.
    intros (H & _ & _). unfold erase in H. unfold CsrRelM. destruct c1, c2. cbn in H. injection H as. subst.
    cbn. reflexivity.
  Qed.

  Lemma CsrRelM_pf md pc1 pc2 addr cause c1 c2 : pc1 = pc2 -> CsrRel c1 c2 ->
    CsrRelM (pmp_fault_final md pc1 addr cause c1) (pmp_fault_final md pc2 addr cause c2).
  Proof. intros <- H. apply CsrRelM_pmp_fault_final. exact H. Qed.

  Section URL.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  Hypothesis Hlogind : forall n l l' a v, MMIOReadOK n l a v -> MMIOReadOK n l' a v.
  (** Inclusion des adresses exécutables : seule la direction [b1] -> [b2] sert (une lecture d'instruction permise dans
      [b1] l'est dans [b2]). *)
  (** Variante (W) : l'inclusion ne porte que sur les octets de programme ([XProgG], générique en largeur, convertible
      avec [KXProg.XProg] quand [width = 32]) : le noyau ne dit rien des autres adresses exécutables. *)
  Definition XProgG (a: word) : Prop :=
    (0x1C00 <= Zmod.unsigned a < 0x1C14) \/ (0x2000 <= Zmod.unsigned a < 0x209C) \/ (0x3000 <= Zmod.unsigned a < 0x307C).
  Definition XSubP (x1 x2: list word) : Prop := forall a, XProgG a -> List.In a x1 -> List.In a x2.
  Lemma XSubP_remove (a: word) x1 x2 : XSubP x1 x2 -> XSubP (removeXAddr a x1) (removeXAddr a x2).
  Proof.
    intros H y HP. unfold removeXAddr. rewrite !List.filter_In. intros (H1 & H2). exact (conj (H y HP H1) H2).
  Qed.
  Lemma XSubP_inval n (a: word) x1 x2 : XSubP x1 x2 -> XSubP (invalidateWrittenXAddrs n a x1) (invalidateWrittenXAddrs n a x2).
  Proof.
    revert a. induction n as [|n IH]; intros a H; cbn [invalidateWrittenXAddrs]; [exact H|].
    apply XSubP_remove. apply IH. exact H.
  Qed.
  (** [BRelT] : comme [KUtRel.BRel], sans l'égalité des traces de fuite (l'exécution ne la lit jamais), et avec
      l'inclusion (et non l'égalité) des adresses exécutables. *)
  (** Les registres ne sont comparés que par leurs valeurs lues ([getReg]) : deux tables qui ne diffèrent que par des
      clés hors de 1..31 (jamais lues ni écrites par l'exécution) sont équivalentes. *)
  Definition RegAgree (r1 r2 : Registers) : Prop := forall k, MinimalMMIO.getReg r1 k = MinimalMMIO.getReg r2 k.

  Lemma RegAgree_setReg r1 r2 reg v : RegAgree r1 r2 -> RegAgree (MinimalMMIO.setReg reg v r1) (MinimalMMIO.setReg reg v r2).
  Proof.
    intros H k. unfold MinimalMMIO.setReg.
    destruct ((0 <? reg) && (reg <? 32))%bool eqn:E; [ | exact (H k) ].
    pose proof (H k) as Hk. unfold MinimalMMIO.getReg in Hk |- *.
    revert Hk. destruct ((0 <? k) && (k <? 32))%bool eqn:Ek; [ | reflexivity ]. intros Hk.
    destruct (Z.eq_dec reg k) as [<- | Hne].
    - rewrite !map.get_put_same. reflexivity.
    - rewrite !map.get_put_diff by (intro Hc; apply Hne; congruence). exact Hk.
  Qed.

  Definition BRelT L1 L2 (b1 b2: RiscvMachine) : Prop :=
    RegAgree (getRegs b1) (getRegs b2) /\ getPc b1 = getPc b2 /\ getNextPc b1 = getNextPc b2 /\ getMem b1 = getMem b2 /\
    XSubP (getXAddrs b1) (getXAddrs b2) /\ (exists d, getLog b1 = d ++ L1 /\ getLog b2 = d ++ L2).

  Ltac brelt_intro b1 b2 :=
    destruct b1 as [r1 p1 n1 m1 x1 l1 t1], b2 as [r2 p2 n2 m2 x2 l2 t2]; cbn;
    intros (E1 & E2 & E3 & E4 & E5 & (d & E6 & E7)); cbn in E1, E2, E3, E4, E5, E6, E7;
    subst p2 n2 m2.
  Ltac brelt_fin E1 E5 d E6 E7 := refine (conj E1 (conj eq_refl (conj eq_refl (conj eq_refl (conj E5 (ex_intro _ d (conj E6 E7))))))).

  Lemma BRelT_setReg L1 L2 b1 b2 reg v : BRelT L1 L2 b1 b2 ->
    BRelT L1 L2 (withRegs (MinimalMMIO.setReg reg v (getRegs b1)) b1) (withRegs (MinimalMMIO.setReg reg v (getRegs b2)) b2).
  Proof. brelt_intro b1 b2. brelt_fin (RegAgree_setReg _ _ reg v E1) E5 d E6 E7. Qed.
  Lemma BRelT_withNextPc L1 L2 b1 b2 r : BRelT L1 L2 b1 b2 -> BRelT L1 L2 (withNextPc r b1) (withNextPc r b2).
  Proof. brelt_intro b1 b2. brelt_fin E1 E5 d E6 E7. Qed.
  Lemma BRelT_updatePc L1 L2 b1 b2 : BRelT L1 L2 b1 b2 -> BRelT L1 L2 (updatePc b1) (updatePc b2).
  Proof. brelt_intro b1 b2. brelt_fin E1 E5 d E6 E7. Qed.
  Lemma BRelT_withLeak L1 L2 b1 b2 e : BRelT L1 L2 b1 b2 -> BRelT L1 L2 (withLeakageEvent e b1) (withLeakageEvent e b2).
  Proof. brelt_intro b1 b2. brelt_fin E1 E5 d E6 E7. Qed.
  Lemma BRelT_withLog L1 L2 b1 b2 e : BRelT L1 L2 b1 b2 -> BRelT L1 L2 (withLogItem e b1) (withLogItem e b2).
  Proof.
    brelt_intro b1 b2. subst l1 l2.
    refine (conj E1 (conj eq_refl (conj eq_refl (conj eq_refl (conj E5 (ex_intro _ (e :: d) (conj eq_refl eq_refl))))))).
  Qed.
  Lemma BRelT_regs L1 L2 b1 b2 : BRelT L1 L2 b1 b2 -> RegAgree (getRegs b1) (getRegs b2). Proof. intros H. exact (proj1 H). Qed.
  Lemma BRelT_pc L1 L2 b1 b2 : BRelT L1 L2 b1 b2 -> getPc b1 = getPc b2. Proof. intros H. exact (proj1 (proj2 H)). Qed.
  Lemma BRelT_mem L1 L2 b1 b2 : BRelT L1 L2 b1 b2 -> getMem b1 = getMem b2.
  Proof. intros H. exact (proj1 (proj2 (proj2 (proj2 H)))). Qed.
  Lemma BRelT_xa L1 L2 b1 b2 : BRelT L1 L2 b1 b2 -> XSubP (getXAddrs b1) (getXAddrs b2).
  Proof. intros H. exact (proj1 (proj2 (proj2 (proj2 (proj2 H))))). Qed.

  Lemma BRelT_of_withMem L1 L2 (bu br: RiscvMachine) :
    RegAgree (getRegs bu) (getRegs br) -> getPc bu = getPc br -> getNextPc bu = getNextPc br ->
    XSubP (getXAddrs bu) (getXAddrs br) -> getLog bu = L1 -> getLog br = L2 ->
    BRelT L1 L2 (withMem (getMem br) bu) br.
  Proof.
    destruct bu as [r1 p1 n1 m1 x1 l1 t1], br as [r2 p2 n2 m2 x2 l2 t2]; cbn.
    intros E1 E2 E3 E5 E6 E7. subst. refine (conj E1 (conj eq_refl (conj eq_refl (conj eq_refl (conj E5 (ex_intro _ [] (conj eq_refl eq_refl))))))).
  Qed.

  Lemma BRelT_xm L1 L2 b1 b2 n (a: word) m :
    BRelT L1 L2 b1 b2 -> BRelT L1 L2 (withXAddrs (invalidateWrittenXAddrs n a (getXAddrs b1)) (withMem m b1))
                                     (withXAddrs (invalidateWrittenXAddrs n a (getXAddrs b2)) (withMem m b2)).
  Proof.
    intros HB. pose proof (XSubP_inval n a _ _ (BRelT_xa _ _ _ _ HB)) as HX.
    revert HB. brelt_intro b1 b2.
    refine (conj E1 (conj eq_refl (conj eq_refl (conj eq_refl (conj HX (ex_intro _ d (conj E6 E7))))))).
  Qed.
  Lemma BRelT_xl L1 L2 b1 b2 n (a: word) e :
    BRelT L1 L2 b1 b2 -> BRelT L1 L2 (withXAddrs (invalidateWrittenXAddrs n a (getXAddrs b1)) (withLogItem e b1))
                                     (withXAddrs (invalidateWrittenXAddrs n a (getXAddrs b2)) (withLogItem e b2)).
  Proof.
    intros HB. pose proof (XSubP_inval n a _ _ (BRelT_xa _ _ _ _ HB)) as HX.
    revert HB. brelt_intro b1 b2. subst l1 l2.
    refine (conj E1 (conj eq_refl (conj eq_refl (conj eq_refl (conj HX (ex_intro _ (e :: d) (conj eq_refl eq_refl))))))).
  Qed.

  (** Les quatre octets de [a] sont des octets de programme ; le fetch d'un mot exécutable de [b1] n'est repris par
      [b2] que s'ils le sont (inclusion [XSubP]). *)
  Definition XProg4 (a: word) : Prop :=
    XProgG a /\ XProgG (Zmod.add a 1) /\ XProgG (Zmod.add a 2) /\ XProgG (Zmod.add a 3).
  Definition FQp (xa: list word) (p: riscv_primitive) : Prop :=
    match p with
    | LoadByte c a | LoadHalf c a | LoadWord c a | LoadDouble c a => c = Fetch -> isXAddr4 a xa -> XProg4 a
    | _ => True
    end.

  Lemma load_relT L1 L2 n ctxid (a: word) b1 b2 (PF: bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
    (ctxid = Fetch -> isXAddr4 a (getXAddrs b1) -> XProg4 a) ->
    BRelT L1 L2 b1 b2 ->
    ((ctxid = Fetch -> isXAddr4 a (getXAddrs b1)) /\
       match Memory.load_bytes n (getMem b1) a with
       | Some v => PF v b1 | None => MinimalMMIO.nonmem_load n ctxid a b1 PF end) ->
    ((ctxid = Fetch -> isXAddr4 a (getXAddrs b2)) /\
       match Memory.load_bytes n (getMem b2) a with
       | Some v => exists b1', PF v b1' /\ BRelT L1 L2 b1' b2
       | None => MinimalMMIO.nonmem_load n ctxid a b2 (fun v b' => exists b1', PF v b1' /\ BRelT L1 L2 b1' b') end).
  Proof.
    intros FQ HB [Hx H]. split.
    - intros Hf. pose proof (Hx Hf) as Hx4. destruct Hx4 as (A & B & C & D).
      destruct (FQ Hf (Hx Hf)) as (QA & QB & QC & QD).
      pose proof (BRelT_xa _ _ _ _ HB) as HX. unfold isXAddr4, isXAddr1.
      refine (conj (HX _ QA A) (conj (HX _ QB B) (conj (HX _ QC C) (HX _ QD D)))).
    - rewrite <- (BRelT_mem _ _ _ _ HB).
      destruct (Memory.load_bytes n (getMem b1) a) as [v|].
      + exists b1. exact (conj H HB).
      + unfold MinimalMMIO.nonmem_load in *. destruct H as (A & B & (v0 & Hv0) & D).
        refine (conj A (conj B (conj (ex_intro _ v0 _) _))).
        * destruct HB as (_ & _ & _ & _ & _ & (d & E6 & E7)). rewrite E7. rewrite E6 in Hv0.
          exact (Hlogind _ _ _ _ _ Hv0).
        * intros v Hv. exists (withLogItem (mmioLoadEvent a v) b1).
          refine (conj (D v _) (BRelT_withLog _ _ _ _ _ HB)).
          destruct HB as (_ & _ & _ & _ & _ & (d & E6 & E7)). rewrite E6. rewrite E7 in Hv.
          exact (Hlogind _ _ _ _ _ Hv).
  Qed.

  Lemma store_relT L1 L2 n ctxid (a: word) v b1 b2 (PF: RiscvMachine -> Prop) :
    BRelT L1 L2 b1 b2 ->
    MinimalMMIO.store n ctxid a v b1 PF ->
    MinimalMMIO.store n ctxid a v b2 (fun b' => exists b1', PF b1' /\ BRelT L1 L2 b1' b').
  Proof.
    intros HB H. unfold MinimalMMIO.store in *. rewrite <- (BRelT_mem _ _ _ _ HB).
    destruct (Memory.store_bytes n (getMem b1) a v) as [m|].
    - eexists. split; [exact H|]. apply BRelT_xm. exact HB.
    - unfold MinimalMMIO.nonmem_store in *. destruct H as (A & B & C).
      refine (conj A (conj B _)). eexists. split; [exact C|]. apply BRelT_xl. exact HB.
  Qed.

  Lemma ia_relT L1 L2 p b1 b2 PF PA :
    BRelT L1 L2 b1 b2 -> FQp (getXAddrs b1) p ->
    MinimalMMIO.interpret_action p b1 PF PA ->
    MinimalMMIO.interpret_action p b2 (fun r b' => exists b1', PF r b1' /\ BRelT L1 L2 b1' b')
                                      (fun b' => exists b1', PA b1' /\ BRelT L1 L2 b1' b').
  Proof.
    intros HB FQ H.
    pose proof (BRelT_regs _ _ _ _ HB) as ER. pose proof (BRelT_pc _ _ _ _ HB) as EP.
    destruct p; cbn [MinimalMMIO.interpret_action FQp] in *; try contradiction.
    all: first
      [ exact (load_relT _ _ 1 _ _ _ _ _ FQ HB H) | exact (load_relT _ _ 2 _ _ _ _ _ FQ HB H)
      | exact (load_relT _ _ 4 _ _ _ _ _ FQ HB H) | exact (load_relT _ _ 8 _ _ _ _ _ FQ HB H)
      | exact (store_relT _ _ 1 _ _ _ _ _ _ HB H) | exact (store_relT _ _ 2 _ _ _ _ _ _ HB H)
      | exact (store_relT _ _ 4 _ _ _ _ _ _ HB H) | exact (store_relT _ _ 8 _ _ _ _ _ _ HB H)
      | (rewrite <- (ER _); exists b1; exact (conj H HB))
      | (eexists; split; [exact H|]; apply BRelT_setReg; exact HB)
      | (rewrite <- EP; exists b1; exact (conj H HB))
      | (rewrite <- EP; eexists; split; [exact H|]; apply BRelT_withNextPc; exact HB)
      | (eexists; split; [exact H|]; first [ apply BRelT_withNextPc | apply BRelT_updatePc | apply BRelT_withLeak ]; exact HB) ].
  Qed.


  Lemma CsrRel_pf md pc1 pc2 addr cause c1 c2 : pc1 = pc2 -> CsrRel c1 c2 ->
    CsrRel (pmp_fault_final md pc1 addr cause c1) (pmp_fault_final md pc2 addr cause c2).
  Proof. intros <- H. apply CsrRel_pmp_fault_final. exact H. Qed.
  Definition readable (f: CSRField) : Prop :=
    match f with MScratch | MEPC | MTVal | MCauseCode | MCauseInterrupt | MPIE | MPP | MTIE | MSIE => False | _ => True end.

  Definition okRc (p: riscv_primitive) : Prop :=
    match p with
    | SetCSRField _ _ | SetPrivMode _ | EndCycleEarly _ => False
    | GetCSRField f => readable f
    | LoadByte c _ | LoadHalf c _ | LoadWord c _ | LoadDouble c _ => match c with Fetch => False | _ => True end
    | _ => True
    end.

  (** Hors du fetch de [run1_rel], aucun chargement n'a la source [Fetch] : l'inclusion [XSubP] suffit. *)
  Lemma FQp_of_okRc xa p : okRc p -> FQp xa p.
  Proof.
    destruct p; cbn [okRc FQp]; intros H; try exact I.
    all: intros Hc; subst; cbn in H; contradiction.
  Qed.

  Definition PRelC L1 L2 (p1 p2: PrivMachine) : Prop :=
    BRelT L1 L2 (pbase p1) (pbase p2) /\ pmode p1 = pmode p2 /\ CsrRel (pcsrs p1) (pcsrs p2) /\ (pmode p1 = Machine -> CsrRelM (pcsrs p1) (pcsrs p2)).

  Lemma gate_rel c1 c2 src at_ a n :
    CsrRel c1 c2 -> pmp_gate src c1 User at_ a n = pmp_gate src c2 User at_ a n.
  Proof.
    intros (H & _ & _). unfold erase in H. destruct c1, c2. cbn in H. injection H as. subst.
    cbv [pmp_gate]. destruct src; reflexivity.
  Qed.

  Lemma get_rel c1 c2 f : CsrRel c1 c2 -> readable f -> regs_get c1 f = regs_get c2 f.
  Proof.
    intros (H & _ & _) Hr. unfold erase in H. destruct c1, c2. cbn in H. injection H as. subst.
    destruct f; cbn [readable] in Hr; try contradiction; reflexivity.
  Qed.

  Lemma pmp_fault_rel L1 L2 b1 b2 c1 c2 at_ a :
    BRelT L1 L2 b1 b2 -> CsrRel c1 c2 ->
    PRelC L1 L2 (pmp_fault (mkPrivMachine b1 c1 User) at_ a) (pmp_fault (mkPrivMachine b2 c2 User) at_ a).
  Proof.
    intros HB H. pose proof (proj1 H) as H0. unfold erase in H0. destruct c1, c2. cbn in H0. injection H0 as. subst.
    cbv [pmp_fault PRelC]. cbn [pbase pcsrs pmode r_mtvb]. rewrite <- (BRelT_pc _ _ _ _ HB).
    refine (conj _ (conj eq_refl (conj _ _))).
    - apply BRelT_updatePc. apply BRelT_withNextPc. exact HB.
    - apply CsrRel_pmp_fault_final. exact H.
    - intros _. apply CsrRelM_pmp_fault_final. exact H.
  Qed.

  Lemma interpret_priv_rel L1 L2 a (s1 s2: PrivMachine) PF PA :
    okRc a -> pmode s1 = User -> PRelC L1 L2 s1 s2 -> interpret_priv a s1 PF PA ->
    interpret_priv a s2 (fun r t2 => exists t1, PF r t1 /\ PRelC L1 L2 t1 t2 /\ pmode t1 = User) (fun t2 => exists t1, PA t1 /\ PRelC L1 L2 t1 t2).
  Proof.
    intros Hok Hu (Hb & Hm & Hc & _) H.
    destruct s1 as [b1 c1 m1], s2 as [b2 c2 m2]. cbn [pbase pcsrs pmode] in *. subst m2 m1.
    assert (HP : PRelC L1 L2 (mkPrivMachine b1 c1 User) (mkPrivMachine b2 c2 User)) by exact (conj Hb (conj eq_refl (conj Hc (vmu _ _ _ eq_refl)))).
    pose proof Hok as Hok0.
    destruct a; cbn [interpret_priv okRc pcsrs pmode pbase] in H, Hok |- *; try contradiction.
    all: try (rewrite <- (get_rel c1 c2 _ Hc Hok);
              destruct (regs_get c1 _); [ exists (mkPrivMachine b1 c1 User); exact (conj H (conj HP eq_refl)) | exact H ]).
    all: try (exists (mkPrivMachine b1 c1 User); exact (conj H (conj HP eq_refl))).
    all: try (revert H; match goal with |- _ -> (if ?c then _ else _) => idtac end;
              rewrite <- (gate_rel c1 c2 _ _ _ _ Hc);
              destruct (pmp_gate _ c1 User _ _ _) eqn:Eg; intro H;
              [ (pose proof (ia_relT L1 L2 _ _ _ _ _ Hb (FQp_of_okRc _ _ Hok0) H) as H1;
                 eapply interpret_action_weaken_post; [ | | exact H1 ];
                 [ intros r b' (b1' & Hp & Hb'); exists (withBase b1' (mkPrivMachine b1 c1 User)); exact (conj Hp (conj (conj Hb' (conj eq_refl (conj Hc (vmu _ _ _ eq_refl)))) eq_refl))
                 | intros b' (b1' & Hp & Hb'); exists (withBase b1' (mkPrivMachine b1 c1 User)); exact (conj Hp (conj Hb' (conj eq_refl (conj Hc (vmu _ _ _ eq_refl))))) ])
              | (eexists; refine (conj H _); exact (pmp_fault_rel _ _ _ _ _ _ _ _ Hb Hc)) ]).
    all: try (pose proof (ia_relT L1 L2 _ _ _ _ _ Hb (FQp_of_okRc _ _ Hok0) H) as H1;
              eapply interpret_action_weaken_post; [ | | exact H1 ];
              [ intros r b' (b1' & Hp & Hb'); exists (withBase b1' (mkPrivMachine b1 c1 User)); exact (conj Hp (conj (conj Hb' (conj eq_refl (conj Hc (vmu _ _ _ eq_refl)))) eq_refl))
              | intros b' (b1' & Hp & Hb'); exists (withBase b1' (mkPrivMachine b1 c1 User)); exact (conj Hp (conj Hb' (conj eq_refl (conj Hc (vmu _ _ _ eq_refl))))) ]).
  Qed.

  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Definition RelS L1 L2 (s1 s2: MPrivMachine) : Prop :=
    BRelT L1 L2 (getMachine (mpbase s1)) (getMachine (mpbase s2)) /\ mpmode s1 = mpmode s2 /\ CsrRel (mpcsrs s1) (mpcsrs s2) /\ (mpmode s1 = Machine -> CsrRelM (mpcsrs s1) (mpcsrs s2)).

  Definition TrapOnlyR {A} L1 L2 (m: M A) : Prop :=
    forall s1 s2 (PF: A -> MPrivMachine -> Prop) PA, RelS L1 L2 s1 s2 -> mcomp_sat_priv m s1 PF PA ->
      mcomp_sat_priv m s2 (fun _ _ => False) (fun t2 => exists t1, PA t1 /\ RelS L1 L2 t1 t2).

  Lemma TrapOnlyR_raiseI {A} L1 L2 (x y z: word) : TrapOnlyR L1 L2 (raiseExceptionWithInfo x y z : M A).
  Proof.
    intros [ [m mc] c1 md] [ [m2 mc2] c2 md2] PF PA (Hb & Hm & Hc & _) H.
    cbn [mpbase getMachine getMetrics mpcsrs mpmode] in Hb, Hm, Hc.
    subst md2.
    pose proof (elim_raise_regs x y z m mc c1 md PF PA H) as [Htr Hpa].
    cbv [raiseExceptionWithInfo].
    rewrite sat_bind, sat_getPC. cbn beta.
    rewrite sat_bind, sat_get_mtvb.
    rewrite sat_bind, sat_set_mtval.
    rewrite sat_bind, sat_set_mpp.
    rewrite sat_bind, sat_set_mpie.
    rewrite sat_bind, sat_set_mepc.
    rewrite sat_bind, sat_set_mcc.
    rewrite sat_bind, sat_setPC.
    rewrite sat_trap.
    pose proof (proj1 Hc) as Hc0. unfold erase in Hc0. destruct c1, c2. cbn in Hc0. injection Hc0 as. subst.
    rewrite <- (BRelT_pc _ _ _ _ Hb).
    refine (conj Htr _).
    eexists. refine (conj Hpa _).
    cbn [mpbase mpcsrs mpmode]. refine (conj _ (conj eq_refl (conj _ _))).
    - cbn [getMachine]. apply BRelT_updatePc. apply BRelT_withNextPc. exact Hb.
    - cbn [mpcsrs]. apply CsrRel_trap_final. apply CsrRel_raise_regs. exact Hc.
    - intros _. cbn [mpcsrs]. apply CsrRelM_raise. exact Hc.
  Qed.

  Lemma TrapOnlyR_bind {A B} L1 L2 (m: M A) (f: A -> M B) : TrapOnlyR L1 L2 m -> TrapOnlyR L1 L2 (free.bind m f).
  Proof.
    intros Hm s1 s2 PF PA HR H. apply sat_bindM in H. apply sat_bindM.
    pose proof (Hm s1 s2 _ PA HR H) as H1.
    exact (sat_weakenM _ _ _ _ _ (fun r s' (F: False) => match F with end) H1).
  Qed.

  Fixpoint NoFUR {A} L1 L2 (m: M A) : Prop :=
    match m with
    | free.act a k => (okRc (snd a) /\ forall r, NoFUR L1 L2 (k r)) \/ TrapOnlyR L1 L2 (free.act a k)
    | free.ret _ => True
    end.

  Definition PresR {A} L1 L2 (m: M A) : Prop :=
    forall s1 s2 (PF: A -> MPrivMachine -> Prop) PA, mpmode s1 = User -> RelS L1 L2 s1 s2 ->
      mcomp_sat_priv m s1 PF PA ->
      mcomp_sat_priv m s2 (fun r t2 => exists t1, PF r t1 /\ RelS L1 L2 t1 t2 /\ mpmode t1 = User)
                          (fun t2 => exists t1, PA t1 /\ RelS L1 L2 t1 t2).

  Lemma sat_rel {A} L1 L2 (m: M A) : NoFUR L1 L2 m -> PresR L1 L2 m.
  Proof.
    induction m as [a k IH | x]; intros Hn s1 s2 PF PA Hu HR H.
    - cbn [NoFUR] in Hn. destruct Hn as [[Ha Hk] | Hab].
      + cbv [mcomp_sat_priv free.interpret] in H |- *.
        cbn [free.interpret_fix free.interpret_body] in H |- *.
        cbv [interp_action_priv] in H |- *.
        destruct HR as (Hb & Hm & Hc & HMc).
        assert (HP : PRelC L1 L2 (mkPrivMachine (getMachine (mpbase s1)) (mpcsrs s1) (mpmode s1))
                           (mkPrivMachine (getMachine (mpbase s2)) (mpcsrs s2) (mpmode s2))).
        { exact (conj Hb (conj Hm (conj Hc (vmu _ _ _ Hu)))). }
        pose proof (interpret_priv_rel L1 L2 (snd a) (mkPrivMachine (getMachine (mpbase s1)) (mpcsrs s1) (mpmode s1))
                      (mkPrivMachine (getMachine (mpbase s2)) (mpcsrs s2) (mpmode s2)) _ _ Ha Hu HP H) as H2.
        eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact H2 ].
        * intros r p2 (p1 & Hp1 & Hrel & Hmo).
          assert (HR' : RelS L1 L2 (rewrap a s1 p1) (rewrap a s2 p2)).
          { destruct Hrel as (R1 & R2 & R3 & R4). cbv [rewrap RelS]. cbn [mpbase mpcsrs mpmode getMachine getMetrics].
            refine (conj R1 (conj R2 (conj R3 R4))). }
          exact (IH r (Hk r) (rewrap a s1 p1) (rewrap a s2 p2) PF PA Hmo HR' Hp1).
        * intros p2 (p1 & Hp1 & Hrel).
          exists (rewrap a s1 p1). refine (conj Hp1 _).
          destruct Hrel as (R1 & R2 & R3 & R4). cbv [rewrap RelS]. cbn [mpbase mpcsrs mpmode getMachine getMetrics].
          refine (conj R1 (conj R2 (conj R3 R4))).
      + pose proof (Hab s1 s2 PF PA HR H) as H2.
        exact (sat_weakenM _ _ _ _ _ (fun r s' (F: False) => match F with end) H2).
    - exists s1. exact (conj H (conj HR Hu)).
  Qed.

  Lemma PresR_bind {A B} L1 L2 (m: M A) (f: A -> M B) : PresR L1 L2 m -> (forall x, PresR L1 L2 (f x)) -> PresR L1 L2 (free.bind m f).
  Proof.
    intros Hm Hf s1 s2 PF PA Hu HR H. apply sat_bindM in H. apply sat_bindM.
    pose proof (Hm s1 s2 _ PA Hu HR H) as H1.
    eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact H1 ].
    - intros x t2 (t1 & Hx & HR1 & Hu1). exact (Hf x t1 t2 PF PA Hu1 HR1 Hx).
    - intros t Ht. exact Ht.
  Qed.
  Lemma PresR_Bind {A B} L1 L2 (m: M A) (f: A -> M B) : PresR L1 L2 m -> (forall x, PresR L1 L2 (f x)) -> PresR L1 L2 (Bind m f).
  Proof. exact (PresR_bind L1 L2 m f). Qed.

  Lemma PresR_NoFUR {A} L1 L2 (m: M A) : NoFUR L1 L2 m -> PresR L1 L2 m. Proof. exact (sat_rel L1 L2 m). Qed.

  Lemma NoFUR_of_TrapOnly {A} L1 L2 (m: M A) : TrapOnlyR L1 L2 m -> NoFUR L1 L2 m.
  Proof. destruct m; cbn [NoFUR]; [intros H; right; exact H | intros; exact I]. Qed.
  Lemma NoFUR_bind {A B} L1 L2 (m: M A) (f: A -> M B) : NoFUR L1 L2 m -> (forall x, NoFUR L1 L2 (f x)) -> NoFUR L1 L2 (free.bind m f).
  Proof.
    induction m as [a k IH | x]; intros Hm Hf; cbn [free.bind NoFUR] in *.
    - destruct Hm as [[Ha Hk] | Hab].
      + left. split; [exact Ha|]. intros r. exact (IH r (Hk r) Hf).
      + right. exact (TrapOnlyR_bind L1 L2 (free.act a k) f Hab).
    - exact (Hf x).
  Qed.
  Lemma NoFUR_Bind {A B} L1 L2 (m: M A) (f: A -> M B) : NoFUR L1 L2 m -> (forall x, NoFUR L1 L2 (f x)) -> NoFUR L1 L2 (Bind m f).
  Proof. exact (NoFUR_bind L1 L2 m f). Qed.
  Lemma NoFUR_if {A} L1 L2 (b: bool) (x y: M A) : NoFUR L1 L2 x -> NoFUR L1 L2 y -> NoFUR L1 L2 (if b then x else y).
  Proof. destruct b; auto. Qed.

  Ltac leftmost_raiseR X := lazymatch X with
    | free.bind ?m _ => leftmost_raiseR m
    | Bind ?m _ => leftmost_raiseR m
    | raiseException _ _ => idtac
    | raiseExceptionWithInfo _ _ _ => idtac
    end.
  Ltac trapsR := lazymatch goal with
    | |- TrapOnlyR _ _ (free.bind _ _) => apply TrapOnlyR_bind; trapsR
    | |- TrapOnlyR _ _ (Bind _ _) => apply TrapOnlyR_bind; trapsR
    | |- TrapOnlyR _ _ (raiseException _ _) => exact (TrapOnlyR_raiseI _ _ _ _ _)
    | |- TrapOnlyR _ _ (raiseExceptionWithInfo _ _ _) => exact (TrapOnlyR_raiseI _ _ _ _ _)
    end.
  Ltac raiseR := lazymatch goal with
    | |- NoFUR _ _ ?X => leftmost_raiseR X; apply NoFUR_of_TrapOnly; trapsR
    end.
  Ltac noFUR := repeat (first [ exact I | raiseR
                            | progress cbn [NoFUR okRc readable fst snd free.bind] | progress cbv [Return Bind free.Monad_free]
                            | (left; split; [exact I|]) | intro | apply NoFUR_if | destruct_one_match ]).
  Ltac unfold_primsR := cbv [Bind Return free.Monad_free when translate DefaultRiscvState
      getRegister setRegister loadByte loadHalf loadWord loadDouble storeByte storeHalf storeWord storeDouble getPC setPC
      getCSRField setCSRField getPrivMode setPrivMode endCycleEarly endCycleNormal makeReservation clearReservation
      checkReservation MetricMaterialize fence getXLEN]; cbn [free.bind].

  Lemma NoFUR_execute L1 L2 (i: Instruction) : ctor32 i -> ~ MstU i -> NoFUR L1 L2 (Execute.execute i : M unit).
  Proof.
    intros Hc Hm. destruct i as [i|i|i|i|i|i|i|i|ci|i]; cbn [ctor32] in Hc; try contradiction Hc; cbn [Execute.execute].
    all: try solve [ destruct i; cbn [ExecuteI.execute ExecuteM.execute]; unfold_primsR; noFUR ].
    all: try solve [ raiseR ].
    all: try solve [ unfold_primsR; noFUR ].
    destruct ci; cbn [MstU] in Hm; try (exfalso; apply Hm; exact I); cbn [ExecuteCSR.execute]; unfold_primsR; noFUR.
  Qed.

  Lemma NoFUR_leakage L1 L2 (i: Instruction) : NoFUR L1 L2 (leakage_of_instr getRegister i : M _).
  Proof.
    cbv [leakage_of_instr instr_leakage]. apply NoFUR_Bind; [ | intros; exact I ].
    destruct i as [i|i|i|i|i|i|i|i|ci|i]; try exact I; apply NoFUR_Bind; try (intros; exact I);
      destruct i; cbv [leakage_of_instr_I leakage_of_instr_M leakage_of_instr_I64 leakage_of_instr_M64];
      unfold_primsR; noFUR.
  Qed.

  Lemma presR_perm L1 L2 w c (k: unit -> M unit) : perm_trap User w c = true ->
    PresR L1 L2 (Bind (ExecuteCSR.checkPermissions w c) k).
  Proof.
    intros Hp s1 s2 PF PA Hu HR H.
    pose proof HR as HR0. destruct HR as (Hb & Hm & Hc & _).
    destruct s1 as [ [m mc] c1 md], s2 as [ [m2 mc2] c2 md2]. cbn [mpmode mpcsrs mpbase getMachine getMetrics] in Hu, Hb, Hm, Hc.
    subst md2 md.
    cbv [ExecuteCSR.checkPermissions] in H |- *. cbv zeta in H |- *.
    rewrite sat_bind, sat_bind, sat_getPrivMode in H |- *. cbn [mpmode] in H |- *. cbn beta in H |- *.
    unfold perm_trap in Hp. rewrite Hp in H |- *. cbv [when] in H |- *.
    pose proof (TrapOnlyR_raiseI (A := unit) L1 L2 (ZToReg 0) (ZToReg 2) (ZToReg 0) _ _ _ PA HR0 H) as H2.
    exact (sat_weakenM _ _ _ _ _ (fun r s' (F: False) => match F with end) H2).
  Qed.

  Lemma presR_mret L1 L2 : PresR L1 L2 (Execute.execute (CSRInstruction Mret) : M unit).
  Proof.
    intros s1 s2 PF PA Hu HR H.
    pose proof HR as HR0. destruct HR as (Hb & Hm & Hc & _).
    destruct s1 as [ [m mc] c1 md], s2 as [ [m2 mc2] c2 md2]. cbn [mpmode mpcsrs mpbase getMachine getMetrics] in Hu, Hb, Hm, Hc.
    subst md2 md.
    cbv [Execute.execute ExecuteCSR.execute] in H |- *.
    rewrite sat_bind, sat_getPrivMode in H |- *. cbn [mpmode] in H |- *. cbn beta in H |- *.
    rewrite sat_bind in H |- *. cbv [when] in H |- *. cbn [PrivMode_ltb encodePrivMode Z.ltb Z.compare] in H |- *.
    pose proof (TrapOnlyR_raiseI (A := unit) L1 L2 (ZToReg 0) (ZToReg 2) (ZToReg 0) _ _ _ PA HR0 H) as H2.
    exact (sat_weakenM _ _ _ _ _ (fun r s' (F: False) => match F with end) H2).
  Qed.

  Lemma PresR_exec L1 L2 (i: Instruction) : ctor32 i ->
    (MstU i -> exists ci, i = CSRInstruction ci /\ 0 <= csr_addr_of ci < 4096) ->
    PresR L1 L2 (Execute.execute i : M unit).
  Proof.
    intros Hct Hr. destruct i as [i|i|i|i|i|i|i|i|ci|i]; cbn [ctor32] in Hct; try contradiction Hct;
      try (match goal with |- PresR _ _ (Execute.execute ?j) => exact (PresR_NoFUR L1 L2 _ (NoFUR_execute L1 L2 j Hct (fun H => H))) end).
    destruct ci; try (match goal with |- PresR _ _ (Execute.execute ?j) => exact (PresR_NoFUR L1 L2 _ (NoFUR_execute L1 L2 j Hct (fun H => H))) end).
    all: try exact (presR_mret L1 L2).
    all: destruct (Hr I) as (ci & E & Hc); injection E as <-; cbn [csr_addr_of] in Hc;
      cbn [Execute.execute ExecuteCSR.execute]; apply presR_perm; apply (perm_user (Hw := Hw)); exact Hc.
  Qed.

  Lemma PresR_rest L1 L2 (v: bits (8 * Z.of_nat 4)) :
    PresR L1 L2 (leakage_event <- leakage_of_instr getRegister (decode RV32IM (Zmod.unsigned v));
           leakEvent leakage_event;; execute (decode RV32IM (Zmod.unsigned v));; endCycleNormal : M unit).
  Proof.
    apply PresR_Bind; [apply PresR_NoFUR, NoFUR_leakage | intros le].
    apply PresR_Bind; [ | intros _ ].
    { apply PresR_NoFUR. cbv [leakEvent MetricMaterializeWithLeakage]. cbn [NoFUR fst snd okRc]. left. split; [exact I | intros; exact I]. }
    apply PresR_Bind; [ exact (PresR_exec L1 L2 _ (ctor32_decode _) (csr_range_dec (width := width) _)) | intros _ ].
    apply PresR_NoFUR. cbv [endCycleNormal MetricMaterialize]. cbn [NoFUR fst snd okRc]. left. split; [exact I | intros; exact I].
  Qed.

  (** Les octets exécutables accessibles (PMP des CSR [c]) sont des octets de programme. *)
  Definition XAccProg (c: PrivRegs) (xa: list word) : Prop := forall x, Acc c x -> List.In x xa -> XProgG x.

  Lemma inwin_self (a: word) : inwin a a 4.
  Proof. unfold inwin. rewrite Zmod.sub_same. rewrite Zmod.unsigned_0. lia. Qed.

  Lemma XAccProg_FQ c xa (a: word) : XAccProg c xa -> pmp_gate Fetch c User Instr (regToZ_unsigned a) 4 = true ->
    isXAddr4 a xa -> XProg4 a.
  Proof.
    intros HX Hg (A & B & C & D). cbv [pmp_gate] in Hg.
    assert (Hac : forall x, inwin a x 4 -> Acc c x).
    { intros x Hx. exists Instr, a, 4%nat. exact (conj (or_intror (or_intror eq_refl)) (conj Hg Hx)). }
    refine (conj (HX a (Hac a (inwin_self a)) A) (conj (HX _ (Hac _ _) B) (conj (HX _ (Hac _ _) C) (HX _ (Hac _ _) D)))).
    - exact (footprint_inwin (Hw := Hw) a _ 4 1 ltac:(lia) ltac:(lia) eq_refl).
    - exact (footprint_inwin (Hw := Hw) a _ 4 2 ltac:(lia) ltac:(lia) eq_refl).
    - exact (footprint_inwin (Hw := Hw) a _ 4 3 ltac:(lia) ltac:(lia) eq_refl).
  Qed.

  Theorem run1_rel L1 L2 (s1 s2: MPrivMachine) PF PA :
    mpmode s1 = User -> XAccProg (mpcsrs s1) (getXAddrs (getMachine (mpbase s1))) -> RelS L1 L2 s1 s2 -> mcomp_sat_priv (run1 RV32IM : M unit) s1 PF PA ->
    mcomp_sat_priv (run1 RV32IM : M unit) s2 (fun r t2 => exists t1, PF r t1 /\ RelS L1 L2 t1 t2 /\ mpmode t1 = User)
                                            (fun t2 => exists t1, PA t1 /\ RelS L1 L2 t1 t2).
  Proof.
    intros Hu XA HR H. destruct HR as (Hb & Hm & Hc & _).
    destruct s1 as [ [ [regs pc npc mem xa lg tr] mc] c1 md], s2 as [ [m2 mc2] c2 md2].
    cbn [mpbase mpmode mpcsrs getMachine getMetrics getXAddrs] in Hu, Hb, Hm, Hc, XA. subst md2 md.
    pose proof (BRelT_pc _ _ _ _ Hb) as Epc. cbn [getPc] in Epc.
    cbv [run1] in H |- *.
    cbv [Bind free.Monad_free getPC leakEvent loadWord MetricMaterialize MetricMaterializeWithLeakage RVP] in H |- *.
    cbn [free.bind] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv interpret_action snd pbase] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv interpret_action snd pbase] in H |- *.
    cbv [Machine.loadWord MetricMaterialize] in H |- *. cbn [free.bind getPc getMachine mpbase] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv snd pbase pcsrs pmode] in H |- *.
    cbn [mpcsrs mpmode rewrap withBase pcsrs pmode] in H |- *.
    cbn [mpbase rewrap withBase pbase getMachine getMetrics mpcsrs mpmode pcsrs pmode] in H |- *.
    rewrite <- Epc.
    pose proof (BRelT_withLeak L1 L2 _ _ (Some (fetchInstr pc)) Hb) as Hb2.
    rewrite <- (gate_rel c1 c2 Fetch _ _ _ Hc).
    revert H. destruct (pmp_gate _ c1 User _ _ _) eqn:Eg; intro H.
    - assert (FQf : FQp xa (LoadWord Fetch pc)) by (cbn [FQp]; intros _; exact (XAccProg_FQ c1 xa pc XA Eg)).
      pose proof (ia_relT L1 L2 _ _ _ _ _ Hb2 FQf H) as H1.
      eapply interpret_action_anyA; [exact I|].
      eapply interpret_action_weaken_post; [ | | exact H1 ].
      + intros v b' (b1' & Hv & HBb).
        pose proof (PresR_rest L1 L2 v) as HRest.
        refine (HRest _ _ _ _ _ _ Hv); [ reflexivity | exact (conj HBb (conj eq_refl (conj Hc (vmu _ _ _ eq_refl)))) ].
      + intros b' _. exact I.
    - eexists. refine (conj H _).
      pose proof (proj1 Hc) as H0. unfold erase in H0. destruct c1, c2. cbn in H0. injection H0 as. subst.
      cbv [RelS]. cbn [mpbase mpcsrs mpmode getMachine].
      refine (conj _ (conj eq_refl (conj _ _))).
      + apply BRelT_updatePc. apply BRelT_withNextPc. exact Hb2.
      + cbn [mpcsrs rewrap pcsrs pbase mpbase getMachine]. eapply CsrRel_pf; [ | exact Hc ]. destruct m2; cbn; reflexivity.
      + intros _. cbn [mpcsrs rewrap pcsrs pbase mpbase getMachine]. eapply CsrRelM_pf; [ | exact Hc ]. destruct m2; cbn; reflexivity.
  Qed.

  (** Invariant de [ut_rel] : en mode U, les octets exécutables accessibles (PMP de l'état) sont des octets de
      programme.  Les CSR sont constants le long d'une phase (pas sans trap : [KUserPC.run1_upc], [PC K]) et
      les adresses exécutables ne font que diminuer ([BC]). *)
  Definition XInv (s: MPrivMachine) : Prop :=
    mpmode s = User -> XAccProg (mpcsrs s) (getXAddrs (getMachine (mpbase s))).

  Lemma HprotC_triv C : KUserPC.HprotC (fun _ => False) C.
  Proof. intros p _ _. destruct p; cbn [okp]; try exact I; intros x Hx; destruct Hx. Qed.

  Lemma XInv_PC s t : XInv s -> mpmode s = User -> PC (fun _ => False) s t -> XInv t.
  Proof.
    intros HI Hu (BCt & Hcs & Hm) Hmt. unfold XAccProg. rewrite Hcs. intros x Hx Hin.
    destruct BCt as (_ & _ & H3 & _ & _).
    exact (HI Hu x Hx (H3 x Hin)).
  Qed.

  (** Transport d'une phase utilisateur entière. *)
  Lemma ut_rel L1 L2 s1 P : UT s1 P -> XInv s1 -> forall s2, RelS L1 L2 s1 s2 ->
    UT s2 (fun t2 => exists t1, P t1 /\ RelS L1 L2 t1 t2).
  Proof.
    unfold UT. induction 1 as [s1 P HP | s1 P mid Hs Hmid IH]; intros HI s2 HR.
    - apply runsToNonDet.runsToDone. exists s1. exact (conj HP HR).
    - refine (runsToNonDet.runsToStep UStep s2 _ (fun t2 => exists t1, mid t1 /\ XInv t1 /\ RelS L1 L2 t1 t2) _ _).
      + destruct Hs as [Hu Hsat]. split.
        * rewrite <- (proj1 (proj2 HR)). exact Hu.
        * pose proof (KUserPC.run1_upc (Hw := Hw) (fun _ => False) (mpcsrs s1) s1 (fun _ => mid) mid (HprotC_triv _)
                        (conj Hu eq_refl) Hsat) as H0.
          pose proof (run1_rel L1 L2 s1 s2 _ _ Hu (HI Hu) HR H0) as H1.
          eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact H1 ].
          -- intros v s' (t1 & (Hm & Hpc) & HR1 & _). exists t1. exact (conj Hm (conj (XInv_PC s1 t1 HI Hu Hpc) HR1)).
          -- intros s' (t1 & (Hm & Hmach & _) & HR1). exists t1. refine (conj Hm (conj _ HR1)).
             intros Hc. rewrite Hmach in Hc. discriminate Hc.
      + intros s2' (t1 & Hm1 & HIt & HR1). exact (IH t1 Hm1 HIt s2' HR1).
  Qed.
  End URL.
End ALL.
End C.

Print Assumptions C.ut_rel.
Print Assumptions C.run1_rel.
