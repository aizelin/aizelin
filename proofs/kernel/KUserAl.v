(** * Interruptions, phase 2, lot L2 : alignement du pc dans la phase utilisateur.

    [run1_al] : un pas [run1] du mode U, parti d un état dont [nextPc] est aligné sur 4, finit (pour toutes ses
    issues normales) dans un état dont le [pc] est aligné sur 4.  Même méthode que [KUserPC] ([PC K]) : les primitives
    ne touchent [nextPc] que par [SetPC], dont l argument est aligné par le test [remu newPC 4] des sauts
    ([remu4_aligned]), et par [EndCycleNormal] ([pc := nextPc]) ; [mret], les instructions CSR et les traps passent
    par le mode U ([UInv]).  [NAm] : [nextPc] aligné ; [AlPc] : [pc] aligné. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Tactics.Tactics.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth.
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
  processor.Transfer processor.KernelUT processor.KernelMie processor.KernelMieRun processor.KernelPhase processor.KernelUserCsr processor.KernelUserNI.
Require Import KUserPC.
Import ListNotations.

Local Open Scope Z_scope.

Section UAL.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  Definition NAb (b: RiscvMachine) : Prop := Zmod.unsigned (RiscvMachine.getNextPc b) mod 4 = 0.
  Definition NAp (p: PrivMachine) : Prop := NAb (pbase p).
  Definition NAm (s: MPrivMachine) : Prop := NAb (getMachine (mpbase s)).
  Definition AlPc (s: MPrivMachine) : Prop := Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase s))) mod 4 = 0.

  (** Primitives admises : ni écriture de CSR ni changement de mode, [SetPC] vers une adresse alignée, pas de
      [EndCycleNormal] (traité à part, [FinA_end]). *)
  Definition okAl (p: riscv_primitive) : Prop :=
    match p with
    | SetPC v => Zmod.unsigned v mod 4 = 0
    | SetCSRField _ _ | SetPrivMode _ | StartCycle | EndCycleNormal => False
    | _ => True
    end.

  Lemma okAl_okU p : okAl p -> okU p.
  Proof. destruct p; cbn [okAl okU]; try contradiction; intros; exact I. Qed.

  (** Le test de saut des instructions [jal], [jalr] et des branchements. *)
  Lemma remu4_aligned (x: word) :
    negb (reg_eqb (remu x (ZToReg 4)) (ZToReg 0)) = false -> Zmod.unsigned x mod 4 = 0.
  Proof.
    intros H. apply Bool.negb_false_iff in H.
    cbn [reg_eqb remu ZToReg MachineWidth_XLEN] in H.
    apply Zmod.eqb_eq in H.
    apply (f_equal Zmod.unsigned) in H.
    rewrite Zmod.unsigned_umod, !Zmod.unsigned_of_Z in H.
    assert (E4 : 4 mod 2 ^ width = 4) by (rewrite Hw; reflexivity).
    assert (E0 : 0 mod 2 ^ width = 0) by (rewrite Hw; reflexivity).
    rewrite E4, E0 in H. exact H.
  Qed.

  (** ** Une primitive conserve l alignement de [nextPc] *)
  Lemma store_NA n s a v (mach: RiscvMachine) Q :
    NAb mach -> MinimalMMIO.store n s a v mach Q -> MinimalMMIO.store n s a v mach (fun m => Q m /\ NAb m).
  Proof.
    intros HN H. unfold MinimalMMIO.store in *.
    destruct (Memory.store_bytes n mach.(getMem) a v) as [m'|] eqn:E.
    - destruct mach as [regs pc npc mem xa lg tr]. exact (conj H HN).
    - unfold MinimalMMIO.nonmem_store in *. destruct H as (A & B & C).
      refine (conj A (conj B (conj C _))).
      destruct mach as [regs pc npc mem xa lg tr]. exact HN.
  Qed.

  Lemma nonmem_load_NA n s a (mach: RiscvMachine) (P: bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
    NAb mach -> MinimalMMIO.nonmem_load n s a mach P ->
    MinimalMMIO.nonmem_load n s a mach (fun v m => P v m /\ NAb m).
  Proof.
    intros HN (A & B & C & D). refine (conj A (conj B (conj C _))). intros v Hv.
    refine (conj (D v Hv) _). destruct mach as [regs pc npc mem xa lg tr]. exact HN.
  Qed.

  Lemma load_NA n s a (mach: RiscvMachine) (P: bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
    NAb mach ->
    ((s = Fetch -> isXAddr4 a mach.(getXAddrs)) /\ match Memory.load_bytes n mach.(getMem) a with
     | Some v => P v mach | None => MinimalMMIO.nonmem_load n s a mach P end) ->
    ((s = Fetch -> isXAddr4 a mach.(getXAddrs)) /\ match Memory.load_bytes n mach.(getMem) a with
     | Some v => P v mach /\ NAb mach | None => MinimalMMIO.nonmem_load n s a mach (fun v m => P v m /\ NAb m) end).
  Proof.
    intros HN [F M]. split; [exact F|].
    destruct (Memory.load_bytes n mach.(getMem) a); [exact (conj M HN) | exact (nonmem_load_NA _ _ _ _ _ HN M)].
  Qed.

  Lemma interpret_action_NA p (b: RiscvMachine) (P: primitive_result p -> RiscvMachine -> Prop) :
    okAl p -> NAb b ->
    MinimalMMIO.interpret_action p b P (fun _ => False) ->
    MinimalMMIO.interpret_action p b (fun r b' => P r b' /\ NAb b') (fun _ => False).
  Proof.
    intros Hok HN H.
    destruct p; cbn [MinimalMMIO.interpret_action okAl] in *; try contradiction H; try contradiction Hok;
      first
        [ exact (conj H HN)
        | (destruct b; exact (conj H HN))
        | (destruct b; exact (conj H Hok))
        | exact (load_NA _ _ _ _ _ HN H)
        | (apply store_NA; [exact HN | exact H]) ].
  Qed.

  Lemma ia_NA a b PF PA PF' PA' :
    NotEarly a -> okAl a -> NAb b -> interpret_action a b PF PA ->
    (forall r b', PF r b' -> NAb b' -> PF' r b') -> interpret_action a b PF' PA'.
  Proof.
    intros Hn Hk HN H Hf.
    pose proof (interpret_action_anyA a b PF PA (fun _ => False) Hn H) as H1.
    pose proof (interpret_action_NA a b PF Hk HN H1) as H2.
    eapply interpret_action_anyA; [exact Hn|].
    eapply interpret_action_weaken_post; [ | | exact H2 ];
      [ intros r b' (Hp & Hn'); exact (Hf r b' Hp Hn') | intros b' Hb'; exact Hb' ].
  Qed.

  Lemma interpret_priv_NA a (s: PrivMachine) postF postA :
    okAl a -> NAp s -> interpret_priv a s postF postA ->
    interpret_priv a s (fun r s' => postF r s' /\ NAp s') postA.
  Proof.
    intros Hok HN H. destruct s as [b cs md]. cbn [NAp pbase] in HN.
    destruct a; cbn [interpret_priv pcsrs pmode pbase okAl] in H, Hok |- *;
      try first
        [ contradiction
        | (destruct (regs_get cs _); [ exact (conj H HN) | contradiction ])
        | exact (conj H HN)
        | exact H ].
    all: try (revert H; match goal with |- _ -> (if ?c then _ else _) => let Eg := fresh "Eg" in destruct c eqn:Eg; intro H end).
    all: try exact H.
    all: first
      [ (eapply ia_NA; [ exact I | exact Hok | exact HN | exact H | intros r b' Hp Hn; exact (conj Hp Hn) ]) ].
  Qed.

  (** ** Calculs sans écriture de CSR, sauts alignés *)
  Fixpoint NoFA {A} (m: M A) : Prop :=
    match m with
    | free.act a k => (okAl (snd a) /\ forall r, NoFA (k r)) \/ TrapOnlyB (free.act a k)
    | free.ret _ => True
    end.

  Definition PresA {A} (m: M A) : Prop :=
    forall C s (PF: A -> MPrivMachine -> Prop) PA, UInv C s -> NAm s -> mcomp_sat_priv m s PF PA ->
      mcomp_sat_priv m s (fun r s' => PF r s' /\ UInv C s' /\ NAm s') PA.

  Lemma sat_na {A} (m: M A) :
    forall C (s: MPrivMachine) (PF: A -> MPrivMachine -> Prop) PA,
    NoFA m -> UInv C s -> NAm s -> mcomp_sat_priv m s PF PA ->
    mcomp_sat_priv m s (fun r s' => PF r s' /\ UInv C s' /\ NAm s') PA.
  Proof.
    induction m as [a k IH | x]; intros C s PF PA Hn HI HN H.
    - cbn [NoFA] in Hn. destruct Hn as [[Ha Hk] | Hab].
      + cbv [mcomp_sat_priv free.interpret] in H |- *.
        cbn [free.interpret_fix free.interpret_body] in H |- *.
        cbv [interp_action_priv] in H |- *.
        destruct HI as [HIm HIc].
        pose proof (interpret_priv_NA (snd a) (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) _ _ Ha HN H) as H1.
        pose proof (interpret_priv_ucsr C (snd a) (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) _ _
                      (okAl_okU _ Ha) (conj HIm HIc) H1) as H2.
        eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact H2 ].
        * intros r p ((Hp1 & Hp2) & Hp3).
          assert (HI' : UInv C (rewrap a s p)) by exact Hp3.
          exact (IH r C (rewrap a s p) PF PA (Hk r) HI' Hp2 Hp1).
        * intros p (Hp & _). exact Hp.
      + pose proof (Hab (fun _ => False) s PF PA H) as H2.
        eapply sat_weaken; [ | | exact H2 ].
        * intros r s' F. destruct F.
        * intros t (Ht & _). exact Ht.
    - exact (conj H (conj HI HN)).
  Qed.

  Lemma PresA_NoFA {A} (m: M A) : NoFA m -> PresA m.
  Proof. intros Hn C s PF PA HI HN H. exact (sat_na m C s PF PA Hn HI HN H). Qed.

  Lemma TrapOnlyB_NoFA {A} (m: M A) : TrapOnlyB m -> NoFA m.
  Proof. destruct m; cbn [NoFA]; [intros H; right; exact H | intros; exact I]. Qed.

  Lemma NoFA_bind {A B} (m: M A) (f: A -> M B) : NoFA m -> (forall x, NoFA (f x)) -> NoFA (free.bind m f).
  Proof.
    induction m as [a k IH | x]; intros Hm Hf; cbn [free.bind NoFA] in *.
    - destruct Hm as [[Ha Hk] | Hab].
      + left. split; [exact Ha|]. intros r. exact (IH r (Hk r) Hf).
      + right. exact (TrapOnlyB_bind (free.act a k) f Hab).
    - exact (Hf x).
  Qed.
  Lemma NoFA_Bind {A B} (m: M A) (f: A -> M B) : NoFA m -> (forall x, NoFA (f x)) -> NoFA (Bind m f).
  Proof. exact (NoFA_bind m f). Qed.
  Lemma NoFA_ifE {A} (b: bool) (x y: M A) : NoFA x -> (b = false -> NoFA y) -> NoFA (if b then x else y).
  Proof. destruct b; intros Hx Hy; [exact Hx | exact (Hy eq_refl)]. Qed.

  Ltac leftmost_raiseA X := lazymatch X with
    | free.bind ?m _ => leftmost_raiseA m
    | Bind ?m _ => leftmost_raiseA m
    | raiseException _ _ => idtac
    | raiseExceptionWithInfo _ _ _ => idtac
    end.
  Ltac trapsA := lazymatch goal with
    | |- TrapOnlyB (free.bind _ _) => apply TrapOnlyB_bind; trapsA
    | |- TrapOnlyB (Bind _ _) => apply TrapOnlyB_bind; trapsA
    | |- TrapOnlyB (raiseException _ _) => exact (TrapOnlyB_raiseI _ _ _)
    | |- TrapOnlyB (raiseExceptionWithInfo _ _ _) => exact (TrapOnlyB_raiseI _ _ _)
    end.
  Ltac raiseA := lazymatch goal with
    | |- NoFA ?X => leftmost_raiseA X; apply TrapOnlyB_NoFA; trapsA
    end.
  Ltac alignA := match goal with
    | E : negb (reg_eqb (remu ?x (ZToReg 4)) (ZToReg 0)) = false |- Zmod.unsigned ?x mod 4 = 0 => exact (remu4_aligned _ E)
    end.
  Ltac noFA := repeat (first [ exact I | raiseA
                            | progress cbn [NoFA okAl fst snd free.bind] | progress cbv [Return Bind free.Monad_free]
                            | (left; split; [ first [exact I | alignA] |]) | intro | apply NoFA_ifE | destruct_one_match ]).
  Ltac unfold_primsA := cbv [Bind Return free.Monad_free when translate DefaultRiscvState
      getRegister setRegister loadByte loadHalf loadWord loadDouble storeByte storeHalf storeWord storeDouble getPC setPC
      getCSRField setCSRField getPrivMode setPrivMode endCycleEarly endCycleNormal makeReservation clearReservation
      checkReservation MetricMaterialize fence getXLEN]; cbn [free.bind].

  Lemma NoFA_execute (i: Instruction) : ctor32 i -> ~ MstU i -> NoFA (Execute.execute i : M unit).
  Proof.
    intros Hc Hm. destruct i as [i|i|i|i|i|i|i|i|ci|i]; cbn [ctor32] in Hc; try contradiction Hc; cbn [Execute.execute].
    all: try solve [ destruct i; cbn [ExecuteI.execute ExecuteM.execute ExecuteI64.execute ExecuteM64.execute]; unfold_primsA; noFA ].
    all: try solve [ raiseA ].
    all: try solve [ unfold_primsA; noFA ].
    destruct ci; cbn [MstU] in Hm; try (exfalso; apply Hm; exact I); cbn [ExecuteCSR.execute]; unfold_primsA; noFA.
  Qed.

  Lemma NoFA_leakage (i: Instruction) : NoFA (leakage_of_instr getRegister i : M _).
  Proof.
    cbv [leakage_of_instr instr_leakage]. apply NoFA_Bind; [ | intros; exact I ].
    destruct i as [i|i|i|i|i|i|i|i|ci|i]; try exact I; apply NoFA_Bind; try (intros; exact I);
      destruct i; cbv [leakage_of_instr_I leakage_of_instr_M leakage_of_instr_I64 leakage_of_instr_M64];
      unfold_primsA; noFA.
  Qed.

  Lemma PresA_bind {A B} (m: M A) (f: A -> M B) : PresA m -> (forall x, PresA (f x)) -> PresA (free.bind m f).
  Proof.
    intros Hm Hf C s PF PA HI HN H. apply sat_bindM in H. apply sat_bindM.
    pose proof (Hm C s _ PA HI HN H) as H1.
    eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact H1 ].
    - intros x s' (Hx & HI' & HN'). exact (Hf x C s' PF PA HI' HN' Hx).
    - intros s' Hs'. exact Hs'.
  Qed.
  Lemma PresA_Bind {A B} (m: M A) (f: A -> M B) : PresA m -> (forall x, PresA (f x)) -> PresA (Bind m f).
  Proof. exact (PresA_bind m f). Qed.

  (** [mret] et les instructions CSR : en mode U, elles ne finissent que par un trap. *)
  Lemma presA_perm w c (k: unit -> M unit) : perm_trap User w c = true ->
    PresA (Bind (ExecuteCSR.checkPermissions w c) k).
  Proof.
    intros Hp C s PF PA [Hmd Hcs] HN H.
    destruct s as [ [m mc] cs md]. cbn [mpmode mpcsrs] in Hmd, Hcs. subst md cs.
    cbv [ExecuteCSR.checkPermissions] in H |- *. cbv zeta in H |- *.
    rewrite sat_bind, sat_bind, sat_getPrivMode in H |- *. cbn [mpmode] in H |- *. cbn beta in H |- *.
    unfold perm_trap in Hp. rewrite Hp in H |- *. cbv [when] in H |- *.
    pose proof (TrapOnlyB_raiseI (A := unit) (ZToReg 0) (ZToReg 2) (ZToReg 0) (fun _ => False) _ _ PA H) as H2.
    eapply sat_weaken; [ | | exact H2 ].
    - intros r s' F. destruct F.
    - intros t (Ht & _). exact Ht.
  Qed.

  Lemma presA_mret : PresA (Execute.execute (CSRInstruction Mret) : M unit).
  Proof.
    intros C s PF PA [Hmd Hcs] HN H.
    destruct s as [ [m mc] cs md]. cbn [mpmode mpcsrs] in Hmd, Hcs. subst md cs.
    cbv [Execute.execute ExecuteCSR.execute] in H |- *.
    rewrite sat_bind, sat_getPrivMode in H |- *. cbn [mpmode] in H |- *. cbn beta in H |- *.
    rewrite sat_bind in H |- *. cbv [when] in H |- *. cbn [PrivMode_ltb encodePrivMode Z.ltb Z.compare] in H |- *.
    pose proof (TrapOnlyB_raiseI (A := unit) (ZToReg 0) (ZToReg 2) (ZToReg 0) (fun _ => False) _ _ PA H) as H2.
    eapply sat_weaken; [ | | exact H2 ].
    - intros r s' F. destruct F.
    - intros t (Ht & _). exact Ht.
  Qed.

  Lemma PresA_exec (i: Instruction) : ctor32 i ->
    (MstU i -> exists ci, i = CSRInstruction ci /\ 0 <= csr_addr_of ci < 4096) ->
    PresA (Execute.execute i : M unit).
  Proof.
    intros Hct Hr. destruct i as [i|i|i|i|i|i|i|i|ci|i]; cbn [ctor32] in Hct; try contradiction Hct;
      try (match goal with |- PresA (Execute.execute ?j) => exact (PresA_NoFA _ (NoFA_execute j Hct (fun H => H))) end).
    destruct ci; try (match goal with |- PresA (Execute.execute ?j) => exact (PresA_NoFA _ (NoFA_execute j Hct (fun H => H))) end).
    all: try exact presA_mret.
    all: destruct (Hr I) as (ci & E & Hc); injection E as <-; cbn [csr_addr_of] in Hc;
      cbn [Execute.execute ExecuteCSR.execute]; apply presA_perm; apply (perm_user (Hw := Hw)); exact Hc.
  Qed.

  (** ** Fin du cycle : [pc := nextPc] *)
  Definition FinA {A} (m: M A) : Prop :=
    forall C s (PF: A -> MPrivMachine -> Prop) PA, UInv C s -> NAm s -> mcomp_sat_priv m s PF PA ->
      mcomp_sat_priv m s (fun r s' => PF r s' /\ AlPc s') PA.

  Lemma FinA_bind {A B} (m: M A) (f: A -> M B) : PresA m -> (forall x, FinA (f x)) -> FinA (free.bind m f).
  Proof.
    intros Hm Hf C s PF PA HI HN H. apply sat_bindM in H. apply sat_bindM.
    pose proof (Hm C s _ PA HI HN H) as H1.
    eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact H1 ].
    - intros x s' (Hx & HI' & HN'). exact (Hf x C s' PF PA HI' HN' Hx).
    - intros s' Hs'. exact Hs'.
  Qed.
  Lemma FinA_Bind {A B} (m: M A) (f: A -> M B) : PresA m -> (forall x, FinA (f x)) -> FinA (Bind m f).
  Proof. exact (FinA_bind m f). Qed.

  Lemma FinA_end : FinA (endCycleNormal : M unit).
  Proof.
    intros C s PF PA HI HN H.
    destruct s as [[[regs pc npc mem xa lg tr] mc] cs md].
    cbv [endCycleNormal MetricMaterialize] in H |- *.
    cbv [mcomp_sat_priv free.interpret] in H |- *.
    cbn [free.interpret_fix free.interpret_body] in H |- *.
    cbv [interp_action_priv] in H |- *.
    cbn [interpret_priv snd interpret_action] in H |- *.
    exact (conj H HN).
  Qed.

  Lemma FinA_rest (v: bits (8 * Z.of_nat 4)) :
    FinA (leakage_event <- leakage_of_instr getRegister (decode RV32IM (Zmod.unsigned v));
          leakEvent leakage_event;; execute (decode RV32IM (Zmod.unsigned v));; endCycleNormal : M unit).
  Proof.
    apply FinA_Bind; [apply PresA_NoFA, NoFA_leakage | intros le].
    apply FinA_Bind; [ | intros _ ].
    { apply PresA_NoFA. cbv [leakEvent MetricMaterializeWithLeakage]. cbn [NoFA fst snd okAl]. left. split; [exact I | intros; exact I]. }
    apply FinA_Bind; [ exact (PresA_exec _ (ctor32_decode _) (csr_range_dec (width := width) _)) | intros _ ].
    exact FinA_end.
  Qed.

  Theorem run1_al C (s: MPrivMachine) PF PA :
    UInv C s -> NAm s -> mcomp_sat_priv (run1 RV32IM : M unit) s PF PA ->
    mcomp_sat_priv (run1 RV32IM : M unit) s (fun r s' => PF r s' /\ AlPc s') PA.
  Proof.
    intros HI HN H. destruct s as [ [ [regs pc npc mem xa lg tr] mc] cs md].
    cbv [run1] in H |- *.
    cbv [Bind free.Monad_free getPC leakEvent loadWord MetricMaterialize MetricMaterializeWithLeakage RVP] in H |- *.
    cbn [free.bind] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv interpret_action snd pbase] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv interpret_action snd pbase] in H |- *.
    cbv [Machine.loadWord MetricMaterialize] in H |- *. cbn [free.bind getPc getMachine mpbase] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv snd pbase pcsrs pmode] in H |- *.
    destruct (pmp_gate _ _ _ _ _ _).
    - eapply interpret_action_anyA; [exact I|].
      eapply ia_NA; [exact I | exact I | exact HN | exact H | ].
      intros v b' Hv Hn.
      unshelve epose proof (FinA_rest v C _ PF PA _ _ Hv) as H3; [ exact HI | exact Hn | ].
      exact H3.
    - exact H.
    Unshelve. all: exact (fun _ => True).
  Qed.
End UAL.

Print Assumptions run1_al.
