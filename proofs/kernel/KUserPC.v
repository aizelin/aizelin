(** * Interruptions, palier 3 : un pas du mode U conserve [PC K] pour toutes ses issues.

    Pendant la phase utilisateur, chaque état atteint par une exécution vérifie [PC K s0] (mêmes CSR et mode, [K] et
    les registres définis conservés), non seulement l'état témoin de [user_step_cases] : c'est l'invariant de nœud de
    [KHwInvI.UT_XSI_I].  Même méthode que [KernelUserCsr] (calcul sans [SetCSRField]/[SetPrivMode] hors d'un sous-terme
    qui ne finit que par un trap) avec [PC K] à la place de [UInv] ; les rangements ne touchent pas [K] parce que la PMP
    ne laisse écrire que hors de [K] ([okp]). *)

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
  processor.Transfer processor.KernelUT processor.KernelMie processor.KernelMieRun processor.KernelPhase processor.KernelUserCsr processor.KernelUserNI.
Import ListNotations.

Local Open Scope Z_scope.

Section UPC.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  (** Primitives admises : ni écriture de CSR ni changement de mode, aucun accès de source mémoire virtuelle ou de
      double mot (que la PMP ne garde pas). *)
  Definition okUK (p: riscv_primitive) : Prop :=
    match p with
    | SetCSRField _ _ | SetPrivMode _ => False
    | LoadByte VirtualMemory _ | LoadHalf VirtualMemory _ | LoadWord VirtualMemory _
    | StoreByte VirtualMemory _ _ | StoreHalf VirtualMemory _ _ | StoreWord VirtualMemory _ _
    | LoadDouble _ _ | StoreDouble _ _ _ => False
    | _ => True
    end.

  Definition PPC (K: word -> Prop) (s s': PrivMachine) : Prop :=
    BC K s.(pbase) s'.(pbase) /\ s'.(pcsrs) = s.(pcsrs) /\ s'.(pmode) = s.(pmode).

  Lemma ia_BC K a b PF PA PA' :
    NotEarly a -> okp K a -> interpret_action a b PF PA ->
    interpret_action a b (fun r b' => PF r b' /\ BC K b b') PA'.
  Proof.
    intros Hn Hk H.
    pose proof (interpret_action_anyA a b PF PA (fun _ => False) Hn H) as H1.
    pose proof (interpret_action_BC (Hw := Hw) K a b PF Hk H1) as H2.
    exact (interpret_action_anyA a b _ _ PA' Hn H2).
  Qed.

  Lemma ia_post K a b PF PA PF' PA' :
    NotEarly a -> okp K a -> interpret_action a b PF PA ->
    (forall r b', PF r b' -> BC K b b' -> PF' r b') -> interpret_action a b PF' PA'.
  Proof.
    intros Hn Hk H Hf. pose proof (ia_BC K a b PF PA PA' Hn Hk H) as H1.
    eapply interpret_action_weaken_post; [ | | exact H1 ];
      [ intros r b' (Hp & Hb'); exact (Hf r b' Hp Hb') | intros b' Hb'; exact Hb' ].
  Qed.

  Lemma interpret_priv_pc K cs md a (s: PrivMachine) postF postA :
    (forall p, datap p -> data_gate cs md p = Some true -> okp K p) ->
    okUK a -> pcsrs s = cs -> pmode s = md -> interpret_priv a s postF postA ->
    interpret_priv a s (fun r s' => postF r s' /\ PPC K s s') (fun s' => postA s' /\ pmode s' = Machine).
  Proof.
    intros Hprot Hok Hcs Hmd H. destruct s as [b cs0 md0]. cbn [pcsrs pmode] in Hcs, Hmd. subst cs0 md0.
    assert (HP: PPC K (mkPrivMachine b cs md) (mkPrivMachine b cs md))
      by exact (conj (BC_refl K _) (conj eq_refl eq_refl)).
    destruct a; cbn [interpret_priv pcsrs pmode pbase okUK] in H, Hok |- *;
      try first
        [ contradiction
        | (destruct (regs_get cs _); [ exact (conj H HP) | contradiction ])
        | (destruct H as [Hok' H]; exact (conj Hok' (conj H eq_refl)))
        | exact (conj H HP) ].
    all: try (destruct s; try contradiction Hok).
    all: try (revert H; match goal with |- _ -> (if ?c then _ else _) => let Eg := fresh "Eg" in destruct c eqn:Eg; intro H end).
    all: try exact (conj H eq_refl).
    all: first
      [ (eapply interpret_action_anyA; [exact I|];
         eapply ia_post;
         [ exact I
         | first [ exact I
                 | (apply Hprot; [exact I | cbv [data_gate]; match goal with E: _ = true |- _ => rewrite E; reflexivity end]) ]
         | exact H
         | intros r b' Hp Hb'; exact (conj Hp (conj Hb' (conj eq_refl eq_refl))) ])
      | (eapply ia_post;
         [ exact I
         | first [ exact I
                 | (apply Hprot; [exact I | cbv [data_gate]; match goal with E: _ = true |- _ => rewrite E; reflexivity end]) ]
         | exact H
         | intros r b' Hp Hb'; exact (conj Hp (conj Hb' (conj eq_refl eq_refl))) ]) ].
    Unshelve. all: exact (fun _ => True).
  Qed.

  Fixpoint NoFUK {A} (m: M A) : Prop :=
    match m with
    | free.act a k => (okUK (snd a) /\ forall r, NoFUK (k r)) \/ TrapOnly (free.act a k)
    | free.ret _ => True
    end.

  Definition HprotC (K: word -> Prop) (C: PrivRegs) : Prop :=
    forall p, datap p -> data_gate C User p = Some true -> okp K p.

  Lemma PC_mk K (s: MPrivMachine) a p :
    PPC K (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) p -> PC K s (rewrap a s p).
  Proof. intros H. exact H. Qed.

  Lemma sat_pc {A} (m: M A) :
    forall K C (s: MPrivMachine) (PF: A -> MPrivMachine -> Prop) PA,
    HprotC K C -> NoFUK m -> UInv C s -> mcomp_sat_priv m s PF PA ->
    mcomp_sat_priv m s (fun r s' => PF r s' /\ PC K s s') (fun s' => PA s' /\ mpmode s' = Machine).
  Proof.
    induction m as [a k IH | x]; intros K C s PF PA Hp Hn HI H.
    - cbn [NoFUK] in Hn. destruct Hn as [[Ha Hk] | Hab].
      + cbv [mcomp_sat_priv free.interpret] in H |- *.
        cbn [free.interpret_fix free.interpret_body] in H |- *.
        cbv [interp_action_priv] in H |- *.
        destruct HI as [HIm HIc].
        pose proof (interpret_priv_pc K C User (snd a) (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) _ _
                      Hp Ha HIc HIm H) as H2.
        eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact H2 ].
        * intros r p (Hp1 & Hp2).
          assert (HI' : UInv C (rewrap a s p)).
          { destruct Hp2 as (_ & E1 & E2). split; [cbn [mpmode rewrap]; rewrite E2; exact HIm | cbn [mpcsrs rewrap]; rewrite E1; exact HIc]. }
          pose proof (IH r K C (rewrap a s p) PF PA Hp (Hk r) HI' Hp1) as H3.
          eapply sat_weaken; [ | intros s' Hf; exact Hf | exact H3 ].
          intros r' s' (Hq & Hq2). refine (conj Hq _).
          exact (PC_trans K _ _ _ (PC_mk K s a p Hp2) Hq2).
        * intros p (Hp1 & Hp2). exact (conj Hp1 Hp2).
      + pose proof (Hab s PF PA H) as H2.
        exact (sat_weakenM _ _ _ _ _ (fun r s' (F: False) => match F with end) H2).
    - exact (conj H (PC_refl _ _)).
  Qed.

  Definition PresK {A} (m: M A) : Prop :=
    forall K C s (PF: A -> MPrivMachine -> Prop) PA, HprotC K C -> UInv C s -> mcomp_sat_priv m s PF PA ->
      mcomp_sat_priv m s (fun r s' => PF r s' /\ PC K s s') (fun s' => PA s' /\ mpmode s' = Machine).

  Lemma PresK_NoFUK {A} (m: M A) : NoFUK m -> PresK m.
  Proof. intros Hn K C s PF PA Hp HI H. exact (sat_pc m K C s PF PA Hp Hn HI H). Qed.

  Lemma PresK_bind {A B} (m: M A) (f: A -> M B) : PresK m -> (forall x, PresK (f x)) -> PresK (free.bind m f).
  Proof.
    intros Hm Hf K C s PF PA Hp HI H. apply sat_bindM in H. apply sat_bindM.
    pose proof (Hm K C s _ PA Hp HI H) as H1.
    eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact H1 ].
    - intros x s' [Hx Hpc].
      assert (HI' : UInv C s') by (destruct Hpc as (_ & E1 & E2), HI as [A1 A2]; split; [rewrite E2; exact A1 | rewrite E1; exact A2]).
      pose proof (Hf x K C s' PF PA Hp HI' Hx) as H3.
      eapply sat_weaken; [ | intros s'' Hf'; exact Hf' | exact H3 ].
      intros r s'' (Hq & Hq2). exact (conj Hq (PC_trans K _ _ _ Hpc Hq2)).
    - intros s' Hs'. exact Hs'.
  Qed.
  Lemma PresK_Bind {A B} (m: M A) (f: A -> M B) : PresK m -> (forall x, PresK (f x)) -> PresK (Bind m f).
  Proof. exact (PresK_bind m f). Qed.

  Lemma NoFUK_of_TrapOnly {A} (m: M A) : TrapOnly m -> NoFUK m.
  Proof. destruct m; cbn [NoFUK]; [intros H; right; exact H | intros; exact I]. Qed.

  Lemma NoFUK_bind {A B} (m: M A) (f: A -> M B) : NoFUK m -> (forall x, NoFUK (f x)) -> NoFUK (free.bind m f).
  Proof.
    induction m as [a k IH | x]; intros Hm Hf; cbn [free.bind NoFUK] in *.
    - destruct Hm as [[Ha Hk] | Hab].
      + left. split; [exact Ha|]. intros r. exact (IH r (Hk r) Hf).
      + right. exact (TrapOnly_bind (free.act a k) f Hab).
    - exact (Hf x).
  Qed.
  Lemma NoFUK_Bind {A B} (m: M A) (f: A -> M B) : NoFUK m -> (forall x, NoFUK (f x)) -> NoFUK (Bind m f).
  Proof. exact (NoFUK_bind m f). Qed.
  Lemma NoFUK_if {A} (b: bool) (x y: M A) : NoFUK x -> NoFUK y -> NoFUK (if b then x else y).
  Proof. destruct b; auto. Qed.
  Lemma NoFUK_when (b: bool) (m: M unit) : NoFUK m -> NoFUK (when b m).
  Proof. intros H. destruct b; [exact H | exact I]. Qed.

  Ltac leftmost_raiseK X := lazymatch X with
    | free.bind ?m _ => leftmost_raiseK m
    | Bind ?m _ => leftmost_raiseK m
    | raiseException _ _ => idtac
    | raiseExceptionWithInfo _ _ _ => idtac
    end.
  Ltac trapsK := lazymatch goal with
    | |- TrapOnly (free.bind _ _) => apply TrapOnly_bind; trapsK
    | |- TrapOnly (Bind _ _) => apply TrapOnly_bind; trapsK
    | |- TrapOnly (raiseException _ _) => exact (TrapOnly_raiseI _ _ _)
    | |- TrapOnly (raiseExceptionWithInfo _ _ _) => exact (TrapOnly_raiseI _ _ _)
    end.
  Ltac raiseK := lazymatch goal with
    | |- NoFUK ?X => leftmost_raiseK X; apply NoFUK_of_TrapOnly; trapsK
    end.
  Ltac noFUK := repeat (first [ exact I | raiseK
                            | progress cbn [NoFUK okUK fst snd free.bind] | progress cbv [Return Bind free.Monad_free]
                            | (left; split; [exact I|]) | intro | apply NoFUK_if | destruct_one_match ]).
  Ltac unfold_primsK := cbv [Bind Return free.Monad_free when translate DefaultRiscvState
      getRegister setRegister loadByte loadHalf loadWord loadDouble storeByte storeHalf storeWord storeDouble getPC setPC
      getCSRField setCSRField getPrivMode setPrivMode endCycleEarly endCycleNormal makeReservation clearReservation
      checkReservation MetricMaterialize fence getXLEN]; cbn [free.bind].

  Lemma NoFUK_execute (i: Instruction) : ctor32 i -> ~ MstU i -> NoFUK (Execute.execute i : M unit).
  Proof.
    intros Hc Hm. destruct i as [i|i|i|i|i|i|i|i|ci|i]; cbn [ctor32] in Hc; try contradiction Hc; cbn [Execute.execute].
    all: try solve [ destruct i; cbn [ExecuteI.execute ExecuteM.execute ExecuteI64.execute ExecuteM64.execute]; unfold_primsK; noFUK ].
    all: try solve [ raiseK ].
    all: try solve [ unfold_primsK; noFUK ].
    destruct ci; cbn [MstU] in Hm; try (exfalso; apply Hm; exact I); cbn [ExecuteCSR.execute]; unfold_primsK; noFUK.
  Qed.

  Lemma NoFUK_leakage (i: Instruction) : NoFUK (leakage_of_instr getRegister i : M _).
  Proof.
    cbv [leakage_of_instr instr_leakage]. apply NoFUK_Bind; [ | intros; exact I ].
    destruct i as [i|i|i|i|i|i|i|i|ci|i]; try exact I; apply NoFUK_Bind; try (intros; exact I);
      destruct i; cbv [leakage_of_instr_I leakage_of_instr_M leakage_of_instr_I64 leakage_of_instr_M64];
      unfold_primsK; noFUK.
  Qed.

  Lemma presK_perm w c (k: unit -> M unit) : perm_trap User w c = true ->
    PresK (Bind (ExecuteCSR.checkPermissions w c) k).
  Proof.
    intros Hp K C s PF PA HK [Hmd Hcs] H.
    destruct s as [ [m mc] cs md]. cbn [mpmode mpcsrs] in Hmd, Hcs. subst md cs.
    cbv [ExecuteCSR.checkPermissions] in H |- *. cbv zeta in H |- *.
    rewrite sat_bind, sat_bind, sat_getPrivMode in H |- *. cbn [mpmode] in H |- *. cbn beta in H |- *.
    unfold perm_trap in Hp. rewrite Hp in H |- *. cbv [when] in H |- *.
    pose proof (TrapOnly_raiseI (A := unit) (ZToReg 0) (ZToReg 2) (ZToReg 0) _ _ PA H) as H2.
    exact (sat_weakenM _ _ _ _ _ (fun r s' (F: False) => match F with end) H2).
  Qed.

  Lemma presK_mret : PresK (Execute.execute (CSRInstruction Mret) : M unit).
  Proof.
    intros K C s PF PA HK [Hmd Hcs] H.
    destruct s as [ [m mc] cs md]. cbn [mpmode mpcsrs] in Hmd, Hcs. subst md cs.
    cbv [Execute.execute ExecuteCSR.execute] in H |- *.
    rewrite sat_bind, sat_getPrivMode in H |- *. cbn [mpmode] in H |- *. cbn beta in H |- *.
    rewrite sat_bind in H |- *. cbv [when] in H |- *. cbn [PrivMode_ltb encodePrivMode Z.ltb Z.compare] in H |- *.
    pose proof (TrapOnly_raiseI (A := unit) (ZToReg 0) (ZToReg 2) (ZToReg 0) _ _ PA H) as H2.
    exact (sat_weakenM _ _ _ _ _ (fun r s' (F: False) => match F with end) H2).
  Qed.

  Lemma PresK_exec (i: Instruction) : ctor32 i ->
    (MstU i -> exists ci, i = CSRInstruction ci /\ 0 <= csr_addr_of ci < 4096) ->
    PresK (Execute.execute i : M unit).
  Proof.
    intros Hct Hr. destruct i as [i|i|i|i|i|i|i|i|ci|i]; cbn [ctor32] in Hct; try contradiction Hct;
      try (match goal with |- PresK (Execute.execute ?j) => exact (PresK_NoFUK _ (NoFUK_execute j Hct (fun H => H))) end).
    destruct ci; try (match goal with |- PresK (Execute.execute ?j) => exact (PresK_NoFUK _ (NoFUK_execute j Hct (fun H => H))) end).
    all: try exact presK_mret.
    all: destruct (Hr I) as (ci & E & Hc); injection E as <-; cbn [csr_addr_of] in Hc;
      cbn [Execute.execute ExecuteCSR.execute]; apply presK_perm; apply (perm_user (Hw := Hw)); exact Hc.
  Qed.

  Lemma PresK_rest (v: bits (8 * Z.of_nat 4)) :
    PresK (leakage_event <- leakage_of_instr getRegister (decode RV32IM (Zmod.unsigned v));
           leakEvent leakage_event;; execute (decode RV32IM (Zmod.unsigned v));; endCycleNormal : M unit).
  Proof.
    apply PresK_Bind; [apply PresK_NoFUK, NoFUK_leakage | intros le].
    apply PresK_Bind; [ | intros _ ].
    { apply PresK_NoFUK. cbv [leakEvent MetricMaterializeWithLeakage]. cbn [NoFUK fst snd okUK]. left. split; [exact I | intros; exact I]. }
    apply PresK_Bind; [ exact (PresK_exec _ (ctor32_decode _) (csr_range_dec (width := width) _)) | intros _ ].
    apply PresK_NoFUK. cbv [endCycleNormal MetricMaterialize]. cbn [NoFUK fst snd okUK]. left. split; [exact I | intros; exact I].
  Qed.

  Theorem run1_upc K C (s: MPrivMachine) PF PA :
    HprotC K C -> UInv C s -> mcomp_sat_priv (run1 RV32IM : M unit) s PF PA ->
    mcomp_sat_priv (run1 RV32IM : M unit) s (fun r s' => PF r s' /\ PC K s s') (fun s' => PA s' /\ mpmode s' = Machine).
  Proof.
    intros HK HI H. destruct s as [ [ [regs pc npc mem xa lg tr] mc] cs md].
    cbv [run1] in H |- *.
    cbv [Bind free.Monad_free getPC leakEvent loadWord MetricMaterialize MetricMaterializeWithLeakage RVP] in H |- *.
    cbn [free.bind] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv interpret_action snd pbase] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv interpret_action snd pbase] in H |- *.
    cbv [Machine.loadWord MetricMaterialize] in H |- *. cbn [free.bind getPc getMachine mpbase] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv snd pbase pcsrs pmode] in H |- *.
    destruct (pmp_gate _ _ _ _ _ _).
    - eapply interpret_action_anyA; [exact I|].
      eapply ia_post; [exact I | exact I | exact H | ].
      intros v b' Hv Hbc.
      unshelve epose proof (PresK_rest v K C _ PF PA HK _ Hv) as H3; [ exact HI | ].
      eapply sat_weaken; [ | intros s'' Hf; exact Hf | exact H3 ].
      intros r s'' (Hq & Hq2). refine (conj Hq _).
      eapply PC_trans; [ | exact Hq2 ]. exact (conj Hbc (conj eq_refl eq_refl)).
    - exact (conj H eq_refl).
    Unshelve. all: exact (fun _ => True).
  Qed.
End UPC.
