(** * Interruptions, palier 3 : transport de [UT] entre deux états dont les CSR diffèrent en des champs non observables.

    À la reprise d'un processus interrompu, les CSR ne sont plus ceux de l'interruption : [mscratch], [mepc], [mtval],
    [mcause] (code et bit d'interruption), [mpie] et [mpp] ont changé ; [MIE], [mtvec], [mtie]/[msie]/[meie]/[msip], la PMP,
    [tw] et [mprv] sont égaux.  En mode U ces sept champs ne sont jamais lus (toute instruction CSR trappe) et sont écrits
    avant lecture (un trap).  [CsrRel c1 c2] : [c1] et [c2] ne diffèrent que par eux ([erase] les met à 0).
    [ut_csr] : [UT s1 P] donne [UT s2 P'] pour [s2] de même machine et de CSR reliés, [P'] contenant les images de [P]. *)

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
Import ListNotations.

Local Open Scope Z_scope.

Definition erase (c: PrivRegs) : PrivRegs :=
  mkPrivRegs 0 0 0 (r_mtvb c) (r_mtvm c) 0 0 (r_mie c) 0 0 (r_mtie c) (r_msie c) (r_meie c) (r_msip c)
             (r_pmpcfg0 c) (r_pmpaddr0 c) (r_pmpaddr1 c) (r_pmpaddr2 c) (r_pmpaddr3 c) (r_tw c) (r_mprv c).
Definition CsrRel (c1 c2: PrivRegs) : Prop := erase c1 = erase c2.

Ltac csrrel_tac :=
  match goal with H: CsrRel ?a ?b |- _ => unfold CsrRel, erase in H |- *; destruct a, b; cbn in *;
    injection H as; repeat (match goal with E: _ = _ |- _ => subst end); try reflexivity end.

Lemma CsrRel_refl c : CsrRel c c. Proof. reflexivity. Qed.
Lemma CsrRel_sym c1 c2 : CsrRel c1 c2 -> CsrRel c2 c1. Proof. intros H. exact (eq_sym H). Qed.
Lemma CsrRel_trans c1 c2 c3 : CsrRel c1 c2 -> CsrRel c2 c3 -> CsrRel c1 c3. Proof. intros H1 H2. exact (eq_trans H1 H2). Qed.

Lemma CsrRel_trap_final md c1 c2 : CsrRel c1 c2 -> CsrRel (trap_final md c1) (trap_final md c2).
Proof. intros H. csrrel_tac. Qed.
Lemma CsrRel_pmp_fault_final md pc addr cause c1 c2 :
  CsrRel c1 c2 -> CsrRel (pmp_fault_final md pc addr cause c1) (pmp_fault_final md pc addr cause c2).
Proof. intros H. csrrel_tac. Qed.
Lemma CsrRel_raise_regs c1 c2 pc code info :
  CsrRel c1 c2 -> CsrRel (raise_regs c1 pc code info) (raise_regs c2 pc code info).
Proof. intros H. unfold raise_regs. csrrel_tac. Qed.

Section UCR.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  Definition readable (f: CSRField) : Prop :=
    match f with MScratch | MEPC | MTVal | MCauseCode | MCauseInterrupt | MPIE | MPP => False | _ => True end.

  Definition okRc (p: riscv_primitive) : Prop :=
    match p with
    | SetCSRField _ _ | SetPrivMode _ | EndCycleEarly _ => False
    | GetCSRField f => readable f
    | _ => True
    end.

  Definition PRelC (p1 p2: PrivMachine) : Prop :=
    pbase p1 = pbase p2 /\ pmode p1 = pmode p2 /\ CsrRel (pcsrs p1) (pcsrs p2).

  Lemma gate_rel c1 c2 src at_ a n :
    CsrRel c1 c2 -> pmp_gate src c1 User at_ a n = pmp_gate src c2 User at_ a n.
  Proof.
    intros H. unfold CsrRel, erase in H. destruct c1, c2. cbn in H. injection H as. subst.
    cbv [pmp_gate]. destruct src; reflexivity.
  Qed.

  Lemma get_rel c1 c2 f : CsrRel c1 c2 -> readable f -> regs_get c1 f = regs_get c2 f.
  Proof.
    intros H Hr. unfold CsrRel, erase in H. destruct c1, c2. cbn in H. injection H as. subst.
    destruct f; cbn [readable] in Hr; try contradiction; reflexivity.
  Qed.

  Lemma pmp_fault_rel b c1 c2 at_ a :
    CsrRel c1 c2 -> PRelC (pmp_fault (mkPrivMachine b c1 User) at_ a) (pmp_fault (mkPrivMachine b c2 User) at_ a).
  Proof.
    intros H. pose proof H as H0. unfold CsrRel, erase in H0. destruct c1, c2. cbn in H0. injection H0 as. subst.
    cbv [pmp_fault PRelC]. cbn [pbase pcsrs pmode r_mtvb]. refine (conj eq_refl (conj eq_refl _)).
    apply CsrRel_pmp_fault_final. exact H.
  Qed.

  Lemma interpret_priv_rel a (s1 s2: PrivMachine) PF PA :
    okRc a -> pmode s1 = User -> PRelC s1 s2 -> interpret_priv a s1 PF PA ->
    interpret_priv a s2 (fun r t2 => exists t1, PF r t1 /\ PRelC t1 t2 /\ pmode t1 = User) (fun t2 => exists t1, PA t1 /\ PRelC t1 t2).
  Proof.
    intros Hok Hu (Hb & Hm & Hc) H.
    destruct s1 as [b1 c1 m1], s2 as [b2 c2 m2]. cbn [pbase pcsrs pmode] in *. subst b2 m2 m1.
    assert (HP : PRelC (mkPrivMachine b1 c1 User) (mkPrivMachine b1 c2 User)) by exact (conj eq_refl (conj eq_refl Hc)).
    destruct a; cbn [interpret_priv okRc pcsrs pmode pbase] in H, Hok |- *; try contradiction.
    all: try (rewrite <- (get_rel c1 c2 _ Hc Hok);
              destruct (regs_get c1 _); [ exists (mkPrivMachine b1 c1 User); exact (conj H (conj HP eq_refl)) | exact H ]).
    all: try (exists (mkPrivMachine b1 c1 User); exact (conj H (conj HP eq_refl))).
    all: try (revert H; match goal with |- _ -> (if ?c then _ else _) => idtac end;
              rewrite <- (gate_rel c1 c2 _ _ _ _ Hc);
              destruct (pmp_gate _ c1 User _ _ _) eqn:Eg; intro H;
              [ (eapply interpret_action_weaken_post; [ | | exact H ];
                 [ intros r b' Hp; exists (withBase b' (mkPrivMachine b1 c1 User)); exact (conj Hp (conj (conj eq_refl (conj eq_refl Hc)) eq_refl))
                 | intros b' Hp; exists (withBase b' (mkPrivMachine b1 c1 User)); exact (conj Hp (conj eq_refl (conj eq_refl Hc))) ])
              | (eexists; refine (conj H _); exact (pmp_fault_rel _ _ _ _ _ Hc)) ]).
    all: try (eapply interpret_action_weaken_post; [ | | exact H ];
              [ intros r b' Hp; exists (withBase b' (mkPrivMachine b1 c1 User)); exact (conj Hp (conj (conj eq_refl (conj eq_refl Hc)) eq_refl))
              | intros b' Hp; exists (withBase b' (mkPrivMachine b1 c1 User)); exact (conj Hp (conj eq_refl (conj eq_refl Hc))) ]).
  Qed.

  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Definition RelS (s1 s2: MPrivMachine) : Prop :=
    getMachine (mpbase s1) = getMachine (mpbase s2) /\ mpmode s1 = mpmode s2 /\ CsrRel (mpcsrs s1) (mpcsrs s2).

  Definition TrapOnlyR {A} (m: M A) : Prop :=
    forall s1 s2 (PF: A -> MPrivMachine -> Prop) PA, RelS s1 s2 -> mcomp_sat_priv m s1 PF PA ->
      mcomp_sat_priv m s2 (fun _ _ => False) (fun t2 => exists t1, PA t1 /\ RelS t1 t2).

  Lemma TrapOnlyR_raiseI {A} (x y z: word) : TrapOnlyR (raiseExceptionWithInfo x y z : M A).
  Proof.
    intros [ [m mc] c1 md] [ [m2 mc2] c2 md2] PF PA (Hb & Hm & Hc) H.
    cbn [mpbase getMachine getMetrics mpcsrs mpmode] in Hb, Hm, Hc.
    subst m2. subst md2.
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
    refine (conj Htr _).
    eexists. refine (conj Hpa _).
    pose proof Hc as Hc0. unfold CsrRel, erase in Hc0. destruct c1, c2. cbn in Hc0. injection Hc0 as. subst.
    cbn [mpbase mpcsrs mpmode]. refine (conj eq_refl (conj eq_refl _)). cbn [mpcsrs].
    apply CsrRel_trap_final. apply CsrRel_raise_regs. exact Hc.
  Qed.

  Lemma TrapOnlyR_bind {A B} (m: M A) (f: A -> M B) : TrapOnlyR m -> TrapOnlyR (free.bind m f).
  Proof.
    intros Hm s1 s2 PF PA HR H. apply sat_bindM in H. apply sat_bindM.
    pose proof (Hm s1 s2 _ PA HR H) as H1.
    exact (sat_weakenM _ _ _ _ _ (fun r s' (F: False) => match F with end) H1).
  Qed.

  Fixpoint NoFUR {A} (m: M A) : Prop :=
    match m with
    | free.act a k => (okRc (snd a) /\ forall r, NoFUR (k r)) \/ TrapOnlyR (free.act a k)
    | free.ret _ => True
    end.

  Definition PresR {A} (m: M A) : Prop :=
    forall s1 s2 (PF: A -> MPrivMachine -> Prop) PA, mpmode s1 = User -> RelS s1 s2 ->
      mcomp_sat_priv m s1 PF PA ->
      mcomp_sat_priv m s2 (fun r t2 => exists t1, PF r t1 /\ RelS t1 t2 /\ mpmode t1 = User)
                          (fun t2 => exists t1, PA t1 /\ RelS t1 t2).

  Lemma sat_rel {A} (m: M A) : NoFUR m -> PresR m.
  Proof.
    induction m as [a k IH | x]; intros Hn s1 s2 PF PA Hu HR H.
    - cbn [NoFUR] in Hn. destruct Hn as [[Ha Hk] | Hab].
      + cbv [mcomp_sat_priv free.interpret] in H |- *.
        cbn [free.interpret_fix free.interpret_body] in H |- *.
        cbv [interp_action_priv] in H |- *.
        destruct HR as (Hb & Hm & Hc).
        assert (HP : PRelC (mkPrivMachine (getMachine (mpbase s1)) (mpcsrs s1) (mpmode s1))
                           (mkPrivMachine (getMachine (mpbase s2)) (mpcsrs s2) (mpmode s2))).
        { rewrite Hb. exact (conj eq_refl (conj Hm Hc)). }
        pose proof (interpret_priv_rel (snd a) (mkPrivMachine (getMachine (mpbase s1)) (mpcsrs s1) (mpmode s1))
                      (mkPrivMachine (getMachine (mpbase s2)) (mpcsrs s2) (mpmode s2)) _ _ Ha Hu HP H) as H2.
        eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact H2 ].
        * intros r p2 (p1 & Hp1 & Hrel & Hmo).
          assert (HR' : RelS (rewrap a s1 p1) (rewrap a s2 p2)).
          { destruct Hrel as (R1 & R2 & R3). cbv [rewrap RelS]. cbn [mpbase mpcsrs mpmode getMachine getMetrics].
            refine (conj R1 (conj R2 R3)). }
          exact (IH r (Hk r) (rewrap a s1 p1) (rewrap a s2 p2) PF PA Hmo HR' Hp1).
        * intros p2 (p1 & Hp1 & Hrel).
          exists (rewrap a s1 p1). refine (conj Hp1 _).
          destruct Hrel as (R1 & R2 & R3). cbv [rewrap RelS]. cbn [mpbase mpcsrs mpmode getMachine getMetrics].
          refine (conj R1 (conj R2 R3)).
      + pose proof (Hab s1 s2 PF PA HR H) as H2.
        exact (sat_weakenM _ _ _ _ _ (fun r s' (F: False) => match F with end) H2).
    - exists s1. exact (conj H (conj HR Hu)).
  Qed.

  Lemma PresR_bind {A B} (m: M A) (f: A -> M B) : PresR m -> (forall x, PresR (f x)) -> PresR (free.bind m f).
  Proof.
    intros Hm Hf s1 s2 PF PA Hu HR H. apply sat_bindM in H. apply sat_bindM.
    pose proof (Hm s1 s2 _ PA Hu HR H) as H1.
    eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact H1 ].
    - intros x t2 (t1 & Hx & HR1 & Hu1). exact (Hf x t1 t2 PF PA Hu1 HR1 Hx).
    - intros t Ht. exact Ht.
  Qed.
  Lemma PresR_Bind {A B} (m: M A) (f: A -> M B) : PresR m -> (forall x, PresR (f x)) -> PresR (Bind m f).
  Proof. exact (PresR_bind m f). Qed.

  Lemma PresR_NoFUR {A} (m: M A) : NoFUR m -> PresR m. Proof. exact (sat_rel m). Qed.

  Lemma NoFUR_of_TrapOnly {A} (m: M A) : TrapOnlyR m -> NoFUR m.
  Proof. destruct m; cbn [NoFUR]; [intros H; right; exact H | intros; exact I]. Qed.
  Lemma NoFUR_bind {A B} (m: M A) (f: A -> M B) : NoFUR m -> (forall x, NoFUR (f x)) -> NoFUR (free.bind m f).
  Proof.
    induction m as [a k IH | x]; intros Hm Hf; cbn [free.bind NoFUR] in *.
    - destruct Hm as [[Ha Hk] | Hab].
      + left. split; [exact Ha|]. intros r. exact (IH r (Hk r) Hf).
      + right. exact (TrapOnlyR_bind (free.act a k) f Hab).
    - exact (Hf x).
  Qed.
  Lemma NoFUR_Bind {A B} (m: M A) (f: A -> M B) : NoFUR m -> (forall x, NoFUR (f x)) -> NoFUR (Bind m f).
  Proof. exact (NoFUR_bind m f). Qed.
  Lemma NoFUR_if {A} (b: bool) (x y: M A) : NoFUR x -> NoFUR y -> NoFUR (if b then x else y).
  Proof. destruct b; auto. Qed.

  Ltac leftmost_raiseR X := lazymatch X with
    | free.bind ?m _ => leftmost_raiseR m
    | Bind ?m _ => leftmost_raiseR m
    | raiseException _ _ => idtac
    | raiseExceptionWithInfo _ _ _ => idtac
    end.
  Ltac trapsR := lazymatch goal with
    | |- TrapOnlyR (free.bind _ _) => apply TrapOnlyR_bind; trapsR
    | |- TrapOnlyR (Bind _ _) => apply TrapOnlyR_bind; trapsR
    | |- TrapOnlyR (raiseException _ _) => exact (TrapOnlyR_raiseI _ _ _)
    | |- TrapOnlyR (raiseExceptionWithInfo _ _ _) => exact (TrapOnlyR_raiseI _ _ _)
    end.
  Ltac raiseR := lazymatch goal with
    | |- NoFUR ?X => leftmost_raiseR X; apply NoFUR_of_TrapOnly; trapsR
    end.
  Ltac noFUR := repeat (first [ exact I | raiseR
                            | progress cbn [NoFUR okRc readable fst snd free.bind] | progress cbv [Return Bind free.Monad_free]
                            | (left; split; [exact I|]) | intro | apply NoFUR_if | destruct_one_match ]).
  Ltac unfold_primsR := cbv [Bind Return free.Monad_free when translate DefaultRiscvState
      getRegister setRegister loadByte loadHalf loadWord loadDouble storeByte storeHalf storeWord storeDouble getPC setPC
      getCSRField setCSRField getPrivMode setPrivMode endCycleEarly endCycleNormal makeReservation clearReservation
      checkReservation MetricMaterialize fence getXLEN]; cbn [free.bind].

  Lemma NoFUR_execute (i: Instruction) : ctor32 i -> ~ MstU i -> NoFUR (Execute.execute i : M unit).
  Proof.
    intros Hc Hm. destruct i as [i|i|i|i|i|i|i|i|ci|i]; cbn [ctor32] in Hc; try contradiction Hc; cbn [Execute.execute].
    all: try solve [ destruct i; cbn [ExecuteI.execute ExecuteM.execute]; unfold_primsR; noFUR ].
    all: try solve [ raiseR ].
    all: try solve [ unfold_primsR; noFUR ].
    destruct ci; cbn [MstU] in Hm; try (exfalso; apply Hm; exact I); cbn [ExecuteCSR.execute]; unfold_primsR; noFUR.
  Qed.

  Lemma NoFUR_leakage (i: Instruction) : NoFUR (leakage_of_instr getRegister i : M _).
  Proof.
    cbv [leakage_of_instr instr_leakage]. apply NoFUR_Bind; [ | intros; exact I ].
    destruct i as [i|i|i|i|i|i|i|i|ci|i]; try exact I; apply NoFUR_Bind; try (intros; exact I);
      destruct i; cbv [leakage_of_instr_I leakage_of_instr_M leakage_of_instr_I64 leakage_of_instr_M64];
      unfold_primsR; noFUR.
  Qed.

  Lemma presR_perm w c (k: unit -> M unit) : perm_trap User w c = true ->
    PresR (Bind (ExecuteCSR.checkPermissions w c) k).
  Proof.
    intros Hp s1 s2 PF PA Hu HR H.
    destruct HR as (Hb & Hm & Hc). pose proof (conj Hb (conj Hm Hc)) as HR.
    destruct s1 as [ [m mc] c1 md], s2 as [ [m2 mc2] c2 md2]. cbn [mpmode mpcsrs mpbase getMachine getMetrics] in Hu, Hb, Hm, Hc.
    subst m2. subst md2 md.
    cbv [ExecuteCSR.checkPermissions] in H |- *. cbv zeta in H |- *.
    rewrite sat_bind, sat_bind, sat_getPrivMode in H |- *. cbn [mpmode] in H |- *. cbn beta in H |- *.
    unfold perm_trap in Hp. rewrite Hp in H |- *. cbv [when] in H |- *.
    pose proof (TrapOnlyR_raiseI (A := unit) (ZToReg 0) (ZToReg 2) (ZToReg 0) _ _ _ PA HR H) as H2.
    exact (sat_weakenM _ _ _ _ _ (fun r s' (F: False) => match F with end) H2).
  Qed.

  Lemma presR_mret : PresR (Execute.execute (CSRInstruction Mret) : M unit).
  Proof.
    intros s1 s2 PF PA Hu HR H.
    destruct HR as (Hb & Hm & Hc). pose proof (conj Hb (conj Hm Hc)) as HR.
    destruct s1 as [ [m mc] c1 md], s2 as [ [m2 mc2] c2 md2]. cbn [mpmode mpcsrs mpbase getMachine getMetrics] in Hu, Hb, Hm, Hc.
    subst m2. subst md2 md.
    cbv [Execute.execute ExecuteCSR.execute] in H |- *.
    rewrite sat_bind, sat_getPrivMode in H |- *. cbn [mpmode] in H |- *. cbn beta in H |- *.
    rewrite sat_bind in H |- *. cbv [when] in H |- *. cbn [PrivMode_ltb encodePrivMode Z.ltb Z.compare] in H |- *.
    pose proof (TrapOnlyR_raiseI (A := unit) (ZToReg 0) (ZToReg 2) (ZToReg 0) _ _ _ PA HR H) as H2.
    exact (sat_weakenM _ _ _ _ _ (fun r s' (F: False) => match F with end) H2).
  Qed.

  Lemma PresR_exec (i: Instruction) : ctor32 i ->
    (MstU i -> exists ci, i = CSRInstruction ci /\ 0 <= csr_addr_of ci < 4096) ->
    PresR (Execute.execute i : M unit).
  Proof.
    intros Hct Hr. destruct i as [i|i|i|i|i|i|i|i|ci|i]; cbn [ctor32] in Hct; try contradiction Hct;
      try (match goal with |- PresR (Execute.execute ?j) => exact (PresR_NoFUR _ (NoFUR_execute j Hct (fun H => H))) end).
    destruct ci; try (match goal with |- PresR (Execute.execute ?j) => exact (PresR_NoFUR _ (NoFUR_execute j Hct (fun H => H))) end).
    all: try exact presR_mret.
    all: destruct (Hr I) as (ci & E & Hc); injection E as <-; cbn [csr_addr_of] in Hc;
      cbn [Execute.execute ExecuteCSR.execute]; apply presR_perm; apply (perm_user (Hw := Hw)); exact Hc.
  Qed.

  Lemma PresR_rest (v: bits (8 * Z.of_nat 4)) :
    PresR (leakage_event <- leakage_of_instr getRegister (decode RV32IM (Zmod.unsigned v));
           leakEvent leakage_event;; execute (decode RV32IM (Zmod.unsigned v));; endCycleNormal : M unit).
  Proof.
    apply PresR_Bind; [apply PresR_NoFUR, NoFUR_leakage | intros le].
    apply PresR_Bind; [ | intros _ ].
    { apply PresR_NoFUR. cbv [leakEvent MetricMaterializeWithLeakage]. cbn [NoFUR fst snd okRc]. left. split; [exact I | intros; exact I]. }
    apply PresR_Bind; [ exact (PresR_exec _ (ctor32_decode _) (csr_range_dec (width := width) _)) | intros _ ].
    apply PresR_NoFUR. cbv [endCycleNormal MetricMaterialize]. cbn [NoFUR fst snd okRc]. left. split; [exact I | intros; exact I].
  Qed.

  Theorem run1_rel (s1 s2: MPrivMachine) PF PA :
    mpmode s1 = User -> RelS s1 s2 -> mcomp_sat_priv (run1 RV32IM : M unit) s1 PF PA ->
    mcomp_sat_priv (run1 RV32IM : M unit) s2 (fun r t2 => exists t1, PF r t1 /\ RelS t1 t2 /\ mpmode t1 = User)
                                            (fun t2 => exists t1, PA t1 /\ RelS t1 t2).
  Proof.
    intros Hu HR H. destruct HR as (Hb & Hm & Hc).
    destruct s1 as [ [ [regs pc npc mem xa lg tr] mc] c1 md], s2 as [ [m2 mc2] c2 md2].
    cbn [mpbase mpmode mpcsrs getMachine getMetrics] in Hu, Hb, Hm, Hc. subst m2. subst md2 md.
    cbv [run1] in H |- *.
    cbv [Bind free.Monad_free getPC leakEvent loadWord MetricMaterialize MetricMaterializeWithLeakage RVP] in H |- *.
    cbn [free.bind] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv interpret_action snd pbase] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv interpret_action snd pbase] in H |- *.
    cbv [Machine.loadWord MetricMaterialize] in H |- *. cbn [free.bind getPc getMachine mpbase] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv snd pbase pcsrs pmode] in H |- *.
    cbn [mpcsrs mpmode rewrap withBase pcsrs pmode] in H |- *.
    rewrite <- (gate_rel c1 c2 Fetch _ _ _ Hc).
    revert H. destruct (pmp_gate _ c1 User _ _ _) eqn:Eg; intro H.
    - eapply interpret_action_anyA; [exact I|].
      eapply interpret_action_weaken_post; [ | | exact H ].
      + intros v b' Hv.
        pose proof (PresR_rest v) as HRest.
        refine (HRest _ _ _ _ _ _ Hv); [ reflexivity | exact (conj eq_refl (conj eq_refl Hc)) ].
      + intros b' Hb'. exact Hb'.
    - eexists. refine (conj H _).
      pose proof Hc as H0. unfold CsrRel, erase in H0. destruct c1, c2. cbn in H0. injection H0 as. subst.
      cbv [RelS]. cbn [mpbase mpcsrs mpmode]. refine (conj eq_refl (conj eq_refl _)).
      apply CsrRel_pmp_fault_final. exact Hc.
  Qed.

  (** Transport d'une phase utilisateur entière : mêmes machines, CSR reliés. *)
  Lemma ut_csr s1 P : UT s1 P -> forall s2, RelS s1 s2 ->
    UT s2 (fun t2 => exists t1, P t1 /\ RelS t1 t2).
  Proof.
    unfold UT. induction 1 as [s1 P HP | s1 P mid Hs Hmid IH]; intros s2 HR.
    - apply runsToNonDet.runsToDone. exists s1. exact (conj HP HR).
    - refine (runsToNonDet.runsToStep UStep s2 _ (fun t2 => exists t1, mid t1 /\ RelS t1 t2) _ _).
      + destruct Hs as [Hu Hsat]. split.
        * rewrite <- (proj1 (proj2 HR)). exact Hu.
        * pose proof (run1_rel s1 s2 _ _ Hu HR Hsat) as H1.
          eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact H1 ].
          -- intros v s' (t1 & Hm & HR1 & _). exists t1. exact (conj Hm HR1).
          -- intros s' (t1 & Hm & HR1). exists t1. exact (conj Hm HR1).
      + intros s2' (t1 & Hm1 & HR1). exact (IH t1 Hm1 s2' HR1).
  Qed.
End UCR.
