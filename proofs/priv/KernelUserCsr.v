(** * Interruptions, palier 3 : un pas du mode U ne change ni les CSR ni le mode, sauf par un trap.

    [UInv C s] : [s] est en mode U et ses CSR valent [C].  [run1_ucsr] : depuis un tel état, toute issue normale de
    [run1] vérifie encore [UInv C], toute issue de trap est en mode M.  Sert à suivre les CSR le long d'une dérivation
    [UT] (un point interrompu a les CSR de la phase).
    - [NoFU m] : [m] n'appelle ni [SetCSRField] ni [SetPrivMode], sauf dans un sous-terme qui ne finit que par un trap
      ([TrapOnly], par exemple [raiseExceptionWithInfo]) ;
    - les instructions CSR : en mode U, [checkPermissions] lève toujours une instruction illégale (aucun CSR de niveau U
      dans [csr_exists] ; [ucond_true], par calcul sur les 4 096 adresses). *)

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
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelUT processor.KernelMie processor.KernelMieRun processor.KernelPhase.
Import ListNotations.

Local Open Scope Z_scope.

Section UCsr.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Definition UInv (C: PrivRegs) (s: MPrivMachine) : Prop := mpmode s = User /\ mpcsrs s = C.
  Definition PU (C: PrivRegs) (s: PrivMachine) : Prop := pmode s = User /\ pcsrs s = C.

  Definition okU (p: riscv_primitive) : Prop :=
    match p with
    | SetCSRField _ _ | SetPrivMode _ => False
    | _ => True
    end.

  (** Un calcul qui ne finit que par un trap, dont l'état d'arrivée est en mode M. *)
  Definition TrapOnly {A} (m: M A) : Prop :=
    forall s (PF: A -> MPrivMachine -> Prop) PA, mcomp_sat_priv m s PF PA ->
      mcomp_sat_priv m s (fun _ _ => False) (fun t => PA t /\ mpmode t = Machine).

  Fixpoint NoFU {A} (m: M A) : Prop :=
    match m with
    | free.act a k => (okU (snd a) /\ forall r, NoFU (k r)) \/ TrapOnly (free.act a k)
    | free.ret _ => True
    end.

  Definition NotEarly (a: riscv_primitive) : Prop := match a with EndCycleEarly _ => False | _ => True end.

  Lemma interpret_action_anyA a b postF postA postA' :
    NotEarly a -> interpret_action a b postF postA -> interpret_action a b postF postA'.
  Proof. intros Hn H. destruct a; cbn [NotEarly] in Hn; try contradiction; cbn [interpret_action] in H |- *; exact H. Qed.

  Lemma interpret_priv_ucsr C a (s: PrivMachine) postF postA :
    okU a -> PU C s -> interpret_priv a s postF postA ->
    interpret_priv a s (fun r s' => postF r s' /\ PU C s') (fun s' => postA s' /\ pmode s' = Machine).
  Proof.
    intros Hok HI H. destruct s as [b cs md].
    destruct a; cbn [interpret_priv pcsrs pmode pbase okU PU] in H, Hok, HI |- *;
      try first
        [ contradiction
        | (destruct (regs_get cs _); [ exact (conj H HI) | contradiction ])
        | (destruct H as [Hok' H]; exact (conj Hok' (conj H eq_refl)))
        | (destruct (pmp_gate _ cs md _ _ _);
           [ (eapply interpret_action_anyA; [exact I|];
              eapply interpret_action_weaken_post; [ | | exact H ];
              [ intros r b' Hp; exact (conj Hp HI) | intros b' Hp; exact Hp ])
           | exact (conj H eq_refl) ])
        | exact (conj H HI)
        | (eapply interpret_action_anyA; [exact I|];
           eapply interpret_action_weaken_post; [ | | exact H ];
           [ intros r b' Hp; exact (conj Hp HI) | intros b' Hp; exact Hp ]) ].
  Qed.

  Lemma sat_ucsr {A} (m: M A) :
    forall C (s: MPrivMachine) (PF: A -> MPrivMachine -> Prop) PA,
    NoFU m -> UInv C s -> mcomp_sat_priv m s PF PA ->
    mcomp_sat_priv m s (fun r s' => PF r s' /\ UInv C s') (fun s' => PA s' /\ mpmode s' = Machine).
  Proof.
    induction m as [a k IH | x]; intros C s PF PA Hn HI H.
    - cbn [NoFU] in Hn. destruct Hn as [[Ha Hk] | Hab].
      + cbv [mcomp_sat_priv free.interpret] in H |- *.
        cbn [free.interpret_fix free.interpret_body] in H |- *.
        cbv [interp_action_priv] in H |- *.
        pose proof (interpret_priv_ucsr C (snd a) (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) _ _ Ha HI H) as H2.
        eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact H2 ].
        * intros r p (Hp & Hp2). exact (IH r C (rewrap a s p) PF PA (Hk r) Hp2 Hp).
        * intros p (Hp & Hp2). exact (conj Hp Hp2).
      + pose proof (Hab s PF PA H) as H2.
        exact (sat_weakenM _ _ _ _ _ (fun r s' (F: False) => match F with end) H2).
    - exact (conj H HI).
  Qed.

  (** ** [raiseExceptionWithInfo] ne finit que par un trap *)
  Lemma TrapOnly_raiseI {A} (x y z: word) : TrapOnly (raiseExceptionWithInfo x y z : M A).
  Proof.
    intros [ [m mc] cs md] PF PA H.
    pose proof (elim_raise_regs x y z m mc cs md PF PA H) as [Htr Hpa].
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
    exact (conj Htr (conj Hpa eq_refl)).
  Qed.

  Lemma TrapOnly_bind {A B} (m: M A) (f: A -> M B) : TrapOnly m -> TrapOnly (free.bind m f).
  Proof.
    intros Hm s PF PA H. apply sat_bindM in H. apply sat_bindM.
    pose proof (Hm s _ PA H) as H1.
    exact (sat_weakenM _ _ _ _ _ (fun r s' (F: False) => match F with end) H1).
  Qed.

  Lemma NoFU_of_TrapOnly {A} (m: M A) : TrapOnly m -> NoFU m.
  Proof. destruct m; cbn [NoFU]; [intros H; right; exact H | intros; exact I]. Qed.

  Lemma NoFU_bind {A B} (m: M A) (f: A -> M B) : NoFU m -> (forall x, NoFU (f x)) -> NoFU (free.bind m f).
  Proof.
    induction m as [a k IH | x]; intros Hm Hf; cbn [free.bind NoFU] in *.
    - destruct Hm as [[Ha Hk] | Hab].
      + left. split; [exact Ha|]. intros r. exact (IH r (Hk r) Hf).
      + right. exact (TrapOnly_bind (free.act a k) f Hab).
    - exact (Hf x).
  Qed.

  Lemma NoFU_Bind {A B} (m: M A) (f: A -> M B) : NoFU m -> (forall x, NoFU (f x)) -> NoFU (Bind m f).
  Proof. exact (NoFU_bind m f). Qed.
  Lemma NoFU_if {A} (b: bool) (x y: M A) : NoFU x -> NoFU y -> NoFU (if b then x else y).
  Proof. destruct b; auto. Qed.
  Lemma NoFU_when (b: bool) (m: M unit) : NoFU m -> NoFU (when b m).
  Proof. intros H. destruct b; [exact H | exact I]. Qed.

  Ltac leftmost_raiseU X := lazymatch X with
    | free.bind ?m _ => leftmost_raiseU m
    | Bind ?m _ => leftmost_raiseU m
    | raiseException _ _ => idtac
    | raiseExceptionWithInfo _ _ _ => idtac
    end.
  Ltac trapsU := lazymatch goal with
    | |- TrapOnly (free.bind _ _) => apply TrapOnly_bind; trapsU
    | |- TrapOnly (Bind _ _) => apply TrapOnly_bind; trapsU
    | |- TrapOnly (raiseException _ _) => exact (TrapOnly_raiseI _ _ _)
    | |- TrapOnly (raiseExceptionWithInfo _ _ _) => exact (TrapOnly_raiseI _ _ _)
    end.
  Ltac raiseU := lazymatch goal with
    | |- NoFU ?X => leftmost_raiseU X; apply NoFU_of_TrapOnly; trapsU
    end.
  Ltac noFU := repeat (first [ exact I | raiseU
                            | progress cbn [NoFU okU fst snd free.bind] | progress cbv [Return Bind free.Monad_free]
                            | (left; split; [exact I|]) | intro | apply NoFU_if | destruct_one_match ]).
  Ltac unfold_primsU := cbv [Bind Return free.Monad_free when translate DefaultRiscvState
      getRegister setRegister loadByte loadHalf loadWord loadDouble storeByte storeHalf storeWord storeDouble getPC setPC
      getCSRField setCSRField getPrivMode setPrivMode endCycleEarly endCycleNormal makeReservation clearReservation
      checkReservation MetricMaterialize fence getXLEN]; cbn [free.bind].


  (** ** Les instructions sans écriture de CSR ni changement de mode (hors traps) *)
  Definition MstU (i: Instruction) : Prop :=
    match i with
    | CSRInstruction (Csrrw _ _ _) | CSRInstruction (Csrrs _ _ _) | CSRInstruction (Csrrc _ _ _)
    | CSRInstruction (Csrrwi _ _ _) | CSRInstruction (Csrrsi _ _ _) | CSRInstruction (Csrrci _ _ _)
    | CSRInstruction Mret => True
    | _ => False
    end.

  Lemma NoFU_execute (i: Instruction) : ~ MstU i -> NoFU (Execute.execute i : M unit).
  Proof.
    intros Hm. destruct i as [i|i|i|i|i|i|i|i|ci|i]; cbn [Execute.execute].
    all: try solve [ destruct i; cbn [ExecuteI.execute ExecuteM.execute ExecuteI64.execute ExecuteM64.execute]; unfold_primsU; noFU ].
    all: try solve [ raiseU ].
    all: try solve [ unfold_primsU; noFU ].
    destruct ci; cbn [MstU] in Hm; try (exfalso; apply Hm; exact I); cbn [ExecuteCSR.execute]; unfold_primsU; noFU.
  Qed.

  Lemma NoFU_leakage (i: Instruction) : NoFU (leakage_of_instr getRegister i : M _).
  Proof.
    cbv [leakage_of_instr instr_leakage]. apply NoFU_Bind; [ | intros; exact I ].
    destruct i as [i|i|i|i|i|i|i|i|ci|i]; try exact I; apply NoFU_Bind; try (intros; exact I);
      destruct i; cbv [leakage_of_instr_I leakage_of_instr_M leakage_of_instr_I64 leakage_of_instr_M64];
      unfold_primsU; noFU.
  Qed.

  (** ** Conservation par un calcul quelconque *)
  Definition PresU {A} (m: M A) : Prop :=
    forall C s (PF: A -> MPrivMachine -> Prop) PA, UInv C s -> mcomp_sat_priv m s PF PA ->
      mcomp_sat_priv m s (fun r s' => PF r s' /\ UInv C s') (fun s' => PA s' /\ mpmode s' = Machine).

  Lemma PresU_NoFU {A} (m: M A) : NoFU m -> PresU m.
  Proof. intros Hn C s PF PA HI H. exact (sat_ucsr m C s PF PA Hn HI H). Qed.

  Lemma PresU_bind {A B} (m: M A) (f: A -> M B) : PresU m -> (forall x, PresU (f x)) -> PresU (free.bind m f).
  Proof.
    intros Hm Hf C s PF PA HI H. apply sat_bindM in H. apply sat_bindM.
    pose proof (Hm C s _ PA HI H) as H1.
    eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact H1 ].
    - intros x s' [Hx HI']. exact (Hf x C s' PF PA HI' Hx).
    - intros s' Hs'. exact Hs'.
  Qed.
  Lemma PresU_Bind {A B} (m: M A) (f: A -> M B) : PresU m -> (forall x, PresU (f x)) -> PresU (Bind m f).
  Proof. exact (PresU_bind m f). Qed.

  (** En mode U, [checkPermissions] lève toujours : aucun CSR de niveau U n'existe. *)
  Definition ucond (c: Z) : bool :=
    orb (PrivMode_ltb User (decodePrivMode (bitSlice c 8 10))) (negb (ExecuteCSR.csr_exists c)).
  Lemma ucond_all : forallb (fun n => ucond (Z.of_nat n)) (seq 0 4096) = true.
  Proof. vm_compute. reflexivity. Qed.

  Lemma perm_user c w : 0 <= c < 4096 -> perm_trap User w c = true.
  Proof.
    intros Hc. assert (U : ucond c = true).
    { pose proof ucond_all as A. rewrite forallb_forall in A. specialize (A (Z.to_nat c)).
      rewrite Z2Nat.id in A by lia. apply A. apply in_seq. lia. }
    unfold ucond in U. unfold perm_trap. apply Bool.orb_true_iff in U as [U|U].
    - rewrite U. reflexivity.
    - rewrite U. apply Bool.orb_true_r.
  Qed.

  Lemma presU_perm w c (k: unit -> M unit) : perm_trap User w c = true ->
    PresU (Bind (ExecuteCSR.checkPermissions w c) k).
  Proof.
    intros Hp C s PF PA [Hmd Hcs] H.
    destruct s as [ [m mc] cs md]. cbn [mpmode mpcsrs] in Hmd, Hcs. subst md cs.
    cbv [ExecuteCSR.checkPermissions] in H |- *. cbv zeta in H |- *.
    rewrite sat_bind, sat_bind, sat_getPrivMode in H |- *. cbn [mpmode] in H |- *. cbn beta in H |- *.
    unfold perm_trap in Hp. rewrite Hp in H |- *. cbv [when] in H |- *.
    pose proof (TrapOnly_raiseI (A := unit) (ZToReg 0) (ZToReg 2) (ZToReg 0) _ _ PA H) as H2.
    exact (sat_weakenM _ _ _ _ _ (fun r s' (F: False) => match F with end) H2).
  Qed.

  Lemma presU_mret : PresU (Execute.execute (CSRInstruction Mret) : M unit).
  Proof.
    intros C s PF PA [Hmd Hcs] H.
    destruct s as [ [m mc] cs md]. cbn [mpmode mpcsrs] in Hmd, Hcs. subst md cs.
    cbv [Execute.execute ExecuteCSR.execute] in H |- *.
    rewrite sat_bind, sat_getPrivMode in H |- *. cbn [mpmode] in H |- *. cbn beta in H |- *.
    rewrite sat_bind in H |- *. cbv [when] in H |- *. cbn [PrivMode_ltb encodePrivMode Z.ltb Z.compare] in H |- *.
    pose proof (TrapOnly_raiseI (A := unit) (ZToReg 0) (ZToReg 2) (ZToReg 0) _ _ PA H) as H2.
    exact (sat_weakenM _ _ _ _ _ (fun r s' (F: False) => match F with end) H2).
  Qed.

  Lemma PresU_exec (i: Instruction) :
    (MstU i -> exists ci, i = CSRInstruction ci /\ 0 <= csr_addr_of ci < 4096) ->
    PresU (Execute.execute i : M unit).
  Proof.
    intros Hr. destruct i as [i|i|i|i|i|i|i|i|ci|i];
      try (match goal with |- PresU (Execute.execute ?j) => exact (PresU_NoFU _ (NoFU_execute j (fun H => H))) end).
    destruct ci; try (match goal with |- PresU (Execute.execute ?j) => exact (PresU_NoFU _ (NoFU_execute j (fun H => H))) end).
    all: try exact presU_mret.
    all: destruct (Hr I) as (ci & E & Hc); injection E as <-; cbn [csr_addr_of] in Hc;
      cbn [Execute.execute ExecuteCSR.execute]; apply presU_perm; apply perm_user; exact Hc.
  Qed.


  (** ** Un pas complet *)
  Lemma csr_range_dec (z: Z) :
    MstU (decode RV32IM z) -> exists ci, decode RV32IM z = CSRInstruction ci /\ 0 <= csr_addr_of ci < 4096.
  Proof.
    intros Hm. destruct (riscv.Proofs.VerifyDecode.verify_decode RV32IM z eq_refl) as [Hv | Hinv].
    - destruct (decode RV32IM z) as [i|i|i|i|i|i|i|i|ci|i] eqn:E; cbn [MstU] in Hm; try contradiction.
      all: exists ci; split; [reflexivity | exact (csr_range_of_verify (width := width) ci Hv)].
    - rewrite Hinv in Hm. cbn [MstU] in Hm. contradiction.
  Qed.

  Lemma PresU_rest (v: bits (8 * Z.of_nat 4)) :
    PresU (leakage_event <- leakage_of_instr getRegister (decode RV32IM (Zmod.unsigned v));
           leakEvent leakage_event;; execute (decode RV32IM (Zmod.unsigned v));; endCycleNormal : M unit).
  Proof.
    apply PresU_Bind; [apply PresU_NoFU, NoFU_leakage | intros le].
    apply PresU_Bind; [ | intros _ ].
    { apply PresU_NoFU. cbv [leakEvent MetricMaterializeWithLeakage]. cbn [NoFU fst snd okU]. left. split; [exact I | intros; exact I]. }
    apply PresU_Bind; [ exact (PresU_exec _ (csr_range_dec _)) | intros _ ].
    apply PresU_NoFU. cbv [endCycleNormal MetricMaterialize]. cbn [NoFU fst snd okU]. left. split; [exact I | intros; exact I].
  Qed.

  (** Depuis un état U, une issue normale de [run1] garde les CSR et le mode ; une issue de trap est en mode M. *)
  Theorem run1_ucsr C (s: MPrivMachine) PF PA :
    UInv C s -> mcomp_sat_priv (run1 RV32IM : M unit) s PF PA ->
    mcomp_sat_priv (run1 RV32IM : M unit) s (fun r s' => PF r s' /\ UInv C s') (fun s' => PA s' /\ mpmode s' = Machine).
  Proof.
    intros HI H. destruct s as [ [ [regs pc npc mem xa lg tr] mc] cs md].
    cbv [run1] in H |- *.
    cbv [Bind free.Monad_free getPC leakEvent loadWord MetricMaterialize MetricMaterializeWithLeakage RVP] in H |- *.
    cbn [free.bind] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv interpret_action snd pbase] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv interpret_action snd pbase] in H |- *.
    cbv [Machine.loadWord MetricMaterialize] in H |- *. cbn [free.bind getPc getMachine mpbase] in H |- *.
    rewrite sat_actM in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv snd pbase pcsrs pmode] in H |- *.
    destruct (pmp_gate _ _ _ _ _ _).
    - eapply interpret_action_anyA; [exact I|].
      eapply interpret_action_weaken_post; [ | | exact H ].
      + intros v b' Hv. apply (PresU_rest v); [exact HI | exact Hv].
      + intros b' Hb'. exact Hb'.
    - exact (conj H eq_refl).
  Qed.

End UCsr.
