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
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelUT processor.KernelMie processor.KernelMieRun.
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
           [ (eapply interpret_action_weaken_post; [ | | exact H ];
              [ intros r b' Hp; exact (conj Hp HI) | intros b' Hp; exact (conj Hp eq_refl) ])
           | exact (conj H eq_refl) ])
        | exact (conj H HI)
        | (eapply interpret_action_weaken_post; [ | | exact H ];
           [ intros r b' Hp; exact (conj Hp HI) | intros b' Hp; exact (conj Hp eq_refl) ]) ].
    all: match goal with |- ?g => idtac "RESTE" g end. all: match goal with H: _ |- _ => idtac "H" H end.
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
End UCsr.
