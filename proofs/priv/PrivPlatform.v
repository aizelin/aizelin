(** * Plateforme « privilégiée » : MinimalMMIO + fichier de CSR + mode + fin de cycle anticipée.

    J3b/A, étape de cadrage (voir docs/j3b-zicsr-traps.md).

    Idée : ne pas toucher à [RiscvMachine] ni à la plateforme [MinimalMMIO], dont dépendent tous
    les théorèmes du compilateur bedrock2. On enveloppe l'état de [MinimalMMIO] dans un état
    plus riche ([PrivMachine]) et on interprète les primitives ainsi :
    - les primitives de CSR, de mode et la fin de cycle anticipée ([EndCycleEarly], c'est-à-dire
      un trap) sont traitées ici ;
    - toutes les autres sont déléguées telles quelles à [MinimalMMIO.interpret_action].

    Lemme central ([mcomp_sat_embed]) : un calcul qui est sûr sur [MinimalMMIO] (donc qui
    n'utilise ni CSR ni mode ni trap, car [MinimalMMIO] les rejette) l'est aussi sur
    [PrivMachine], avec les mêmes postconditions, quel que soit le fichier de CSR et le mode.
    C'est ce qui permet de brancher un processeur qui sait gérer des traps sur le théorème du
    compilateur, qui parle de [MinimalMMIO]. *)

From Coq Require Import ZArith List.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.LeakageOfInstr.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.CSRField.
Require Import riscv.Spec.CSRFile.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Platform.MinimalMMIO.
Import ListNotations.

Section Priv.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.

  Record PrivMachine := mkPrivMachine {
    pbase: RiscvMachine;       (* registres, pc, mémoire, journal MMIO : comme MinimalMMIO *)
    pcsrs: CSRFile;            (* champs de CSR pris en charge ; un champ absent est refusé *)
    pmode: PrivMode;
  }.

  Definition withBase(b: RiscvMachine)(s: PrivMachine): PrivMachine :=
    mkPrivMachine b s.(pcsrs) s.(pmode).

  (** Une fin de cycle anticipée est un trap : l'état final est celui où le PC a déjà été
      redirigé (par [raiseExceptionWithInfo]) ; on y applique [updatePc], comme MinimalMMIO. *)
  Definition interpret_priv (a: riscv_primitive) (s: PrivMachine) :
    (primitive_result a -> PrivMachine -> Prop) -> (PrivMachine -> Prop) -> Prop :=
    match a return ((primitive_result a -> PrivMachine -> Prop) -> (PrivMachine -> Prop) -> Prop) with
    | GetCSRField f => fun postF postA =>
        match map.get s.(pcsrs) f with
        | Some v => postF v s
        | None => False
        end
    | SetCSRField f v => fun postF postA =>
        match map.get s.(pcsrs) f with
        | Some _ => postF tt (mkPrivMachine s.(pbase) (map.put s.(pcsrs) f v) s.(pmode))
        | None => False
        end
    | GetPrivMode => fun postF postA => postF s.(pmode) s
    | SetPrivMode m => fun postF postA =>
        postF tt (mkPrivMachine s.(pbase) s.(pcsrs) m)
    | EndCycleEarly _ => fun postF postA =>
        postA (withBase (MinimalMMIO.updatePc s.(pbase)) s)
    | a0 => fun postF postA =>
        interpret_action a0 s.(pbase)
          (fun r b => postF r (withBase b s))
          (fun b => postA (withBase b s))
    end.

  Lemma interpret_priv_weaken_post a (postF1 postF2: _ -> _ -> Prop) (postA1 postA2: _ -> Prop):
    (forall r s, postF1 r s -> postF2 r s) ->
    (forall s, postA1 s -> postA2 s) ->
    forall s, interpret_priv a s postF1 postA1 -> interpret_priv a s postF2 postA2.
  Proof.
    intros HF HA s H.
    destruct a; cbn [interpret_priv] in *;
      try solve [destruct (map.get s.(pcsrs) _); eauto];
      try solve [eauto];
      (eapply interpret_action_weaken_post; [| |exact H]; eauto).
  Qed.

  (** Lemme d'enfouissement, pour une primitive. *)
  Lemma interpret_embed a (b: RiscvMachine) cs md
        (postF: primitive_result a -> RiscvMachine -> Prop)
        (PostF: primitive_result a -> PrivMachine -> Prop) PostA :
    (forall r b', postF r b' -> PostF r (mkPrivMachine b' cs md)) ->
    interpret_action a b postF (fun _ => False) ->
    interpret_priv a (mkPrivMachine b cs md) PostF PostA.
  Proof.
    intros HF H.
    destruct a; cbn [interpret_priv];
      try (cbn [interpret_action] in H; contradiction);
      (eapply interpret_action_weaken_post; [intros; eauto | intros ? Hf; exact (False_rect _ Hf) | exact H]).
  Qed.

  (** Lemme d'enfouissement, pour un calcul complet : monade libre. *)
  Lemma interpret_embed_free {T} (p: free riscv_primitive primitive_result T)
        (b: RiscvMachine) cs md
        (postF: T -> RiscvMachine -> Prop) (PostF: T -> PrivMachine -> Prop) PostA :
    (forall r b', postF r b' -> PostF r (mkPrivMachine b' cs md)) ->
    free.interpret interpret_action p b postF (fun _ => False) ->
    free.interpret interpret_priv p (mkPrivMachine b cs md) PostF PostA.
  Proof.
    revert b. induction p as [a k IH | x]; intros b HF Hi.
    - cbv [free.interpret] in Hi |- *.
      cbn [free.interpret_fix free.interpret_body] in Hi |- *.
      eapply interpret_embed; [|exact Hi].
      intros r b' Hb'. eapply IH; [exact HF | exact Hb'].
    - exact (HF _ _ Hi).
  Qed.

End Priv.

(** * Version avec métriques : la plateforme sur laquelle le pont processeur est énoncé.

    Le théorème de pont de [KamiRiscvStep.v] et le théorème du compilateur parlent de
    [MetricMinimalMMIO] (état [MetricRiscvMachine], actions = couples (mise à jour des métriques,
    primitive)), pas de [MinimalMMIO] nu.  On refait donc l'enveloppe au-dessus de cette version :
    même idée, mêmes lemmes. *)
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Spec.Primitives.

Section MetricPriv.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).

  Record MPrivMachine := mkMPrivMachine {
    mpbase: MetricRiscvMachine;
    mpcsrs: CSRFile;
    mpmode: PrivMode;
  }.

  Definition interp_action_priv (a: (MetricLog -> MetricLog) * riscv_primitive)
             (s: MPrivMachine) (post: primitive_result (snd a) -> MPrivMachine -> Prop) : Prop :=
    interpret_priv (snd a) (mkPrivMachine s.(mpbase).(getMachine) s.(mpcsrs) s.(mpmode))
      (fun r p => post r (mkMPrivMachine
                            (mkMetricRiscvMachine p.(pbase) (fst a s.(mpbase).(getMetrics)))
                            p.(pcsrs) p.(pmode)))
      (fun _ => False).

  (** [mcomp_sat] de la plateforme privilégiée avec métriques. *)
  Definition mcomp_sat_priv {A} (m: M A) (s: MPrivMachine)
             (post: A -> MPrivMachine -> Prop) : Prop :=
    free.interp interp_action_priv m s post.

  (** Lemme d'enfouissement : un calcul sûr sur [MetricMinimalMMIO] l'est sur la plateforme
      privilégiée avec métriques, avec les mêmes postconditions (à CSR et mode près, qui ne
      changent pas). *)
  Lemma mcomp_sat_embed {A} (m: M A) (b: MetricRiscvMachine) cs md
        (postF: A -> MetricRiscvMachine -> Prop) (PostF: A -> MPrivMachine -> Prop) :
    (forall r b', postF r b' -> PostF r (mkMPrivMachine b' cs md)) ->
    free.interp interp_action m b postF ->
    mcomp_sat_priv m (mkMPrivMachine b cs md) PostF.
  Proof.
    revert b. induction m as [a k IH | x]; intros b HF Hi.
    - cbv [mcomp_sat_priv free.interp] in Hi |- *.
      cbn [free.interp_fix free.interp_body] in Hi |- *.
      cbv [interp_action interp_action_priv] in Hi |- *.
      cbn [mpbase mpcsrs mpmode getMachine getMetrics].
      eapply interpret_embed; [| exact Hi].
      intros r b' Hb'. eapply IH; [exact HF | exact Hb'].
    - exact (HF _ _ Hi).
  Qed.

End MetricPriv.
