(** * J4.1 : modèle d'exécution du noyau sur la plateforme privilégiée.

    [runs n s post] : n pas consécutifs de [run1] depuis [s], sans aucun trap (un trap est un échec),
    et l'état final vérifie [post].  Pour une instruction ordinaire (hors CSR, hors [mret]), un pas
    se ramène à un calcul sûr sur [MetricMinimalMMIO], donc aux lemmes de bedrock2
    ([compiler/RunInstruction.v]) : c'est [runs_step_embed].  Les pas CSR et [mret] sont l'objet
    de J4.2 et J4.3 (il faut les réciproques des lemmes d'élimination de [CsrSpec.v]).  Voir
    docs/j4-modele-noyau.md. *)

From Coq Require Import ZArith List.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.Decode.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricLogging.
Require Import processor.PmpSpec.
Require Import processor.PrivPlatform.

Local Open Scope Z_scope.

Section Kernel.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).

  (** n pas de [run1 iset], sans trap. *)
  Fixpoint runs (iset: InstructionSet) (n: nat) (s: MPrivMachine) (post: MPrivMachine -> Prop) : Prop :=
    match n with
    | O => post s
    | S k => mcomp_sat_priv (run1 iset : M unit) s (fun _ s' => runs iset k s' post) (fun _ => False)
    end.

  Lemma runs_O iset s post : runs iset 0 s post = post s.
  Proof. reflexivity. Qed.

  (** Composition : n puis m pas. *)
  Lemma runs_add iset n m s post :
    runs iset n s (fun s' => runs iset m s' post) -> runs iset (n + m) s post.
  Proof.
    revert s. induction n as [|k IH]; intros s H; [exact H|].
    cbn [runs Nat.add] in *.
    eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [| | exact H].
    - intros r s' Hs'. exact (IH s' Hs').
    - intros s' Hf. exact Hf.
  Qed.

  (** Un pas ordinaire : si [run1] est sûr sur [MetricMinimalMMIO] avec la postcondition « la suite
      s'exécute », il l'est sur la plateforme privilégiée, pourvu que la PMP permette tout. *)
  Lemma runs_step_embed iset k (b: MetricRiscvMachine) cs md post :
    (forall src at_ x n, pmp_gate src cs md at_ x n = true) ->
    free.interp interp_action (run1 iset : M unit) b
                (fun _ b' => runs iset k (mkMPrivMachine b' cs md) post) ->
    runs iset (S k) (mkMPrivMachine b cs md) post.
  Proof.
    intros Hpmp H. cbn [runs].
    eapply mcomp_sat_embed; [exact Hpmp | | exact H].
    intros r b' Hb'. exact Hb'.
  Qed.
End Kernel.
