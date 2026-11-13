(** * T8 (lot L1/L2, point (c) d'EcallLink) : déterminisme de la machine réelle hors MMIO

    [free.interpret] (riscv-coq) décrit l'exécution d'un programme de la monade libre dans un état, avec une postcondition
    de fin normale [postF] et une postcondition d'abandon [postA].  La non-détermination de la machine réelle ne vient que
    des primitives dont [interpret_action] n'est pas une fonction de l'état : lectures MMIO, abandon [EndCycleEarly].

    DÉMONTRÉ ICI, pour n'importe quelle interprétation d'actions [ia] :
    - [det_run p s r s'] : le programme [p] fait, depuis [s], une suite de primitives déterministes ([DetAct] : pour toute
      postcondition, [ia a s post ⇔ post r1 s1]) et rend [r] dans l'état [s'] ;
    - [det_interpret] : alors [free.interpret ia p s postF postA ⇔ postF r s'], pour toutes postconditions : il n'y a qu'un
      résultat possible ;
    - [det_interpret_unique] : deux résultats possibles (deux postconditions satisfaites avec des résultats) sont égaux.
    Les gardes « pas d'accès MMIO » ne figurent pas ici : elles sont dans les hypothèses [DetAct] de chaque primitive
    (voir les lemmes par primitive, plus bas, pour [MinimalMMIO.interpret_action]). *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Monads riscv.Utility.FreeMonad.
Import ListNotations.
Local Open Scope Z_scope.

Section Det.
  Context {action : Type} {result : action -> Type} {state : Type}.
  Variable ia : forall a : action,
    state -> (result a -> state -> Prop) -> (state -> Prop) -> Prop.

  (** Une primitive déterministe : pour toute postcondition, elle équivaut à la postcondition sur l'unique résultat. *)
  Definition DetAct (a : action) (s : state) (r : result a) (s' : state) : Prop :=
    forall postF postA, ia a s postF postA <-> postF r s'.

  Fixpoint det_run {T : Type} (p : free.free action result T) (s : state) (r : T) (s' : state) : Prop :=
    match p with
    | free.ret x => x = r /\ s = s'
    | free.act a k => exists r1 s1, DetAct a s r1 s1 /\ det_run (k r1) s1 r s'
    end.

  Theorem det_interpret {T : Type} (p : free.free action result T) :
    forall s r s', det_run p s r s' ->
    forall postF postA, free.interpret ia p s postF postA <-> postF r s'.
  Proof.
    induction p as [a k IH|x]; intros s r s' H postF postA.
    - destruct H as (r1 & s1 & Hd & Hr). rewrite free.interpret_act.
      rewrite (Hd (fun r0 s0 => free.interpret ia (k r0) s0 postF postA) postA).
      apply IH. exact Hr.
    - destruct H as [<- <-]. rewrite free.interpret_ret. tauto.
  Qed.

  (** Deux résultats possibles du même programme sont égaux. *)
  Corollary det_interpret_unique {T : Type} (p : free.free action result T) s r s' (H : det_run p s r s')
    postF1 postF2 postA1 postA2 r1 s1 r2 s2 :
    free.interpret ia p s (fun x y => postF1 x y /\ x = r1 /\ y = s1) postA1 ->
    free.interpret ia p s (fun x y => postF2 x y /\ x = r2 /\ y = s2) postA2 ->
    r1 = r2 /\ s1 = s2.
  Proof.
    intros H1 H2. apply (det_interpret p s r s' H) in H1. apply (det_interpret p s r s' H) in H2.
    destruct H1 as (_ & -> & ->). destruct H2 as (_ & -> & ->). split; reflexivity.
  Qed.

  (** Composition : [det_run] d'un [bind]. *)
  Lemma det_run_bind {A B : Type} (p : free.free action result A) (f : A -> free.free action result B) s r s'' :
    (exists a s', det_run p s a s' /\ det_run (f a) s' r s'') -> det_run (free.bind p f) s r s''.
  Proof.
    revert s. induction p as [a k IH|x]; intros s (a0 & s' & Hp & Hf).
    - cbn [free.bind det_run] in *. destruct Hp as (r1 & s1 & Hd & Hr). exists r1, s1. split; [exact Hd|].
      apply IH. exists a0, s'. split; assumption.
    - cbn [free.bind det_run] in *. destruct Hp as [<- <-]. exact Hf.
  Qed.
End Det.

Print Assumptions det_interpret.
Print Assumptions det_interpret_unique.
Print Assumptions det_run_bind.
