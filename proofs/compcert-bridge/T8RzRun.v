(** * T8 : [Rz] le long d'un segment d'instructions de riscv-coq ([stepsEc])

    DÉMONTRÉ.
    - [ia_mono], [run_mono], [step_mono] : [T8Sim.step] est monotone en sa postcondition (induction sur la monade libre).
    - [Rz_stepsEc] : si chaque instruction entière du segment [l] conserve [Rz] ([StepRz], fourni par T8RzStep.v) et si
      [Rz s], alors [stepsEc addr m w l s Q] entraîne [stepsEc addr m w l s (Q /\ Rz)].  À l'[ecall], [Rz] de l'état
      d'arrivée vient du contrat ([ecall_contract_at], premier conjoint).

    NON FAIT : fournir [StepRz] pour chaque instruction des segments de [sim_runx_c] (les formes sont dans T8RzStep.v ; les
    conditions d'alignement des sauts et des branchements viennent de la simulation) et conclure [Rz] pour l'état réduit à
    chaque [ecall] des boucles de T8Prod / T8Cons. *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Primitives.
Require Import t8.T8Sim t8.T8Link t8.T8Mem t8.T8Ext t8.T8Kernel t8.T8Rz t8.T8ExtConf.
Import ListNotations.
Local Open Scope Z_scope.

Lemma ia_mono a s (P Q : _ -> st -> Prop) :
  (forall r s', P r s' -> Q r s') -> T8Sim.ia a s P -> T8Sim.ia a s Q.
Proof. intros H. destruct a; cbn; try (intros HP; exact HP); intros HP; apply H; exact HP. Qed.

Lemma run_mono {T} (m : M T) : forall s (P Q : T -> st -> Prop),
  (forall r s', P r s' -> Q r s') -> T8Sim.run m s P -> T8Sim.run m s Q.
Proof.
  induction m as [a k IH | x]; intros s P Q H; unfold T8Sim.run.
  - rewrite !free.interp_act. apply ia_mono. intros r s' HP. exact (IH r s' P Q H HP).
  - rewrite !free.interp_ret. apply H.
Qed.

Lemma step_mono i s (P Q : st -> Prop) : (forall s1, P s1 -> Q s1) -> T8Sim.step i s P -> T8Sim.step i s Q.
Proof. intros H. unfold T8Sim.step. apply run_mono. intros r s' HP. apply H. exact HP. Qed.

Definition StepRz (i : InstructionI) : Prop :=
  forall s Q, Rz s -> T8Sim.step i s Q -> T8Sim.step i s (fun s1 => Q s1 /\ Rz s1).

Lemma Rz_stepsEc addr m w (l : list Instruction) :
  (forall i, In (IInstruction i) l -> StepRz i) ->
  forall s Q, Rz s -> stepsEc addr m w l s Q -> stepsEc addr m w l s (fun s1 => Q s1 /\ Rz s1).
Proof.
  induction l as [|ins r IH]; intros Hs s Q Hz H.
  - exact (conj H Hz).
  - destruct ins as [i|a|a|a|a|a|a|a|c|a]; cbn [stepsEc] in H |- *; try contradiction.
    + pose proof (Hs i (or_introl eq_refl) s (fun s1 => stepsEc addr m w r s1 Q) Hz H) as H1.
      refine (step_mono _ _ _ _ _ H1).
      intros s1 (Hr & Hz1).
      exact (IH (fun j Hj => Hs j (or_intror Hj)) s1 Q Hz1 Hr).
    + destruct c; try contradiction.
      intros s1 Hc.
      assert (Hz1 : Rz s1).
      { intros x Hx. destruct Hc as (C1 & _).
        assert (Hb : 0 <= x < MB) by (unfold MB in *; lia).
        assert (Hn : x <> 11) by lia.
        rewrite (C1 x Hb Hn). exact (Hz x Hx). }
      exact (IH (fun j Hj => Hs j (or_intror Hj)) s1 Q Hz1 (H s1 Hc)).
Qed.

Print Assumptions step_mono.
Print Assumptions Rz_stepsEc.
