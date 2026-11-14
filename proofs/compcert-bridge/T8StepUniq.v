(** * T8 : unicité de [T8Sim.step] (l'interprétation réduite [ia] est une fonction)

    DÉMONTRÉ.
    - [ia_unique] : pour une primitive [a] et un état [s], soit [ia a s Q] équivaut à [Q r0 s0] pour des [r0], [s0] fixes
      (quel que soit [Q]), soit [ia a s Q] est faux pour tout [Q] (primitives hors des six).
    - [run_unique] : même énoncé pour [run m s P] de tout calcul libre [m].
    - [step_unique i s] : soit il existe un état [s1] avec [step i s P <-> P s1] pour toute [P], soit [step i s P] est faux
      pour toute [P] (instruction qui n'a aucun pas : saut mal aligné…).
    - [step_unique_det] : si [step i s P1] et [step i s P2], il existe [s1] avec [P1 s1] et [P2 s1]. *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Primitives riscv.Spec.ExecuteI.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import t8.T8Validate t8.T8Sim.
Local Open Scope Z_scope.

Lemma ia_unique (a : @riscv_primitive 32 _) (s : st) :
  (exists r0 s0, forall Q, ia a s Q <-> Q r0 s0) \/ (forall Q, ~ ia a s Q).
Proof.
  destruct a; try (right; intros Q F; exact F);
    left; eexists; eexists; intro Q; cbn [ia]; reflexivity.
Qed.

Lemma run_unique {T} (m : M T) : forall s,
  (exists v s1, forall P, run m s P <-> P v s1) \/ (forall P, ~ run m s P).
Proof.
  induction m as [a k IH | x]; intro s; unfold run in *.
  - assert (Heq : forall P, free.interp ia (free.act a k) s P = ia a s (fun r s' => free.interp ia (k r) s' P))
      by (intros P; rewrite free.interp_act; reflexivity).
    destruct (ia_unique a s) as [(r0 & s0 & Hia)|Hia].
    + destruct (IH r0 s0) as [(v & s1 & H)|H].
      * left. exists v, s1. intro P. rewrite Heq.
        etransitivity; [apply (Hia (fun r s' => free.interp ia (k r) s' P)) | exact (H P)].
      * right. intros P. rewrite Heq. intro h. apply (H P). apply (Hia (fun r s' => free.interp ia (k r) s' P)). exact h.
    + right. intros P. rewrite Heq. apply Hia.
  - left. exists x, s. intro P. rewrite free.interp_ret. reflexivity.
Qed.

Lemma step_unique i s :
  (exists s1, forall P, T8Sim.step i s P <-> P s1) \/ (forall P, ~ T8Sim.step i s P).
Proof.
  unfold T8Sim.step.
  destruct (run_unique (@ExecuteI.execute M W _ _ _ _ i) (start s)) as [(v & s1 & H)|H].
  - left. exists (fin s1). intro P. exact (H (fun _ s2 => P (fin s2))).
  - right. intros P. exact (H (fun _ s2 => P (fin s2))).
Qed.

Lemma step_unique_det i s P1 P2 :
  T8Sim.step i s P1 -> T8Sim.step i s P2 -> exists s1, P1 s1 /\ P2 s1.
Proof.
  intros H1 H2. destruct (step_unique i s) as [(s1 & H)|H].
  - exists s1. split; [apply H; exact H1 | apply H; exact H2].
  - exfalso. exact (H P1 H1).
Qed.

Print Assumptions step_unique.
Print Assumptions step_unique_det.
