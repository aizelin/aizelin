(** * T8 : l'hypothèse [Rz] (emplacements non registres de l'état réduit nuls)

    DÉMONTRÉ.
    - [Rz_s0_prod], [Rz_s0_cons] : [Rz] tient pour les états réduits de départ [T8Prod.s0] et [T8Cons.s0].
    - [Rz_setr], [Rz_wrb], [Rz_storew], [Rz_mkst] : les écritures de l'état réduit (registre 0..31, octet de mémoire plate,
      mot, changement de [pc]/[npc]) conservent [Rz].  Ce sont les seuls constructeurs d'états de [ia] (T8Sim.v).

    NON DÉMONTRÉ : [Rz] à l'état réduit atteint à chaque [ecall] des exécutions de [producer_run_loop] /
    [consumer_run_loop] : il faut conserver [Rz] pour chaque forme d'instruction de [T8Link.step_*] / [T8Mem.step_*] /
    [T8Sim.step_*] (une ligne chacune avec les lemmes ci-dessus : [rd] entre 0 et 31 dans les programmes) et le brancher dans
    les théorèmes de boucle de T8Run2/T8Prod/T8Cons.  Après un [ecall], [Rz] se déduit du contrat (premier conjoint) : seul
    l'état avant le premier [ecall] est en cause. *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import t8.T8Sim t8.T8Kernel.
Require t8.T8Prod t8.T8Cons.
Local Open Scope Z_scope.

Lemma Rz_mkst s p n : Rz s -> Rz (mkst (regs s) p n).
Proof. intros H. exact H. Qed.

Lemma Rz_setr s r v : 0 <= r < 32 -> Rz s -> Rz (setr s r v).
Proof.
  intros Hr H. unfold setr. destruct (r =? 0) eqn:E; [exact H|].
  apply Z.eqb_neq in E. intros x Hx. cbn [regs].
  destruct (x =? r) eqn:Ex; [apply Z.eqb_eq in Ex; subst x; exfalso; unfold MB in Hx; lia | exact (H x Hx)].
Qed.

Lemma Rz_wrb s idx v : MB <= idx -> Rz s -> Rz (wrb s idx v).
Proof.
  intros Hi H x Hx. unfold wrb. cbn [regs].
  destruct (x =? idx) eqn:Ex; [apply Z.eqb_eq in Ex; subst x; exfalso; unfold MB in *; lia | exact (H x Hx)].
Qed.

Lemma baddr_ge A k : MB <= baddr A k.
Proof. unfold baddr. pose proof (Z.mod_pos_bound (A + k) 4294967296 ltac:(lia)). lia. Qed.

Lemma Rz_storew s a v : Rz s -> Rz (storew s a v).
Proof.
  intros H. unfold storew.
  repeat (apply Rz_wrb; [apply baddr_ge|]). exact H.
Qed.

Lemma Rz_s0_prod : Rz T8Prod.s0.
Proof.
  intros x Hx. unfold T8Prod.s0, T8Prod.regs0. cbn [regs].
  assert (E1 : (x =? 1) = false) by (apply Z.eqb_neq; unfold MB in Hx; lia).
  assert (E2 : (x =? 2) = false) by (apply Z.eqb_neq; unfold MB in Hx; lia).
  assert (E3 : (MB + 8192 <=? x) = false) by (apply Z.leb_gt; unfold MB in *; lia).
  rewrite E1, E2, E3. reflexivity.
Qed.

Lemma Rz_s0_cons : Rz T8Cons.s0.
Proof.
  intros x Hx. unfold T8Cons.s0, T8Cons.regs0. cbn [regs].
  assert (E1 : (x =? 1) = false) by (apply Z.eqb_neq; unfold MB in Hx; lia).
  assert (E2 : (x =? 2) = false) by (apply Z.eqb_neq; unfold MB in Hx; lia).
  assert (E3 : (MB + 12288 <=? x) = false) by (apply Z.leb_gt; unfold MB in *; lia).
  rewrite E1, E2, E3. reflexivity.
Qed.

Print Assumptions Rz_s0_prod.
Print Assumptions Rz_s0_cons.
Print Assumptions Rz_storew.
