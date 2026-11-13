(** * T8 (lot b3, EcallLink) : les blocs inscriptibles des mémoires CompCert sont dans la pile du processus

    DÉMONTRÉ.  [WConfined UR addr m] : tout octet d'un bloc de [m] avec la permission [Writable] a son adresse plate dans [UR].
    [wconfined_prod] / [wconfined_cons] : sous [Vinv] et [NoWP] (le code de [main], les stubs et [msg] n'ont aucun octet
    [Writable]), la région est [OwnSt c] : la pile du processus, hors code et rodata.  C'est la garde de store qui manque à
    [T8LinkSeg.interpret_X] (les stores de CompCert visent des blocs [Writable]).

    NON FAIT : [NoWP] le long d'une exécution (alloc, store, free la conservent ; à faire comme [Vinv_alloc] / [Vinv_store]). *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import t8.T8Sim t8.T8Link t8.T8Mem t8.T8Kernel t8.T8KernelSp t8.T8Conf.
Require Import processor.KernelPmpProc processor.KernelPmpSnip processor.KernelUProd processor.KernelUSysR.
Require t8.T8Producer t8.T8Consumer t8.T8Prod t8.T8Cons.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memdata compcert.common.Memory.
Local Open Scope Z_scope.

Definition WConfined (UR : W -> Prop) (addr : block -> Z -> Z) (m : Memory.Mem.mem) : Prop :=
  forall b o, Mem.perm m b o Cur Writable -> UR (ZToReg (addr b o)).

Lemma perm_of_writable m b o : Mem.perm m b o Cur Writable -> Mem.perm m b o Cur Nonempty.
Proof. intros H. exact (Mem.perm_implies _ _ _ _ _ _ H (perm_any_N _)). Qed.

Section P.
  Variable Hp : Archi.ptr64 = false.

  Definition NoWP_prod (m : Memory.Mem.mem) : Prop :=
    forall b o, (b = T8Prod.bmain \/ b = T8Prod.bsend \/ b = T8Prod.byield \/ b = T8Prod.bmsg) -> ~ Mem.perm m b o Cur Writable.

  Lemma wconfined_prod m : T8Prod.Vinv m -> NoWP_prod m ->
    WConfined (OwnSt cfgP0) (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) m.
  Proof.
    intros V N b o Hw. pose proof (V _ _ (perm_of_writable _ _ _ Hw)) as S. unfold T8Prod.Sp in S.
    destruct S as [(-> & ->) | [(-> & ->) | [(-> & ->) | [(-> & Ho) | (-> & Ho)]]]];
      try (exfalso; exact (N _ _ (or_introl eq_refl) Hw));
      try (exfalso; exact (N _ _ (or_intror (or_introl eq_refl)) Hw));
      try (exfalso; exact (N _ _ (or_intror (or_intror (or_introl eq_refl))) Hw));
      try (exfalso; exact (N _ _ (or_intror (or_intror (or_intror eq_refl))) Hw)).
    rewrite (T8Prod.laddr_other Hp T8Prod.bfr o ltac:(discriminate)).
    unfold T8Prod.symaddr. change (T8Prod.base T8Prod.bfr) with 24560.
    apply own_of; [intros _; lia | discriminate | left; reflexivity].
  Qed.
End P.

Section C.
  Variable Hp : Archi.ptr64 = false.

  Definition NoWP_cons (m : Memory.Mem.mem) : Prop :=
    forall b o, (b = T8Cons.bmain \/ b = T8Cons.brecv \/ b = T8Cons.byield) -> ~ Mem.perm m b o Cur Writable.

  Lemma wconfined_cons m : T8Cons.Vinv m -> NoWP_cons m ->
    WConfined (OwnSt cfgP1) (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) m.
  Proof.
    intros V N b o Hw. pose proof (V _ _ (perm_of_writable _ _ _ Hw)) as S. unfold T8Cons.Sp in S.
    destruct S as [(-> & ->) | [(-> & ->) | [(-> & ->) | (-> & Ho)]]];
      try (exfalso; exact (N _ _ (or_introl eq_refl) Hw));
      try (exfalso; exact (N _ _ (or_intror (or_introl eq_refl)) Hw));
      try (exfalso; exact (N _ _ (or_intror (or_intror eq_refl)) Hw)).
    rewrite (T8Cons.laddr_other Hp T8Cons.bfr o ltac:(discriminate)).
    unfold T8Cons.symaddr. change (T8Cons.base T8Cons.bfr) with 32752.
    apply own_of; [discriminate | intros _; lia | right; reflexivity].
  Qed.
End C.

Print Assumptions wconfined_prod.
Print Assumptions wconfined_cons.