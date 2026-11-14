(** * T8 (lot b3, EcallLink) : les blocs inscriptibles des mémoires CompCert sont dans la pile du processus

    DÉMONTRÉ.  [WConfined UR addr m] : tout octet d'un bloc de [m] avec la permission [Writable] a son adresse plate dans [UR].
    [wconfined_prod] / [wconfined_cons] : sous [Vinv] et [NoWP] (le code de [main], les stubs et [msg] n'ont aucun octet
    [Writable]), la région est [OwnSt c] : la pile du processus, hors code et rodata.  C'est la garde de store qui manque à
    [T8LinkSeg.interpret_X] (les stores de CompCert visent des blocs [Writable]).

    DÉMONTRÉ aussi : [NoWP] conservé par alloc, store, free ([noWP_prod_alloc2] : le bloc alloué est [bfr]), vrai en [m0], donc en [mD] (producteur) et [mC] (consommateur).  NON FAIT : [NoWP] le long des tours de boucle (à ajouter à [InvP] / [InvC]). *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import t8.T8Sim t8.T8Link t8.T8Mem t8.T8Kernel t8.T8KernelSp t8.T8Conf.
Require Import processor.KernelPmpProc processor.KernelPmpSnip processor.KernelUProd processor.KernelUSysR.
Require t8.T8Producer t8.T8Consumer t8.T8Prod t8.T8Cons.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memdata compcert.common.Memory compcert.common.Globalenvs.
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

  Lemma noWP_prod_store m m' c b o v : NoWP_prod m -> Mem.store c m b o v = Some m' -> NoWP_prod m'.
  Proof. intros N H b' o' Hb Hw. apply (N b' o' Hb). eapply Mem.perm_store_2; eauto. Qed.

  Lemma noWP_prod_alloc m m1 stk lo hi : NoWP_prod m -> Mem.alloc m lo hi = (m1, stk) -> stk = T8Prod.bfr -> NoWP_prod m1.
  Proof.
    intros N Ha Es b o Hb Hw.
    assert (Hne : b <> stk) by (subst stk; destruct Hb as [E|[E|[E|E]]]; subst b; discriminate).
    apply (N b o Hb). eapply Mem.perm_alloc_4; eauto.
  Qed.

  Lemma noWP_prod_free m b lo hi m' : Mem.free m b lo hi = Some m' -> NoWP_prod m -> NoWP_prod m'.
  Proof. intros H N b' o' Hb Hw. apply (N b' o' Hb). eapply Mem.perm_free_3; eauto. Qed.

  Lemma noWP_prod_alloc2 m m1 stk : T8Prod.Vinv m -> Mem.nextblock m = 5%positive -> NoWP_prod m ->
    Mem.alloc m 0 16 = (m1, stk) -> stk = T8Prod.bfr /\ T8Prod.Vinv m1 /\ NoWP_prod m1.
  Proof.
    intros V Hn N Ha. destruct (T8Prod.Vinv_alloc m m1 stk V Hn Ha) as [E V1].
    refine (conj E (conj V1 _)). exact (noWP_prod_alloc m m1 stk 0 16 N Ha E).
  Qed.

  Variable m0 : Memory.Mem.mem.
  Variable Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0.

  Lemma noWP_prod0 : NoWP_prod m0.
  Proof.
    intros b o Hb Hw. destruct (T8Prod.perm0 Hp m0 Hm0 b o Cur Writable Hw) as [(_ & _ & E)|(_ & _ & Hq)];
      [discriminate E | inversion Hq].
  Qed.

  Lemma noWP_prod_D : NoWP_prod (T8Prod.mD m0).
  Proof.
    pose proof (noWP_prod0) as N0.
    destruct (noWP_prod_alloc2 m0 (T8Prod.mA m0) T8Prod.bfr (T8Prod.Vinv0 Hp m0 Hm0) (T8Prod.nb0 Hp m0 Hm0) N0 (T8Prod.alloc_eq Hp m0 Hm0)) as (_ & _ & NA).
    pose proof (noWP_prod_store _ _ _ _ _ _ NA (T8Prod.st_B Hp m0 Hm0)) as NB.
    pose proof (noWP_prod_store _ _ _ _ _ _ NB (T8Prod.st_C Hp m0 Hm0)) as NC.
    exact (noWP_prod_store _ _ _ _ _ _ NC (T8Prod.st_D Hp m0 Hm0)).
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

  Lemma noWP_cons_store m m' c b o v : NoWP_cons m -> Mem.store c m b o v = Some m' -> NoWP_cons m'.
  Proof. intros N H b' o' Hb Hw. apply (N b' o' Hb). eapply Mem.perm_store_2; eauto. Qed.

  Lemma noWP_cons_alloc m m1 stk lo hi : NoWP_cons m -> Mem.alloc m lo hi = (m1, stk) -> stk = T8Cons.bfr -> NoWP_cons m1.
  Proof.
    intros N Ha Es b o Hb Hw.
    assert (Hne : b <> stk) by (subst stk; destruct Hb as [E|[E|E]]; subst b; discriminate).
    apply (N b o Hb). eapply Mem.perm_alloc_4; eauto.
  Qed.

  Lemma noWP_cons_free m b lo hi m' : Mem.free m b lo hi = Some m' -> NoWP_cons m -> NoWP_cons m'.
  Proof. intros H N b' o' Hb Hw. apply (N b' o' Hb). eapply Mem.perm_free_3; eauto. Qed.

  Lemma noWP_cons_alloc2 m m1 stk : T8Cons.Vinv m -> Mem.nextblock m = 4%positive -> NoWP_cons m ->
    Mem.alloc m 0 16 = (m1, stk) -> stk = T8Cons.bfr /\ T8Cons.Vinv m1 /\ NoWP_cons m1.
  Proof.
    intros V Hn N Ha. destruct (T8Cons.Vinv_alloc m m1 stk V Hn Ha) as [E V1].
    refine (conj E (conj V1 _)). exact (noWP_cons_alloc m m1 stk 0 16 N Ha E).
  Qed.

  Variable m0 : Memory.Mem.mem.
  Variable Hm0 : Genv.init_mem (T8Cons.prog Hp) = Some m0.

  Lemma noWP_cons0 : NoWP_cons m0.
  Proof.
    intros b o Hb Hw. destruct (T8Cons.perm0 Hp m0 Hm0 b o Cur Writable Hw) as (_ & _ & E). discriminate E.
  Qed.

  Lemma noWP_cons_C : NoWP_cons (T8Cons.mC m0).
  Proof.
    pose proof (noWP_cons0) as N0.
    destruct (noWP_cons_alloc2 m0 (T8Cons.mA m0) T8Cons.bfr (T8Cons.Vinv0 Hp m0 Hm0) (T8Cons.nb0 Hp m0 Hm0) N0 (T8Cons.alloc_eq Hp m0 Hm0)) as (_ & _ & NA).
    pose proof (noWP_cons_store _ _ _ _ _ _ NA (T8Cons.st_B Hp m0 Hm0)) as NB.
    exact (noWP_cons_store _ _ _ _ _ _ NB (T8Cons.st_C Hp m0 Hm0)).
  Qed.
End C.
Print Assumptions wconfined_prod.
Print Assumptions wconfined_cons.
Print Assumptions noWP_prod0.
Print Assumptions noWP_prod_D.
Print Assumptions noWP_cons_C.
Print Assumptions noWP_cons0.
Print Assumptions noWP_prod_alloc2.
Print Assumptions noWP_cons_alloc2.