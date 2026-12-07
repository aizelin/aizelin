(** * J8 / A2 : existence de mémoires pour les briques de [Fk] (non-vacuité des hypothèses d'amorçage).

    [Ex S P] : [P] est satisfaite par au moins une mémoire, et son domaine est dans [S].  [Ex_sep] compose deux
    prédicats de domaines disjoints, ce qui construit la mémoire d'amorçage pièce par pièce. *)

Require Import Coq.Lists.List.
Import ListNotations.
From Coq Require Import ZArith Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Utility.Encode.
Require Import bedrock2.Lift1Prop bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require compiler.SeparationLogic.
Require Import compiler.LowerPipeline.
Require Import KSend KArr Kernel KTrapIrq KCompile KLayout.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Section Exist.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

  Definition Ur (lo hi : Z) (x : word) : Prop := lo <= Zmod.unsigned x < hi.

  Definition Ex (S : word -> Prop) (P : mem32 -> Prop) : Prop := Dom S P /\ exists m, P m.

  Lemma Ex_mono S S' P : (forall x, S x -> S' x) -> Ex S P -> Ex S' P.
  Proof. intros H (D & E). split; [eapply Dom_mono; eauto | exact E]. Qed.

  Lemma Ex_sep S S' P Q : Ex S P -> Ex S' Q -> (forall x, S x -> S' x -> False) ->
    Ex (fun x => S x \/ S' x) (sep P Q).
  Proof.
    intros (D1 & m1 & H1) (D2 & m2 & H2) Hd. split.
    - exact (Dom_sep _ _ _ _ D1 D2).
    - exists (map.putmany m1 m2), m1, m2. refine (conj (conj eq_refl _) (conj H1 H2)).
      intros k v1 v2 E1 E2.
      exact (Hd k (D1 m1 H1 k ltac:(rewrite E1; discriminate)) (D2 m2 H2 k ltac:(rewrite E2; discriminate))).
  Qed.

  Lemma Ex_emp (Q : Prop) : Q -> Ex (fun _ => False) (emp Q).
  Proof.
    intros HQ. split; [exact (Dom_emp Q)|]. exists map.empty. split; [reflexivity|exact HQ].
  Qed.

  Lemma Ex_bytes (a : word) (l : list byte) : Ex (Rg a (Z.of_nat (length l))) (eq (map.of_list_word_at a l)).
  Proof. split; [exact (Dom_bytes a l)|]. exists (map.of_list_word_at a l). reflexivity. Qed.

  Lemma Rg_Ur a n x : 0 <= n -> Zmod.unsigned a + n <= 2 ^ 32 -> Rg a n x ->
    Ur (Zmod.unsigned a) (Zmod.unsigned a + n) x.
  Proof.
    intros H0 H1 (i & Hi & ->). unfold Ur. pose proof (Zmod.unsigned_range a) as Hra.
    rewrite Zmod.unsigned_add, Zmod.unsigned_of_Z.
    rewrite (Z.mod_small i (2 ^ 32)) by lia.
    rewrite (Z.mod_small (Zmod.unsigned a + i) (2 ^ 32)) by lia.
    lia.
  Qed.

  Lemma Ex_scalar32 a v : Ex (Rg a 4) (scalar32 a v).
  Proof.
    unfold scalar32, truncated_word, truncated_scalar.
    pose proof (Ex_bytes a (le_split (bedrock2.Memory.bytes_per (width := 32) Syntax.access_size.four) (Zmod.unsigned v))) as H.
    rewrite length_le_split in H. exact H.
  Qed.

  Lemma Ex_ptsto k v : Ex (Rg k 1) (ptsto k v).
  Proof.
    split; [exact (Dom_ptsto k v)|]. exists (map.put map.empty k v). reflexivity.
  Qed.

  Lemma Ex_array {T} (A : word -> Prop) (ok : T -> Prop) (elem : word -> T -> mem32 -> Prop) (size : word) (sz : Z) :
    Zmod.unsigned size = sz -> 0 <= sz ->
    (forall a, A a -> Zmod.unsigned a + sz < 2 ^ 32 -> A (Zmod.add a size)) ->
    (forall a x, A a -> ok x -> Zmod.unsigned a + sz < 2 ^ 32 -> Ex (Rg a sz) (elem a x)) ->
    forall xs start, A start -> (forall x, In x xs -> ok x) -> Zmod.unsigned start + sz * Z.of_nat (length xs) < 2 ^ 32 ->
    Ex (Ur (Zmod.unsigned start) (Zmod.unsigned start + sz * Z.of_nat (length xs))) (array elem size start xs).
  Proof.
    intros Hsz Hs0 HA He. induction xs as [|x xs IH]; intros start Hstart Hok Hb; cbn [array length].
    - eapply Ex_mono; [|exact (Ex_emp True I)]. intros y [].
    - cbn [length] in Hb. rewrite Nat2Z.inj_succ, <- Z.add_1_r, Z.mul_add_distr_l in Hb.
      pose proof (Zmod.unsigned_range start) as Hr.
      assert (Hnn : 0 <= sz * Z.of_nat (length xs)) by nia.
      change (2 ^ 32) with 4294967296 in Hb, Hr.
      pose proof (He start x Hstart (Hok x (or_introl eq_refl)) ltac:(change (2 ^ 32) with 4294967296 in *; nia)) as E1.
      assert (Hnx : Zmod.unsigned (Zmod.add start size) = Zmod.unsigned start + sz).
      { rewrite Zmod.unsigned_add, Hsz. change (2 ^ 32) with 4294967296. apply Z.mod_small. lia. }
      assert (E2 := IH (Zmod.add start size) (HA start Hstart ltac:(change (2 ^ 32) with 4294967296; lia)) (fun y Hy => Hok y (or_intror Hy))
                       ltac:(rewrite Hnx; change (2 ^ 32) with 4294967296; lia)).
      rewrite Hnx in E2.
      eapply Ex_mono; [|exact (Ex_sep _ _ _ _ (Ex_mono _ (Ur (Zmod.unsigned start) (Zmod.unsigned start + sz)) _
                                 (fun y Hy => Rg_Ur start sz y Hs0 ltac:(change (2 ^ 32) with 4294967296; nia) Hy) E1) E2
                               ltac:(unfold Ur; intros y H1 H2; lia))].
      + intros y [H|H]; unfold Ur in *; rewrite Nat2Z.inj_succ, <- Z.add_1_r, Z.mul_add_distr_l; lia.
  Qed.
End Exist.

Section Exist2.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

  Lemma Ex_ptsto_instr iset a i : Zmod.unsigned a mod 4 = 0 -> verify i iset -> Ex (Rg a 4) (compiler.SeparationLogic.ptsto_instr iset a i).
  Proof.
    intros Ha Hv. unfold compiler.SeparationLogic.ptsto_instr.
    pose proof (Ex_sep _ _ _ _ (Ex_sep _ _ _ _ (Ex_bytes a (le_split 4 (encode i))) (Ex_emp (verify i iset \/ compiler.SeparationLogic.valid_InvalidInstruction i) (or_introl Hv))
        (fun x H1 H2 => H2)) (Ex_emp (Zmod.unsigned a mod 4 = 0) Ha) (fun x H1 H2 => H2)) as H.
    eapply Ex_mono; [|exact H]. intros y [[H1|[]]|[]]. rewrite length_le_split in H1. exact H1.
  Qed.
End Exist2.

Lemma M32 : 2 ^ 32 = 4294967296. Proof. reflexivity. Qed.

Section Exist3.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

  Lemma unsigned_add_small (a : word) k : 0 <= k -> Zmod.unsigned a + k < 4294967296 ->
    Zmod.unsigned (Zmod.add a (bits.of_Z 32 k)) = Zmod.unsigned a + k.
  Proof.
    intros H0 H1. pose proof (Zmod.unsigned_range a) as Hra.
    assert (HM : 2 ^ 32 = 4294967296) by reflexivity.
    rewrite Zmod.unsigned_add. rewrite bits.unsigned_of_Z_small by lia.
    apply Z.mod_small. lia.
  Qed.

  Lemma Ex_scalars (xs : list word) a :
    Zmod.unsigned a + 4 * Z.of_nat (length xs) < 4294967296 ->
    Ex (Ur (Zmod.unsigned a) (Zmod.unsigned a + 4 * Z.of_nat (length xs))) (array scalar32 (bits.of_Z 32 4) a xs).
  Proof.
    intros H.
    exact (Ex_array (fun _ => True) (fun _ => True) (fun a (v : word) => scalar32 a v) (bits.of_Z 32 4) 4
             ltac:(apply bits.unsigned_of_Z_small; pose proof M32; lia) ltac:(lia)
             (fun _ _ _ => I) (fun a v _ _ _ => Ex_scalar32 a v) xs a I (fun _ _ => I) H).
  Qed.

  Lemma Ex_ptsto_bytes a (l : list byte) :
    Zmod.unsigned a + Z.of_nat (length l) < 4294967296 ->
    Ex (Ur (Zmod.unsigned a) (Zmod.unsigned a + Z.of_nat (length l))) (compiler.LowerPipeline.ptsto_bytes a l).
  Proof.
    intros H. unfold compiler.LowerPipeline.ptsto_bytes.
    pose proof (Ex_array (fun _ => True) (fun _ => True) (fun a (b : byte) => ptsto a b) (bits.of_Z 32 1) 1
             ltac:(apply bits.unsigned_of_Z_small; pose proof M32; lia) ltac:(lia)
             (fun _ _ _ => I) (fun a v _ _ _ => Ex_ptsto a v) l a I (fun _ _ => I)
             ltac:(pose proof M32; lia)) as E.
    eapply Ex_mono; [|exact E]. intros y Hy. unfold Ur in *. lia.
  Qed.

  Lemma Ex_program iset a (prog : list Instruction) :
    (forall i, In i prog -> verify i iset) -> Zmod.unsigned a mod 4 = 0 ->
    Zmod.unsigned a + 4 * Z.of_nat (length prog) < 4294967296 ->
    Ex (Ur (Zmod.unsigned a) (Zmod.unsigned a + 4 * Z.of_nat (length prog))) (compiler.SeparationLogic.program iset a prog).
  Proof.
    intros Hv Ha H. unfold compiler.SeparationLogic.program.
    refine (Ex_array (fun a => Zmod.unsigned a mod 4 = 0) (fun i => verify i iset)
              (fun a i => compiler.SeparationLogic.ptsto_instr iset a i) (bits.of_Z 32 4) 4
              ltac:(apply bits.unsigned_of_Z_small; pose proof M32; lia) ltac:(lia) _
              (fun a i HA Hi _ => Ex_ptsto_instr iset a i HA Hi) prog a Ha Hv H).
    intros b Hb Hlt. rewrite unsigned_add_small by (pose proof M32; lia).
    Z.div_mod_to_equations; lia.
  Qed.

  Lemma Ex_mem_available st pe :
    Zmod.unsigned st + Zmod.unsigned (Zmod.sub pe st) < 4294967296 ->
    Ex (Ur (Zmod.unsigned st) (Zmod.unsigned st + Zmod.unsigned (Zmod.sub pe st))) (compiler.LowerPipeline.mem_available st pe).
  Proof.
    intros H. pose proof (Zmod.unsigned_range (Zmod.sub pe st)) as Hr. pose proof M32.
    set (n := Zmod.unsigned (Zmod.sub pe st)) in *.
    set (bs := List.repeat (byte.of_Z 0) (Z.to_nat n)).
    assert (Hl : Z.of_nat (length bs) = n) by (subst bs; rewrite repeat_length; lia).
    pose proof (Ex_sep _ _ _ _ (Ex_emp (Z.of_nat (length bs) = n) Hl) (Ex_ptsto_bytes st bs ltac:(rewrite Hl; lia))
                  (fun x H1 H2 => H1)) as E.
    split.
    - eapply Dom_mono; [|exact (Dom_mem_available st pe)].
      intros y Hy. pose proof (Rg_Ur st n y ltac:(lia) ltac:(pose proof M32; lia) Hy). exact H1.
    - destruct E as (_ & m & Hm). exists m. unfold compiler.LowerPipeline.mem_available.
      exists bs. exact Hm.
  Qed.

  Lemma Ex_queue q used free :
    Zmod.unsigned q + 4 * (Z.of_nat (length used + length free) + 1) < 4294967296 ->
    Ex (Ur (Zmod.unsigned q) (Zmod.unsigned q + 4 * (Z.of_nat (length used + length free) + 1))) (KSend.queue q used free).
  Proof.
    intros H. unfold KSend.queue.
    set (u := Z.of_nat (length used)). set (f := Z.of_nat (length free)).
    assert (Hu : 0 <= u) by (subst u; lia). assert (Hf : 0 <= f) by (subst f; lia).
    assert (Hlen : Z.of_nat (length used + length free) = u + f) by (subst u f; lia).
    rewrite Hlen in *.
    pose proof (Zmod.unsigned_range q) as Hq. change (2 ^ 32) with 4294967296 in Hq.
    assert (E1 := Ex_scalar32 q (bits.of_Z 32 u)).
    assert (E2 := Ex_scalars used (Zmod.add q (bits.of_Z 32 4)) ltac:(rewrite unsigned_add_small by lia; subst u; lia)).
    rewrite unsigned_add_small in E2 by lia.
    assert (E3 := Ex_scalars free (Zmod.add q (bits.of_Z 32 (4 + 4 * u))) ltac:(rewrite unsigned_add_small by lia; subst u f; lia)).
    rewrite unsigned_add_small in E3 by lia.
    pose proof (Ex_sep _ _ _ _ (Ex_mono _ (Ur (Zmod.unsigned q) (Zmod.unsigned q + 4)) _
                  (fun y Hy => Rg_Ur q 4 y ltac:(lia) ltac:(pose proof M32; lia) Hy) E1)
         (Ex_sep _ _ _ _ E2 E3 ltac:(unfold Ur; intros y H1 H2; subst u f; lia))
         ltac:(unfold Ur; intros y H1 H2; destruct H2 as [H2|H2]; subst u f; lia)) as E.
    eapply Ex_mono; [|exact E]. intros y Hy. unfold Ur in *. subst u f.
    destruct Hy as [Hy|[Hy|Hy]]; lia.
  Qed.
End Exist3.
