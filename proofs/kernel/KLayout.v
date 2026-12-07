(** * J8 : la disposition de l'image par calcul — bornes sur le domaine des prédicats de séparation.

    [Dom S P] : toute mémoire qui satisfait [P] n'a de case que dans l'ensemble [S].  On l'établit pour les briques de
    [Fk] (scalaires, tableaux, programmes, mémoire disponible) avec des plages [Rg a n] d'adresses, puis on en déduit
    que l'empreinte du noyau est sous une borne [lo] quand chaque plage l'est. *)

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
Require Import KSend KArr Kernel KTrapIrq KCompile.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Section Layout.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

  Definition Dom (S : word -> Prop) (P : mem32 -> Prop) : Prop :=
    forall m, P m -> forall x, map.get m x <> None -> S x.

  (** La plage de [n] octets à partir de [a] : les adresses [a + i], [0 <= i < n]. *)
  Definition Rg (a : word) (n : Z) (x : word) : Prop :=
    exists i, 0 <= i < n /\ x = Zmod.add a (Zmod.of_Z (2 ^ 32) i).

  Lemma Dom_mono S S' P : (forall x, S x -> S' x) -> Dom S P -> Dom S' P.
  Proof. intros H D m Hm x Hx. apply H. exact (D m Hm x Hx). Qed.

  Lemma Dom_sep S S' P Q : Dom S P -> Dom S' Q -> Dom (fun x => S x \/ S' x) (sep P Q).
  Proof.
    intros D1 D2 m (m1 & m2 & (Hm & Hd) & H1 & H2) x Hx.
    rewrite Hm, map.get_putmany_dec in Hx.
    destruct (map.get m2 x) as [v|] eqn:E.
    - right. exact (D2 m2 H2 x ltac:(rewrite E; discriminate)).
    - left. exact (D1 m1 H1 x Hx).
  Qed.

  Lemma Dom_emp (Q : Prop) : Dom (fun _ => False) (emp Q).
  Proof. intros m (-> & _) x Hx. exfalso. apply Hx. apply map.get_empty. Qed.

  Lemma Dom_bytes (a : word) (l : list byte) : Dom (Rg a (Z.of_nat (length l))) (eq (map.of_list_word_at a l)).
  Proof.
    intros m <-. intros x Hx.
    pose proof (proj1 (map.get_of_list_word_at_domain (ltac:(lia) : 0 < 32) a l x) Hx) as H.
    exists (Zmod.unsigned (Zmod.sub x a)). split; [exact H|].
    rewrite Zmod.of_Z_unsigned. ring.
  Qed.

  Lemma Rg_mono a n n' x : n <= n' -> Rg a n x -> Rg a n' x.
  Proof. intros H (i & Hi & ->). exists i. split; [lia|reflexivity]. Qed.

  (** Une plage décalée est dans la plage plus large. *)
  Lemma Rg_shift a sz n x : 0 <= sz -> Rg (Zmod.add a (Zmod.of_Z (2 ^ 32) sz)) n x -> Rg a (sz + n) x.
  Proof.
    intros Hs (i & Hi & ->). exists (sz + i). split; [lia|].
    rewrite Zmod.of_Z_add. ring.
  Qed.

  Lemma Dom_array {T} (ok : T -> Prop) (elem : word -> T -> mem32 -> Prop) (size : word) (sz : Z) :
    Zmod.unsigned size = sz -> 0 <= sz ->
    (forall a x, ok x -> Dom (Rg a sz) (elem a x)) ->
    forall xs start, (forall x, In x xs -> ok x) -> Dom (Rg start (sz * Z.of_nat (length xs))) (array elem size start xs).
  Proof.
    intros Hsz Hs0 He. induction xs as [|x xs IH]; intros start Hok; cbn [array length].
    - eapply Dom_mono; [|exact (Dom_emp _)]. intros y [].
    - eapply Dom_mono; [|exact (Dom_sep _ _ _ _ (He start x (Hok x (or_introl eq_refl)))
                                 (IH (Zmod.add start size) (fun y Hy => Hok y (or_intror Hy))))].
      intros y [H|H].
      + eapply Rg_mono; [|exact H]. rewrite Nat2Z.inj_succ. nia.
      + assert (E: Zmod.add start size = Zmod.add start (Zmod.of_Z (2 ^ 32) sz)).
        { f_equal. rewrite <- Hsz. symmetry. apply Zmod.of_Z_unsigned. }
        rewrite E in H. pose proof (Rg_shift _ _ _ _ Hs0 H) as H'.
        eapply Rg_mono; [|exact H']. rewrite Nat2Z.inj_succ. nia.
  Qed.

  Lemma Dom_scalar32 a v : Dom (Rg a 4) (scalar32 a v).
  Proof.
    unfold scalar32, truncated_word, truncated_scalar.
    eapply Dom_mono; [|exact (Dom_bytes a (le_split (bedrock2.Memory.bytes_per (width := 32) Syntax.access_size.four) (Zmod.unsigned v)))].
    intros y H. rewrite length_le_split in H. exact H.
  Qed.
  Lemma Dom_ptsto_instr iset a i : Dom (Rg a 4) (compiler.SeparationLogic.ptsto_instr iset a i).
  Proof.
    unfold compiler.SeparationLogic.ptsto_instr.
    eapply Dom_mono; [|exact (Dom_sep _ _ _ _ (Dom_sep _ _ _ _
       (Dom_bytes a (le_split 4 (encode i))) (Dom_emp (verify i iset \/ compiler.SeparationLogic.valid_InvalidInstruction i)))
       (Dom_emp (Zmod.unsigned a mod 4 = 0)))].
    intros y [[H|[]]|[]]. rewrite length_le_split in H. exact H.
  Qed.

  Lemma Dom_program iset a prog : Dom (Rg a (4 * Z.of_nat (length prog))) (compiler.SeparationLogic.program iset a prog).
  Proof.
    unfold compiler.SeparationLogic.program.
    exact (Dom_array (fun _ => True) (fun a i => compiler.SeparationLogic.ptsto_instr iset a i) (bits.of_Z 32 4) 4 eq_refl ltac:(lia)
             (fun a i _ => Dom_ptsto_instr iset a i) prog a (fun _ _ => I)).
  Qed.

  Lemma Dom_ptsto k (v : byte) : Dom (Rg k 1) (ptsto k v).
  Proof.
    intros m ->. intros x Hx. exists 0. split; [lia|].
    destruct (map.get (map.put map.empty k v) x) eqn:E; [|exfalso; exact (Hx eq_refl)].
    destruct (Zmod.eqb k x) eqn:Ek.
    - apply Zmod.eqb_eq in Ek. subst x. ring.
    - exfalso. rewrite map.get_put_diff in E.
      + rewrite map.get_empty in E. discriminate.
      + intro Hkx. subst x. rewrite Zmod.eqb_refl in Ek. discriminate.
  Qed.

  Lemma Dom_ptsto_bytes a l : Dom (Rg a (Z.of_nat (length l))) (compiler.LowerPipeline.ptsto_bytes a l).
  Proof.
    unfold compiler.LowerPipeline.ptsto_bytes.
    pose proof (Dom_array (fun _ => True) (fun a (b : byte) => ptsto a b) (bits.of_Z 32 1) 1 eq_refl ltac:(lia) (fun a b _ => Dom_ptsto a b) l a (fun _ _ => I)) as H.
    eapply Dom_mono; [|exact H]. intros y Hy. replace (Z.of_nat (length l)) with (1 * Z.of_nat (length l)) by lia. exact Hy.
  Qed.

  Lemma Dom_mem_available st pe :
    Dom (Rg st (Zmod.unsigned (Zmod.sub pe st))) (compiler.LowerPipeline.mem_available st pe).
  Proof.
    unfold compiler.LowerPipeline.mem_available.
    intros m (bs & m1 & m2 & (Hm & Hd) & (-> & Hlen) & Hp) x Hx.
    rewrite Hm, map.get_putmany_dec in Hx.
    destruct (map.get m2 x) as [v|] eqn:E.
    - pose proof (Dom_ptsto_bytes st bs m2 Hp x ltac:(rewrite E; discriminate)) as H.
      rewrite Hlen in H. exact H.
    - exfalso. rewrite map.get_empty in Hx. apply Hx. reflexivity.
  Qed.
  Lemma Dom_queue_fixed q used free cap :
    Z.of_nat (length used + length free) = cap -> 0 <= cap ->
    Dom (Rg q (4 * (cap + 1))) (KSend.queue q used free).
  Proof.
    intros Hl Hc.
    unfold KSend.queue.
    pose proof (Dom_array (fun _ => True) (fun a (v : word) => scalar32 a v) (bits.of_Z 32 4) 4 eq_refl ltac:(lia)
                  (fun a v _ => Dom_scalar32 a v)) as DA.
    eapply Dom_mono; [|exact (Dom_sep _ _ _ _ (Dom_scalar32 q (bits.of_Z 32 (Z.of_nat (length used))))
       (Dom_sep _ _ _ _ (DA used (Zmod.add q (bits.of_Z 32 4)) (fun _ _ => I))
                        (DA free (Zmod.add q (bits.of_Z 32 (4 + 4 * Z.of_nat (length used)))) (fun _ _ => I))))].
    intros y [H|[H|H]].
    - eapply Rg_mono; [|exact H]. nia.
    - pose proof (Rg_shift q 4 _ y ltac:(lia) H) as H'. eapply Rg_mono; [|exact H']. nia.
    - pose proof (Rg_shift q (4 + 4 * Z.of_nat (length used)) _ y ltac:(lia) H) as H'. eapply Rg_mono; [|exact H']. nia.
  Qed.
  Lemma Dom_scalars (xs : list word) start :
    Dom (Rg start (4 * Z.of_nat (length xs))) (array scalar32 (bits.of_Z 32 4) start xs).
  Proof.
    exact (Dom_array (fun _ => True) (fun a (v : word) => scalar32 a v) (bits.of_Z 32 4) 4 eq_refl ltac:(lia)
             (fun a v _ => Dom_scalar32 a v) xs start (fun _ _ => I)).
  Qed.

  (** Un tableau de files de capacité [cap]. *)
  Lemma Dom_queues cap (qs : list (list word * list word)) qbase :
    0 <= Z.of_nat cap -> (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = cap)%nat) ->
    4 * (Z.of_nat cap + 1) < 2 ^ 32 ->
    Dom (Rg qbase (4 * (Z.of_nat cap + 1) * Z.of_nat (length qs))) (array q_el (bits.of_Z 32 (4 * (Z.of_nat cap + 1))) qbase qs).
  Proof.
    intros H0 Hq Hb.
    refine (Dom_array (fun uf => (length (fst uf) + length (snd uf) = cap)%nat) q_el _ _ _ _ _ qs qbase Hq).
    - rewrite bits.unsigned_of_Z_small by lia. reflexivity.
    - lia.
    - intros a uf Hok. unfold q_el. eapply Dom_queue_fixed; [|lia]. lia.
  Qed.

  Lemma Dom_KArrs cbase qbase tdom tsrc tdst (cap : nat) ctxs qs doms srcs dsts :
    (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = cap)%nat) -> 4 * (Z.of_nat cap + 1) < 2 ^ 32 ->
    Dom (fun x => Rg cbase (4 * Z.of_nat (length ctxs)) x \/
           (Rg qbase (4 * (Z.of_nat cap + 1) * Z.of_nat (length qs)) x \/
           (Rg tdom (4 * Z.of_nat (length doms)) x \/
           (Rg tsrc (4 * Z.of_nat (length srcs)) x \/ Rg tdst (4 * Z.of_nat (length dsts)) x))))
        (KArrs cbase qbase tdom tsrc tdst cap ctxs qs doms srcs dsts).
  Proof.
    intros Hq Hb. unfold KArrs.
    pose proof (Dom_array (fun _ => True) (fun a (v : word) => scalar32 a v) (bits.of_Z 32 4) 4 eq_refl ltac:(lia)
                  (fun a v _ => Dom_scalar32 a v)) as DA.
    refine (Dom_sep _ _ _ _ (DA ctxs cbase (fun _ _ => I))
             (Dom_sep _ _ _ _ (Dom_queues cap qs qbase ltac:(lia) Hq Hb)
               (Dom_sep _ _ _ _ (DA doms tdom (fun _ _ => I))
                 (Dom_sep _ _ _ _ (DA srcs tsrc (fun _ _ => I)) (DA dsts tdst (fun _ _ => I)))))).
  Qed.

  (** ** Bornes : tout est au-dessous de [lo] *)
  Definition Below (lo : Z) (P : mem32 -> Prop) : Prop := Dom (fun x => Zmod.unsigned x < lo) P.

  Lemma Below_sep lo P Q : Below lo P -> Below lo Q -> Below lo (sep P Q).
  Proof.
    intros H1 H2. unfold Below in *.
    eapply Dom_mono; [|exact (Dom_sep _ _ _ _ H1 H2)]. intros x [H|H]; exact H.
  Qed.

  Lemma Rg_below a n lo x : 0 <= n -> Zmod.unsigned a + n <= lo -> lo <= 2 ^ 32 -> Rg a n x -> Zmod.unsigned x < lo.
  Proof.
    intros Hn Hl Hl2 (i & Hi & ->).
    assert (Ra: 0 <= Zmod.unsigned a < 2 ^ 32) by (apply bits.unsigned_range; lia).
    rewrite Zmod.unsigned_add, Zmod.unsigned_of_Z.
    rewrite (Z.mod_small i) by lia.
    rewrite Z.mod_small by lia. lia.
  Qed.

  Lemma Below_of_Rg a n lo P : 0 <= n -> Zmod.unsigned a + n <= lo -> lo <= 2 ^ 32 -> Dom (Rg a n) P -> Below lo P.
  Proof. intros H1 H2 H3 D. eapply Dom_mono; [|exact D]. intros x Hx. eapply Rg_below; eauto. Qed.
End Layout.
