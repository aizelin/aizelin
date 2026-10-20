(** * J6 : confinement du mode utilisateur (première partie : la machine de base).

    Un programme utilisateur est confiné par la PMP : ses rangements ne touchent pas la mémoire du
    noyau.  Ce fichier établit la brique de base, sur [MinimalMMIO] :

    - [BC K b b'] : « la machine [b'] se déduit de [b] sans toucher aux octets de [K] » : même domaine
      mémoire, octets de [K] inchangés, les adresses exécutables ne font que diminuer et celles de [K]
      sont conservées, les registres définis le restent ;
    - [interpret_action_BC] : une primitive qui n'est pas un rangement, ou un rangement dont la
      fenêtre évite [K], conserve [BC] (et la postcondition).  Le lemme porte sur la plateforme de
      base ; [KernelConf2.v] le remonte à la plateforme privilégiée. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import coqutil.Map.Properties.
Require Import coqutil.Map.OfListWord.
Require Import coqutil.Z.Lia.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Import ListNotations.

Local Open Scope Z_scope.

Section KernelConf.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.

  (** [x] est un octet de la fenêtre de [n] octets à partir de [a]. *)
  Definition inwin (a x: word) (n: nat) : Prop := Zmod.unsigned (Zmod.sub x a) < Z.of_nat n.

  Definition BC (K: word -> Prop) (b b': RiscvMachine) : Prop :=
    map.same_domain b.(getMem) b'.(getMem) /\
    (forall x, K x -> map.get b'.(getMem) x = map.get b.(getMem) x) /\
    (forall x, In x b'.(getXAddrs) -> In x b.(getXAddrs)) /\
    (forall x, K x -> In x b.(getXAddrs) -> In x b'.(getXAddrs)) /\
    (forall r, (exists v, map.get b.(getRegs) r = Some v) -> exists v, map.get b'.(getRegs) r = Some v).

  Lemma BC_refl K b : BC K b b.
  Proof.
    exact (conj (map.same_domain_refl _) (conj (fun x _ => eq_refl) (conj (fun x H => H)
             (conj (fun x _ H => H) (fun r H => H))))).
  Qed.

  Lemma BC_trans K b1 b2 b3 : BC K b1 b2 -> BC K b2 b3 -> BC K b1 b3.
  Proof.
    intros (A1 & A2 & A3 & A4 & A5) (B1 & B2 & B3 & B4 & B5).
    refine (conj (map.same_domain_trans _ _ _ A1 B1) (conj _ (conj _ (conj _ _)))).
    - intros x Hx. rewrite (B2 x Hx). exact (A2 x Hx).
    - intros x Hx. exact (A3 x (B3 x Hx)).
    - intros x Hk Hin. exact (B4 x Hk (A4 x Hk Hin)).
    - intros r Hr. exact (B5 r (A5 r Hr)).
  Qed.

  (** Les adresses exécutables d'après un rangement. *)
  Lemma inv_sub n : forall (a: word) (xa : list word) b,
    In b (invalidateWrittenXAddrs n a xa) -> In b xa.
  Proof.
    induction n as [|n IH]; intros a xa b H; [exact H|].
    cbn [invalidateWrittenXAddrs] in H. unfold removeXAddr in H. apply filter_In in H as [H _]. exact (IH _ _ _ H).
  Qed.

  Lemma add_succ (a : word) (i : nat) :
    Zmod.add (Zmod.add a (Zmod.of_Z (2 ^ width) 1)) (bits.of_Z width (Z.of_nat i))
    = Zmod.add a (bits.of_Z width (Z.of_nat (S i))).
  Proof.
    apply Zmod.unsigned_inj. rewrite !Zmod.unsigned_add, !Zmod.unsigned_of_Z. rewrite Nat2Z.inj_succ.
    subst width. change (2 ^ 32) with 4294967296.
    Z.div_mod_to_equations. lia.
  Qed.

  Lemma add_zero (a : word) : Zmod.add a (bits.of_Z width (Z.of_nat 0)) = a.
  Proof.
    apply Zmod.unsigned_inj. rewrite Zmod.unsigned_add, Zmod.unsigned_of_Z.
    pose proof (bits.unsigned_range a ltac:(lia)) as R.
    subst width. change (2 ^ 32) with 4294967296 in *.
    cbn [Z.of_nat]. Z.div_mod_to_equations. lia.
  Qed.

  Lemma inv_keep n : forall (a: word) (xa : list word) b, In b xa ->
    (forall i, (i < n)%nat -> b <> Zmod.add a (bits.of_Z width (Z.of_nat i))) ->
    In b (invalidateWrittenXAddrs n a xa).
  Proof.
    induction n as [|n IH]; intros a xa b H Hn; [exact H|].
    cbn [invalidateWrittenXAddrs]. unfold removeXAddr. apply filter_In. split.
    - apply IH; [exact H|]. intros i Hi E. apply (Hn (S i) ltac:(lia)).
      rewrite E. exact (add_succ a i).
    - apply Bool.negb_true_iff. apply Bool.not_true_is_false. intros E.
      apply Zmod.eqb_eq in E. apply (Hn 0%nat ltac:(lia)). rewrite <- E.
      symmetry. exact (add_zero a).
  Qed.

  (** Hors de la fenêtre, [x] n'est pas dans l'empreinte [footprint a n]. *)
  Lemma not_inwin_footprint (a x: word) n : Z.of_nat n <= 2 ^ width -> ~ inwin a x n ->
    forall i, (i < n)%nat -> x <> Zmod.add a (bits.of_Z width (Z.of_nat i)).
  Proof.
    intros Hsz Hn i Hi E. apply Hn. clear Hn. unfold inwin. rewrite E.
    replace (Zmod.sub (Zmod.add a (bits.of_Z width (Z.of_nat i))) a) with (bits.of_Z width (Z.of_nat i)).
    2: { apply Zmod.unsigned_inj. rewrite Zmod.unsigned_sub, Zmod.unsigned_add, Zmod.unsigned_of_Z.
         subst width. Z.div_mod_to_equations. lia. }
    rewrite Zmod.unsigned_of_Z.
    assert (Z.of_nat i < Z.of_nat n) by lia.
    rewrite Z.mod_small; [lia|]. split; [lia|]. lia.
  Qed.

  (** Un rangement de [n] octets ne modifie que sa fenêtre. *)
  Lemma store_bytes_other n (m m': Mem) (a: word) (v: bits (8 * Z.of_nat n)) x :
    Memory.store_bytes n m a v = Some m' -> ~ inwin a x n -> map.get m' x = map.get m x.
  Proof.
    unfold Memory.store_bytes, coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes.
    destruct (coqutil.Map.Memory.load_bytes m a (length (LittleEndianList.le_split n (Zmod.unsigned v)))) eqn:E;
      [|discriminate].
    intros H. injection H as <-. intros Hn.
    unfold coqutil.Map.Memory.unchecked_store_bytes.
    apply map.get_putmany_left.
    destruct (map.get (map.of_list_word_at a (LittleEndianList.le_split n (Zmod.unsigned v))) x) eqn:G.
    - exfalso. apply Hn.
      assert (Hd: map.get (map.of_list_word_at a (LittleEndianList.le_split n (Zmod.unsigned v))) x <> None)
        by (rewrite G; discriminate).
      assert (Hpos: 0 < width) by (rewrite Hw; lia).
      pose proof (proj1 (map.get_of_list_word_at_domain Hpos a _ x) Hd) as Hd'.
      rewrite LittleEndianList.length_le_split in Hd'.
      unfold inwin. lia.
    - exact G.
  Qed.

  Definition okp (K: word -> Prop) (p: riscv_primitive) : Prop :=
    match p with
    | StoreByte _ a _ => forall x, K x -> ~ inwin a x 1
    | StoreHalf _ a _ => forall x, K x -> ~ inwin a x 2
    | StoreWord _ a _ => forall x, K x -> ~ inwin a x 4
    | StoreDouble _ a _ => forall x, K x -> ~ inwin a x 8
    | _ => True
    end.

  Lemma store_BC K n s a v (mach: RiscvMachine) Q :
    (forall x, K x -> ~ inwin a x n) -> Z.of_nat n <= 2 ^ width ->
    MinimalMMIO.store n s a v mach Q ->
    MinimalMMIO.store n s a v mach (fun m => Q m /\ BC K mach m).
  Proof.
    intros Hk Hsz H. unfold MinimalMMIO.store in *.
    assert (Hxa: forall xa, (forall x, In x (invalidateWrittenXAddrs n a xa) -> In x xa) /\
                            (forall x, K x -> In x xa -> In x (invalidateWrittenXAddrs n a xa))).
    { intros xa. split; [intros x Hx; exact (inv_sub _ _ _ _ Hx)|].
      intros x Hkx Hin. apply inv_keep; [exact Hin|]. exact (not_inwin_footprint a x n Hsz (Hk x Hkx)). }
    destruct (Memory.store_bytes n mach.(getMem) a v) as [m'|] eqn:E.
    - split; [exact H|].
      destruct mach as [regs pc npc mem xa lg tr]. cbn [getMem getXAddrs getRegs] in *.
      destruct (Hxa xa) as [X1 X2].
      refine (conj (Memory.store_bytes_preserves_domain _ _ _ _ _ E) (conj _ (conj X1 (conj X2 _)))).
      + intros x Hkx. exact (store_bytes_other _ _ _ _ _ x E (Hk x Hkx)).
      + intros r Hr. exact Hr.
    - unfold MinimalMMIO.nonmem_store in *. destruct H as (A & B & C).
      refine (conj A (conj B (conj C _))).
      destruct mach as [regs pc npc mem xa lg tr]. cbn [getMem getXAddrs getRegs] in *.
      destruct (Hxa xa) as [X1 X2].
      refine (conj (map.same_domain_refl _) (conj (fun x _ => eq_refl) (conj X1 (conj X2 (fun r H => H))))).
  Qed.

  Lemma size_ok n : (n <= 8)%nat -> Z.of_nat n <= 2 ^ width.
  Proof. intros H. rewrite Hw. change (2 ^ 32) with 4294967296. lia. Qed.

  Lemma nonmem_load_BC K n s a (mach: RiscvMachine) (P: bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
    MinimalMMIO.nonmem_load n s a mach P ->
    MinimalMMIO.nonmem_load n s a mach (fun v m => P v m /\ BC K mach m).
  Proof.
    intros (A & B & C & D). refine (conj A (conj B (conj C _))). intros v Hv.
    refine (conj (D v Hv) _). destruct mach. exact (BC_refl _ _).
  Qed.

  Lemma load_BC K n s a (mach: RiscvMachine) (P: bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
    ((s = Fetch -> isXAddr4 a mach.(getXAddrs)) /\ match Memory.load_bytes n mach.(getMem) a with
     | Some v => P v mach | None => MinimalMMIO.nonmem_load n s a mach P end) ->
    ((s = Fetch -> isXAddr4 a mach.(getXAddrs)) /\ match Memory.load_bytes n mach.(getMem) a with
     | Some v => P v mach /\ BC K mach mach | None => MinimalMMIO.nonmem_load n s a mach (fun v m => P v m /\ BC K mach m) end).
  Proof.
    intros [F M]. split; [exact F|].
    destruct (Memory.load_bytes n mach.(getMem) a); [exact (conj M (BC_refl _ _)) | exact (nonmem_load_BC K _ _ _ _ _ M)].
  Qed.

  Lemma setReg_defined (regs: Registers) (reg: Z) (v: word) r :
    (exists v0, map.get regs r = Some v0) -> exists v1, map.get (MinimalMMIO.setReg reg v regs) r = Some v1.
  Proof.
    intros [v0 H0]. unfold MinimalMMIO.setReg. destruct (andb (0 <? reg) (reg <? 32)); [|exists v0; exact H0].
    rewrite map.get_put_dec. destruct (Z.eqb reg r) eqn:E.
    - exists v. reflexivity.
    - exists v0. exact H0.
  Qed.

  (** Une primitive (hors rangement dans [K]) conserve [BC] et la postcondition. *)
  Lemma interpret_action_BC K p (b: RiscvMachine) (P: primitive_result p -> RiscvMachine -> Prop) :
    okp K p ->
    MinimalMMIO.interpret_action p b P (fun _ => False) ->
    MinimalMMIO.interpret_action p b (fun r b' => P r b' /\ BC K b b') (fun _ => False).
  Proof.
    intros Hok H.
    destruct p; cbn [MinimalMMIO.interpret_action okp] in *; try contradiction H;
      first
        [ (destruct b; exact (conj H (BC_refl _ _)))
        | exact (load_BC K _ _ _ _ _ H)
        | (apply store_BC; [exact Hok | apply size_ok; lia | exact H])
        | idtac ].
    (* SetRegister *)
    destruct b as [regs pc npc mem xa lg tr]. refine (conj H _).
    refine (conj (map.same_domain_refl _) (conj (fun x _ => eq_refl) (conj (fun x H => H) (conj (fun x _ H => H) _)))).
    intros r Hr. exact (setReg_defined regs _ _ r Hr).
  Qed.
End KernelConf.
