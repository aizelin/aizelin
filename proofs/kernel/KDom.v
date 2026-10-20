(** * J6 : domaine de la mémoire et [xaddrs] après les rangements de [trap_entry].

    Lemmes pour que la machine d'arrivée au tremplin satisfasse [valid_machine] et que
    l'empreinte du code reste dans les [xaddrs] : les rangements d'un mot dans une zone lisible ne
    changent pas le domaine de la mémoire, et [invalidateWrittenXAddrs] ne retire que les octets écrits. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Datatypes.List.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode coqutil.Map.SortedList.
Require Import coqutil.Map.SortedListZ coqutil.Word.LittleEndianList.
Require Import coqutil.Map.Memory coqutil.Map.SeparationMemory.
Require Import riscv.Platform.MinimalMMIO riscv.Platform.RiscvMachine riscv.Spec.Primitives.
Require Import KCompile.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelMem processor.KernelTrip processor.KernelSaves processor.KernelEntry.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.

From Stdlib Require Import Zmod.ZmodBase Ring.
Add Ring word_ring : (Zmod.ring_theory (2 ^ 32)).

Section Dom.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

  Lemma same_domain_undef (m m' : mem32) (S : word -> Prop) :
    map.same_domain m m' -> map.undef_on m S -> map.undef_on m' S.
  Proof.
    intros [_ H2] Hu k Hk. specialize (Hu k Hk). rewrite map.get_empty in Hu |- *.
    destruct (map.get m' k) eqn:E; [|reflexivity].
    destruct (H2 k _ E) as (v2 & Hv). rewrite Hv in Hu. discriminate.
  Qed.

  Lemma option_all_dom (m m' : mem32) (l : list word) :
    map.same_domain m m' ->
    option_all (List.map (map.get m) l) <> None -> option_all (List.map (map.get m') l) <> None.
  Proof.
    intros [Hd _]. induction l as [|a l IH]; cbn [List.map option_all]; [congruence|].
    destruct (map.get m a) as [v|] eqn:E; [|intros H; exfalso; apply H; reflexivity].
    destruct (Hd a v E) as (v2 & Hv2). rewrite Hv2.
    destruct (option_all (List.map (map.get m) l)) as [bs|] eqn:E2; [|intros H; exfalso; apply H; reflexivity].
    intros _. destruct (option_all (List.map (map.get m') l)) as [bs2|] eqn:E3; [congruence|].
    exfalso. exact (IH ltac:(congruence) eq_refl).
  Qed.

  Lemma load_Z_dom (m m' : mem32) p z :
    map.same_domain m m' -> Map.Memory.load_Z m p 4 = Some z -> exists z', Map.Memory.load_Z m' p 4 = Some z'.
  Proof.
    intros Hd H. cbv [Map.Memory.load_Z Map.Memory.load_bytes] in H |- *.
    destruct (option_all (List.map (map.get m) (footprint p 4))) as [bs|] eqn:E; [|discriminate].
    destruct (option_all (List.map (map.get m') (footprint p 4))) as [bs'|] eqn:E'.
    - eexists. reflexivity.
    - exfalso. refine (option_all_dom m m' _ Hd _ E'). rewrite E. discriminate.
  Qed.

  Lemma stw_dom ctx o w (m : mem32) :
    (exists z, Map.Memory.load_Z m (slot ctx o) 4 = Some z) -> map.same_domain m (stw ctx o w m).
  Proof.
    intros (z & Hz). unfold stw.
    assert (Hwp: 0 < 32) by lia.
    refine (same_domain_store_bytes Hwp _ _ m _ _).
    cbv [Map.Memory.load_Z] in Hz.
    destruct (Map.Memory.load_bytes m (slot ctx o) 4) as [bs|] eqn:E; [|discriminate].
    cbv [Map.Memory.store_bytes]. rewrite length_le_split, E. reflexivity.
  Qed.

  Lemma same_domain_trans (m1 m2 m3 : mem32) :
    map.same_domain m1 m2 -> map.same_domain m2 m3 -> map.same_domain m1 m3.
  Proof.
    intros [A1 B1] [A2 B2]. split.
    - intros k v H. destruct (A1 k v H) as (v2 & H2). exact (A2 k v2 H2).
    - intros k v H. destruct (B2 k v H) as (v2 & H2). exact (B1 k v2 H2).
  Qed.

  (** Les mots de la zone de contexte sont tous lisibles. *)
  Definition Qzone ctx (m : mem32) : Prop :=
    forall o, zone_p o -> exists z, Map.Memory.load_Z m (slot ctx o) 4 = Some z.

  Lemma stw_Qzone ctx o w (m : mem32) :
    Qzone ctx m -> zone_p o ->
    map.same_domain m (stw ctx o w m) /\ Qzone ctx (stw ctx o w m).
  Proof.
    intros HQ Ho. assert (Hd: map.same_domain m (stw ctx o w m)) by (apply stw_dom; exact (HQ o Ho)).
    split; [exact Hd|]. intros o' Ho'. destruct (HQ o' Ho') as (z & Hz).
    exact (load_Z_dom m _ _ z Hd Hz).
  Qed.

  Lemma saves_mem_dom ctx (regs : @Interface.map.rep Z word KCompile.localsL32) (L : list (Z * Z)) (m : mem32) :
    Qzone ctx m -> (forall ro, In ro L -> zone_p (snd ro)) ->
    map.same_domain m (saves_mem ctx regs L m) /\ Qzone ctx (saves_mem ctx regs L m).
  Proof.
    revert m. induction L as [|[r o] L IH]; intros m HQ Hz.
    - split; [split; intros k v H; exists v; exact H|exact HQ].
    - cbn [saves_mem]. destruct (stw_Qzone ctx o (getReg regs r) m HQ (Hz (r, o) (or_introl eq_refl))) as [D1 Q1].
      destruct (IH _ Q1 (fun ro Hro => Hz ro (or_intror Hro))) as [D2 Q2].
      split; [exact (same_domain_trans _ _ _ D1 D2)|exact Q2].
  Qed.

  (** [xaddrs] *)
  Lemma inv_sub n : forall a (xa : list word) b, In b (invalidateWrittenXAddrs (width := 32) n a xa) -> In b xa.
  Proof.
    induction n as [|n IH]; intros a xa b H; [exact H|].
    cbn [invalidateWrittenXAddrs] in H. unfold removeXAddr in H. apply filter_In in H as [H _]. exact (IH _ _ _ H).
  Qed.

  Lemma add_succ (a : word) (i : nat) :
    Zmod.add (Zmod.add a (Zmod.of_Z (2 ^ 32) 1)) (bits.of_Z 32 (Z.of_nat i))
    = Zmod.add a (bits.of_Z 32 (Z.of_nat (S i))).
  Proof.
    apply Zmod.unsigned_inj. rewrite !Zmod.unsigned_add, !Zmod.unsigned_of_Z. rewrite Nat2Z.inj_succ.
    change (2 ^ 32) with 4294967296.
    Z.div_mod_to_equations. lia.
  Qed.

  Lemma add_zero (a : word) : Zmod.add a (bits.of_Z 32 (Z.of_nat 0)) = a.
  Proof.
    apply Zmod.unsigned_inj. rewrite Zmod.unsigned_add, Zmod.unsigned_of_Z.
    pose proof (bits.unsigned_range a ltac:(lia)) as R.
    change (2 ^ 32) with 4294967296 in *.
    cbn [Z.of_nat]. Z.div_mod_to_equations. lia.
  Qed.

  Lemma inv_keep n : forall a (xa : list word) b, In b xa ->
    (forall i, (i < n)%nat -> b <> Zmod.add a (bits.of_Z 32 (Z.of_nat i))) -> In b (invalidateWrittenXAddrs (width := 32) n a xa).
  Proof.
    induction n as [|n IH]; intros a xa b H Hn; [exact H|].
    cbn [invalidateWrittenXAddrs]. unfold removeXAddr. apply filter_In. split.
    - apply IH; [exact H|]. intros i Hi E. apply (Hn (S i) ltac:(lia)).
      rewrite E. exact (add_succ a i).
    - apply Bool.negb_true_iff. apply Bool.not_true_is_false. intros E.
      apply Zmod.eqb_eq in E. apply (Hn 0%nat ltac:(lia)). rewrite <- E.
      symmetry. exact (add_zero a).
  Qed.

  Lemma saves_xa_sub ctx (L : list (Z * Z)) : forall (xa : list word) b, In b (saves_xa ctx L xa) -> In b xa.
  Proof.
    induction L as [|[r o] L IH]; intros xa b H; [exact H|].
    cbn [saves_xa] in H. exact (inv_sub _ _ _ _ (IH _ _ H)).
  Qed.

  Lemma saves_xa_keep ctx (L : list (Z * Z)) : forall (xa : list word) b, In b xa ->
    (forall ro, In ro L -> forall i, (i < 4)%nat -> b <> Zmod.add (slot ctx (snd ro)) (bits.of_Z 32 (Z.of_nat i))) ->
    In b (saves_xa ctx L xa).
  Proof.
    induction L as [|[r o] L IH]; intros xa b H Hn; [exact H|].
    cbn [saves_xa]. apply IH.
    - apply inv_keep; [exact H|]. intros i Hi. exact (Hn (r, o) (or_introl eq_refl) i Hi).
    - intros ro Hro. exact (Hn ro (or_intror Hro)).
  Qed.
End Dom.
