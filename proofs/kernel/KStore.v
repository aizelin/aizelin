(** * J6 : les rangements de [trap_entry] vus en logique de séparation.

    [trap_entry_correct] donne la mémoire d'arrivée comme une suite explicite de [stw]
    (écritures de mots).  Ici on montre qu'une telle suite transforme le tableau des contextes
    ([array scalar32 4 cbase ctxs]) en le tableau où les mots écrits ont changé ([setn]), sans toucher
    au reste de la mémoire. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Utility.Encode coqutil.Map.SortedList.
Require Import coqutil.Map.SortedListZ coqutil.Word.LittleEndianList.
Require Import coqutil.Map.Memory.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require Import riscv.Platform.MinimalMMIO riscv.Platform.RiscvMachine riscv.Spec.Primitives.
Require Import KArr Kernel KTrapIrq KCompile.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelTrip processor.KernelSaves processor.KernelEntry.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.

Section Store.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).
  Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).

  Lemma unsigned_regToInt32 (w : word) : Zmod.unsigned (regToInt32 w) = Zmod.unsigned w.
  Proof.
    change (Zmod.unsigned (Zmod.of_Z (2 ^ 32) (Zmod.unsigned w)) = Zmod.unsigned w).
    rewrite Zmod.unsigned_of_Z. apply Z.mod_small. exact (bits.unsigned_range w ltac:(lia)).
  Qed.

  Lemma stw_scalar (a v w : word) (Rest : mem32 -> Prop) (m : mem32) :
    (scalar32 a v * Rest)%sep m ->
    (scalar32 a w * Rest)%sep (Map.Memory.unchecked_store_bytes m a (le_split 4 (Zmod.unsigned w))).
  Proof.
    intros H.
    pose proof (Scalars.store_Z_of_sep Syntax.access_size.four a (Zmod.unsigned v) (Zmod.unsigned w) Rest m
                  (fun m1 => (scalar32 a w * Rest)%sep m1) H (fun m1 H1 => H1)) as (m1 & Hs & Hp).
    unfold Map.Memory.store_Z, Map.Memory.store_bytes in Hs.
    destruct (Map.Memory.load_bytes m a _) in Hs; [|discriminate].
    injection Hs as <-. exact Hp.
  Qed.

  Lemma stw_array (cbase : word) (ctxs : list word) idx (w : word) R (m : mem32) ctx o :
    (idx < length ctxs)%nat -> slot ctx o = addr_at (bits.of_Z 32 4) cbase idx ->
    (array scalar32 (bits.of_Z 32 4) cbase ctxs * R)%sep m ->
    (array scalar32 (bits.of_Z 32 4) cbase (setn idx w ctxs) * R)%sep (stw ctx o w m).
  Proof.
    intros Hi Hs Hm.
    destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) cbase idx ctxs R m Hi Hm) as (Rest & Hc & Hb).
    unfold stw. rewrite Hs, unsigned_regToInt32.
    apply Hb. exact (stw_scalar _ _ w _ _ Hc).
  Qed.

  Lemma slot_addr (cbase : word) p k :
    slot (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat p))) (4 * Z.of_nat k)
    = addr_at (bits.of_Z 32 4) cbase (36 * p + k).
  Proof.
    rewrite (ctx_addr cbase p k (4 * Z.of_nat k) eq_refl).
    unfold slot, Utility.add, ZToReg. rewrite <- nextctx_eq. reflexivity.
  Qed.

  (** Les mots du contexte du processus [p] après la suite de rangements [L]. *)
  Definition saves_ctxs (p : nat) (regs : regsT) (L : list (Z * Z)) (ctxs : list word) : list word :=
    fold_left (fun cs ro => setn (36 * p + Z.to_nat (snd ro / 4)) (getReg regs (fst ro)) cs) L ctxs.

  Lemma length_saves_ctxs p regs L ctxs :
    (forall ro, In ro L -> (36 * p + Z.to_nat (snd ro / 4) < length ctxs)%nat) ->
    length (saves_ctxs p regs L ctxs) = length ctxs.
  Proof.
    revert ctxs. induction L as [|ro L IH]; intros ctxs H; [reflexivity|].
    cbn [saves_ctxs fold_left].
    change (length (saves_ctxs p regs L (setn (36 * p + Z.to_nat (snd ro / 4)) (getReg regs (fst ro)) ctxs)) = length ctxs).
    rewrite IH.
    - apply length_setn. apply H. left. reflexivity.
    - intros ro' Hro'. rewrite length_setn by (apply H; left; reflexivity). apply H. right. exact Hro'.
  Qed.

  Lemma saves_array (cbase : word) (p : nat) (regs : regsT) (L : list (Z * Z)) :
    forall ctxs R (m : mem32),
      (forall ro, In ro L -> exists k, snd ro = 4 * Z.of_nat k /\ (36 * p + k < length ctxs)%nat) ->
      (array scalar32 (bits.of_Z 32 4) cbase ctxs * R)%sep m ->
      (array scalar32 (bits.of_Z 32 4) cbase (saves_ctxs p regs L ctxs) * R)%sep
        (saves_mem (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat p))) regs L m).
  Proof.
    induction L as [|[r o] L IH]; intros ctxs R m Hk Hm; [exact Hm|].
    cbn [saves_ctxs saves_mem fold_left fst snd].
    destruct (Hk (r, o) (or_introl eq_refl)) as (k & Ho & Hb). cbn [snd] in Ho.
    assert (Hdiv: Z.to_nat (o / 4) = k) by (rewrite Ho; rewrite Z.mul_comm, Z.div_mul by lia; lia).
    rewrite Hdiv.
    apply (IH (setn (36 * p + k) (getReg regs r) ctxs) R).
    - intros ro' Hro'. destruct (Hk ro' (or_intror Hro')) as (k' & Ho' & Hb'). exists k'. split; [exact Ho'|].
      rewrite length_setn by exact Hb. exact Hb'.
    - apply stw_array; [exact Hb| |exact Hm].
      rewrite Ho. apply slot_addr.
  Qed.

  Lemma saves_mem_congr ctx (regs regs' : regsT) (L : list (Z * Z)) (m : mem32) :
    (forall ro, In ro L -> getReg regs (fst ro) = getReg regs' (fst ro)) ->
    saves_mem ctx regs L m = saves_mem ctx regs' L m.
  Proof.
    revert m. induction L as [|[r o] L IH]; intros m H; [reflexivity|].
    cbn [saves_mem].
    assert (E: getReg regs r = getReg regs' r) by exact (H (r, o) (or_introl eq_refl)).
    rewrite E.
    apply IH. intros ro Hro. apply H. right. exact Hro.
  Qed.

  (** Le tableau des contextes après [trap_entry] pour le processus [p]. *)
  Definition entry_ctxs (p : nat) (regs0 : regsT) (h0 : HW) (ctxs : list word) : list word :=
    setn (36 * p + 34) (ZToReg (h_mtval h0)) (setn (36 * p + 33) (ZToReg (h_mcause h0))
      (setn (36 * p + 32) (ZToReg (h_mepc h0)) (setn (36 * p + 2) (getReg regs0 2)
        (saves_ctxs p regs0 save_list ctxs)))).

  Lemma entry_mem_array (cbase : word) (p : nat) (regs0 : regsT) (h0 : HW) (ctxs : list word) R (mem0 mem' : mem32) :
    (36 * p + 35 <= length ctxs)%nat ->
    (array scalar32 (bits.of_Z 32 4) cbase ctxs * R)%sep mem0 ->
    mem' = stw (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat p))) 136 (ZToReg (h_mtval h0))
             (stw (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat p))) 132 (ZToReg (h_mcause h0))
               (stw (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat p))) 128 (ZToReg (h_mepc h0))
                 (stw (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat p))) 8 (getReg regs0 2)
                   (saves_mem (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat p))) regs0 save_list mem0)))) ->
    (array scalar32 (bits.of_Z 32 4) cbase (entry_ctxs p regs0 h0 ctxs) * R)%sep mem'.
  Proof.
    intros Hl Hm ->.
    assert (Hsv: forall ro, In ro save_list -> exists k, snd ro = 4 * Z.of_nat k /\ (36 * p + k < length ctxs)%nat).
    { intros ro Hro. cbv [save_list] in Hro. apply in_map_iff in Hro as [r [<- Hr]]. cbn [snd].
      pose proof (save_regs_range (width := 32) r Hr) as Rg.
      pose proof (Z2Nat.id r ltac:(lia)) as Hid.
      exists (Z.to_nat r). split; [rewrite Hid; reflexivity|]. lia. }
    pose proof (saves_array cbase p regs0 save_list ctxs R mem0 Hsv Hm) as H1.
    assert (Hlen1: length (saves_ctxs p regs0 save_list ctxs) = length ctxs).
    { apply length_saves_ctxs. intros ro Hro. destruct (Hsv ro Hro) as (k & Hk & Hb).
      assert (Z.to_nat (snd ro / 4) = k) by (rewrite Hk, Z.mul_comm, Z.div_mul by lia; apply Nat2Z.id). lia. }
    unfold entry_ctxs.
    set (c0 := saves_ctxs p regs0 save_list ctxs) in *.
    set (c1 := setn (36 * p + 2) (getReg regs0 2) c0).
    set (c2 := setn (36 * p + 32) (ZToReg (h_mepc h0)) c1).
    set (c3 := setn (36 * p + 33) (ZToReg (h_mcause h0)) c2).
    assert (l1: length c1 = length ctxs) by (subst c1; rewrite length_setn by lia; exact Hlen1).
    assert (l2: length c2 = length ctxs) by (subst c2; rewrite length_setn by lia; exact l1).
    assert (l3: length c3 = length ctxs) by (subst c3; rewrite length_setn by lia; exact l2).
    apply stw_array; [lia| exact (slot_addr cbase p 34)|].
    apply stw_array; [lia| exact (slot_addr cbase p 33)|].
    apply stw_array; [lia| exact (slot_addr cbase p 32)|].
    apply stw_array; [lia| exact (slot_addr cbase p 2)|].
    exact H1.
  Qed.

  Lemma length_entry_ctxs (p : nat) (regs0 : regsT) (h0 : HW) (ctxs : list word) :
    (36 * p + 35 <= length ctxs)%nat -> length (entry_ctxs p regs0 h0 ctxs) = length ctxs.
  Proof.
    intros Hl.
    assert (Hlen1: length (saves_ctxs p regs0 save_list ctxs) = length ctxs).
    { apply length_saves_ctxs. intros ro Hro. cbv [save_list] in Hro.
      apply in_map_iff in Hro as [ r [ <- Hr ] ]. cbn [snd].
      pose proof (save_regs_range (width := 32) r Hr) as Rg.
      assert (Hd: Z.to_nat (4 * r / 4) = Z.to_nat r) by (rewrite Z.mul_comm, Z.div_mul by lia; reflexivity).
      rewrite Hd. lia. }
    unfold entry_ctxs.
    set (c0 := saves_ctxs p regs0 save_list ctxs) in *.
    set (c1 := setn (36 * p + 2) (getReg regs0 2) c0).
    set (c2 := setn (36 * p + 32) (ZToReg (h_mepc h0)) c1).
    set (c3 := setn (36 * p + 33) (ZToReg (h_mcause h0)) c2).
    assert (l1: length c1 = length ctxs) by (subst c1; rewrite length_setn by lia; exact Hlen1).
    assert (l2: length c2 = length ctxs) by (subst c2; rewrite length_setn by lia; exact l1).
    assert (l3: length c3 = length ctxs) by (subst c3; rewrite length_setn by lia; exact l2).
    rewrite length_setn by lia. exact l3.
  Qed.
End Store.
