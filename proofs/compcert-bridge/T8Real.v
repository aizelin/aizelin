(** * T8 (lot L3) : l'interprétation réduite [ia] de T8Sim.v est une restriction de celle de riscv-coq.

    Les calculs de T8Sim.v, T8Mem.v, T8Link.v tournent dans [free.interp ia] : une machine réduite ([st] : registres, [pc],
    [npc], octets de mémoire rangés à [MB + adresse]).  Ce fichier relie ce modèle à l'interprétation réelle.

    CE QUI EST DÉMONTRÉ.
    - [Rm Dom s b] : relation entre l'état réduit [s] et la machine réelle [b] ([RiscvMachine] : registres 0..31 lus par
      [MinimalMMIO.getReg], [pc], [npc], tout octet de la mémoire à cartes [getMem] est celui de [s], et le domaine [Dom]
      est dans le domaine de [getMem]).
    - [ia_restriction] : pour chacune des six primitives de [ia] ([GetRegister], [SetRegister], [GetPC], [SetPC],
      [LoadByte], [StoreWord]), si [Rm] et la garde [Grd] tiennent et que [ia] satisfait [P], alors
      [MinimalMMIO.interpret_action] satisfait la même postcondition sur un état d'arrivée en relation.  Gardes : numéro de
      registre dans [0, 32) ; accès de source [Execute] dont les octets sont dans [Dom] (la mémoire réduite, elle, répond
      pour toute adresse).
    - [run_restriction] : tout calcul de la monade libre (donc [execute i]) qui réussit dans [ia] avec ses gardes à chaque
      pas réussit dans MinimalMMIO ; [iaG_ia] : [iaG] (garde ajoutée) implique [ia].
    - [ia_restriction_priv], [run_restriction_priv] : de même pour [PrivPlatform.interpret_priv] (celle de [KHw]) : mêmes
      relation et gardes, plus la garde PMP [pmp_gate] vraie pour les accès, dans le mode et les CSR courants ; [Rp] ne
      change ni les CSR ni le mode.
    - [translate_is_return] : [translate] est [Return] dans l'instance du dépôt (aucune traduction, aucun contrôle
      d'alignement) : aucun cas à relier.
    - [cycle_restriction] : un cycle ([execute i] puis [endCycleNormal]) ; [Rc] (début de cycle : [npc = pc + 4]) ; le
      résultat est [Rc] sur l'état d'arrivée.  [stepG_step] : [stepG] implique [T8Sim.step].

    - [run1_restriction] : le cycle complet de [run1] ([getPC], [leakEvent], [loadWord Fetch], décodage, [leakage_of_instr],
      [execute], [endCycleNormal]) pour [IInstruction i] de mot [w] lu au [pc] (octets en mémoire, adresse exécutable), sous
      [stepG] et [LeakOK] (le programme de fuite ne lit que des registres), établi pour les dix formes ([leak_addi]…).
    - la réciproque [T8Sim.step i s P] ⇒ [stepG Dom i s P] sous les gardes, pour [Addi], [Add], [Lui], [Slli], [Auipc], [Lbu],
      [Sw], [Jal], [Jalr], [Beq] ([stepG_addi]…), soit les dix formes de T8Step.v.

    - [run_restriction_metric], [run_restriction_priv_metric] : mêmes énoncés pour MetricMinimalMMIO et pour PrivPlatform à
      métriques ([MPrivMachine], celle des preuves du noyau, [Rpm]).

    CE QUI NE L'EST PAS.
    - les lemmes par forme ([stepG_*], [leak_*], [cycle_restriction], [run1_restriction]) pour la monade à métriques :
      ses programmes sont ceux de la monade sans métriques à la mise à jour des métriques près ; à refaire par calcul ;
    - les accès de tailles autres que l'octet lu et le mot écrit, les CSR, le mode, l'[ecall].
    Les gardes sont des hypothèses sur la trace, pas des conséquences de [ia]. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.Memory coqutil.Map.OfListWord.
Require Import coqutil.Word.LittleEndianList coqutil.Word.Bitwidth coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Spec.VirtualMemory riscv.Spec.LeakageOfInstr riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.PmpSpec riscv.Spec.CSRField.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem.
Import ListNotations.
Local Open Scope Z_scope.

Section Real.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation RM := (@RiscvMachine 32 Regs Mem _).

  Definition Rm (Dom: W -> Prop) (s: st) (b: RM) : Prop :=
    (forall r, 0 <= r < 32 -> getr s r = MinimalMMIO.getReg (getRegs b) r) /\
    pc s = getPc b /\ npc s = getNextPc b /\
    (forall a, match map.get (getMem b) a with Some y => rdb s a = byte.unsigned y | None => True end) /\
    (forall a, Dom a -> exists y, map.get (getMem b) a = Some y).

  Lemma urange (x: W) : 0 <= Zmod.unsigned x < 4294967296.
  Proof. pose proof (Zmod.unsigned_range x) as R. destruct R as [[R1 R2]|[R|[R1 R2]]]; [exact (conj R1 R2) | exfalso; revert R; vm_compute; discriminate | exfalso; assert (H0: 0 <= 2^32) by (vm_compute; discriminate); lia]. Qed.

  Lemma sub_small (c x: W) : Zmod.unsigned (Zmod.sub c x) = (Zmod.unsigned c - Zmod.unsigned x) mod 4294967296.
  Proof. exact (Zmod.unsigned_sub c x). Qed.

  Lemma store_rel (m: Mem) s (x v: W) :
    (forall a, match map.get m a with Some y => rdb s a = byte.unsigned y | None => True end) ->
    forall c, match map.get (map.putmany m (map.of_list_word_at x (le_split 4 (Zmod.unsigned v)))) c with
              | Some y => rdb (storew s x v) c = byte.unsigned y | None => True end.
  Proof.
    intros H c.
    rewrite map.get_putmany_dec. rewrite (@map.get_of_list_word_at 32 ltac:(lia) byte Mem Mem_ok).
    set (d := Zmod.unsigned (Zmod.sub c x)).
    assert (Hd: d = (Zmod.unsigned c - Zmod.unsigned x) mod 4294967296) by apply sub_small.
    pose proof (urange c) as Rc. pose proof (urange x) as Rx.
    destruct (Z_lt_dec d 4) as [Hlt|Hge].
    - assert (Hd0: 0 <= d) by (pose proof (urange (Zmod.sub c x)); lia).
      assert (Hn: nth_error (le_split 4 (Zmod.unsigned v)) (Z.to_nat d) = Some (byte.of_Z (Z.shiftr (Zmod.unsigned v) (8 * Z.of_nat (Z.to_nat d))))).
      { apply nth_error_le_split. lia. }
      rewrite Hn.
      assert (Hc: c = ZToReg (Zmod.unsigned x + d)).
      { apply Zmod.unsigned_inj. rewrite unsigned_zreg. rewrite Hd. rewrite Z.add_mod_idemp_r by lia. replace (Zmod.unsigned x + (Zmod.unsigned c - Zmod.unsigned x)) with (Zmod.unsigned c) by lia. rewrite Z.mod_small by lia. reflexivity. }
      assert (Hin: rdb (storew s x v) c = Zmod.unsigned v / 256 ^ d mod 256).
      { rewrite Hc at 1. rewrite (rdb_storew_in s x v d ltac:(lia)). reflexivity. }
      rewrite Hin. rewrite byte.unsigned_of_Z. unfold byte.wrap.
      rewrite Z2Nat.id by lia. rewrite Z.shiftr_div_pow2 by lia.
      replace (2 ^ (8 * d)) with (256 ^ d) by (rewrite Z.pow_mul_r by lia; reflexivity).
      change (2^8) with 256. reflexivity.
    - assert (Hn: nth_error (le_split 4 (Zmod.unsigned v)) (Z.to_nat d) = None).
      { apply nth_error_None. rewrite length_le_split. lia. }
      rewrite Hn.
      destruct (map.get m c) eqn:Ec; [|exact I].
      rewrite rdb_storew_out; [exact (let h := H c in ltac:(rewrite Ec in h; exact h))|].
      intros j Hj Heq. apply Hge. rewrite Hd, Heq. rewrite Zminus_mod_idemp_l by lia. replace (Zmod.unsigned x + j - Zmod.unsigned x) with j by lia. rewrite Z.mod_small by lia. lia.
  Qed.

  (** Gardes : ce que le calcul réduit suppose et que la machine réelle vérifie (numéros de registres du décodeur,
      accès mémoire de source [Execute] dans le domaine de la mémoire). *)
  Definition Grd (Dom: W -> Prop) (a: @riscv_primitive 32 _) : Prop :=
    match a with
    | GetRegister r => 0 <= r < 32
    | SetRegister r _ => 0 <= r < 32
    | LoadByte c x => c = Execute /\ Dom x
    | StoreWord c x _ => c = Execute /\ forall i, (i < 4)%nat -> Dom (Zmod.add x (bits.of_Z 32 (Z.of_nat i)))
    | _ => True
    end.

  Lemma getr_setr s r v r' :
    getr (setr s r v) r' = if r =? 0 then getr s r' else (if r' =? 0 then ZToReg 0 else if r' =? r then v else regs s r').
  Proof. unfold getr, setr. destruct (r =? 0); [reflexivity|]. destruct (r' =? 0); [reflexivity|]. cbn [regs]. reflexivity. Qed.

  Lemma pc_setr s r v : pc (setr s r v) = pc s. Proof. unfold setr; destruct (r =? 0); reflexivity. Qed.
  Lemma npc_setr s r v : npc (setr s r v) = npc s. Proof. unfold setr; destruct (r =? 0); reflexivity. Qed.

  Lemma rdb_setr s r v a : 0 <= r < 32 -> rdb (setr s r v) a = rdb s a.
  Proof.
    intros Hr. unfold rdb, setr. destruct (r =? 0); [reflexivity|]. cbn [regs].
    pose proof (urange a).
    assert (Hne: MB + Zmod.unsigned a =? r = false) by (apply Z.eqb_neq; unfold MB; lia).
    rewrite Hne. reflexivity.
  Qed.

  Lemma rm_setr Dom s (b: RM) r v : Rm Dom s b -> 0 <= r < 32 ->
    Rm Dom (setr s r v) (withRegs (MinimalMMIO.setReg r v (getRegs b)) b).
  Proof.
    destruct b as [bregs bpc bnpc bmem bxa blog btr]. intros (R1 & R2 & R3 & R4 & R5) Hr.
    cbn [getRegs getPc getNextPc getMem] in R1, R2, R3, R4, R5.
    unfold Rm. cbn [getRegs getPc getNextPc getMem withRegs]. refine (conj _ (conj _ (conj _ (conj _ R5)))).
    - intros r' Hr'. rewrite getr_setr. unfold MinimalMMIO.setReg.

      destruct (r =? 0) eqn:E0.
      + apply Z.eqb_eq in E0. subst r. cbn [Z.ltb andb]. exact (R1 r' Hr').
      + apply Z.eqb_neq in E0.
        assert (H1: (0 <? r) && (r <? 32) = true) by (apply andb_true_intro; split; apply Z.ltb_lt; lia).
        rewrite H1. unfold MinimalMMIO.getReg.
        destruct (r' =? 0) eqn:E1.
        * apply Z.eqb_eq in E1. subst r'. reflexivity.
        * apply Z.eqb_neq in E1.
          assert (H2: (0 <? r') && (r' <? 32) = true) by (apply andb_true_intro; split; apply Z.ltb_lt; lia).
          rewrite H2. destruct (r' =? r) eqn:E2.
          -- apply Z.eqb_eq in E2. subst r'. rewrite map.get_put_same. reflexivity.
          -- apply Z.eqb_neq in E2. rewrite map.get_put_diff by congruence.
             specialize (R1 r' Hr'). unfold getr, MinimalMMIO.getReg in R1. rewrite (proj2 (Z.eqb_neq r' 0) E1) in R1. rewrite H2 in R1. exact R1.
    - rewrite pc_setr; exact R2.
    - rewrite npc_setr; exact R3.
    - intros a. specialize (R4 a). destruct (map.get bmem a); [|exact I]. rewrite rdb_setr by exact Hr. exact R4.
  Qed.

  Lemma prim_getreg Dom r s (b: RM) P :
    Rm Dom s b -> 0 <= r < 32 -> ia (GetRegister r) s P ->
    interpret_action (GetRegister r) b (fun v b' => exists s', Rm Dom s' b' /\ P v s') (fun _ => False).
  Proof.
    intros R G H. cbn [interpret_action]. exists s. split; [exact R|].
    destruct R as (R1 & _). specialize (R1 _ G).
    cbn [ia] in H. rewrite R1 in H. exact H.
  Qed.

  Lemma prim_setreg Dom r v s (b: RM) P :
    Rm Dom s b -> 0 <= r < 32 -> ia (SetRegister r v) s P ->
    interpret_action (SetRegister r v) b (fun v b' => exists s', Rm Dom s' b' /\ P v s') (fun _ => False).
  Proof.
    intros R G H. cbn [interpret_action]. eexists. split; [eapply rm_setr; [exact R | exact G]|]. exact H.
  Qed.

  Lemma prim_getpc Dom s (b: RM) P :
    Rm Dom s b -> ia GetPC s P ->
    interpret_action GetPC b (fun v b' => exists s', Rm Dom s' b' /\ P v s') (fun _ => False).
  Proof.
    intros R H. cbn [interpret_action]. exists s. split; [exact R|].
    destruct R as (_ & R2 & _). cbn [ia] in H. rewrite R2 in H. exact H.
  Qed.

  Lemma prim_setpc Dom v s (b: RM) P :
    Rm Dom s b -> ia (SetPC v) s P ->
    interpret_action (SetPC v) b (fun v b' => exists s', Rm Dom s' b' /\ P v s') (fun _ => False).
  Proof.
    intros R H. destruct b as [bregs bpc bnpc bmem bxa blog btr].
    destruct R as (R1 & R2 & R3 & R4 & R5). cbn [getRegs getPc getNextPc getMem] in R1, R2, R3, R4, R5.
    cbn [interpret_action]. eexists. split; [|exact H].
    unfold Rm. cbn [getRegs getPc getNextPc getMem withNextPc].
    refine (conj R1 (conj R2 (conj eq_refl (conj R4 R5)))).
  Qed.

  Lemma prim_loadbyte Dom c x s (b: RM) P :
    Rm Dom s b -> c = Execute -> Dom x -> ia (LoadByte c x) s P ->
    interpret_action (LoadByte c x) b (fun v b' => exists s', Rm Dom s' b' /\ P v s') (fun _ => False).
  Proof.
    intros R Hc Hd H. subst c.
    destruct b as [bregs bpc bnpc bmem bxa blog btr].
    pose proof R as R0. destruct R as (R1 & R2 & R3 & R4 & R5). cbn [getRegs getPc getNextPc getMem] in R1, R2, R3, R4, R5.
    destruct (R5 x Hd) as (y & Hy).
    assert (HL: load_Z bmem x 1 = Some (byte.unsigned y)).
    { unfold load_Z, coqutil.Map.Memory.load_bytes, footprint. cbn.
      change (x + Zmod.of_Z 4294967296 0)%Zmod with (x + 0)%Zmod. rewrite Zmod.add_0_r. assert (Hy2: @map.get (Zmod 4294967296) byte Mem bmem x = Some y) by exact Hy. rewrite Hy2. rewrite le_combine_1. reflexivity. }
    cbn [interpret_action]. cbv beta zeta.
    split; [intros E; discriminate E|].
    match goal with |- context [load_Z ?m ?a ?n] => assert (HL': load_Z m a n = Some (byte.unsigned y)) by exact HL; rewrite HL' end.
    exists s. split; [exact R0|].
    cbn [ia] in H. pose proof (R4 x) as R4x. rewrite Hy in R4x. rewrite R4x in H. exact H.
  Qed.

  Lemma npc_storew s a v : npc (storew s a v) = npc s. Proof. reflexivity. Qed.

  Lemma prim_storeword Dom c x v s (b: RM) P :
    Rm Dom s b -> c = Execute -> (forall i, (i < 4)%nat -> Dom (Zmod.add x (bits.of_Z 32 (Z.of_nat i)))) ->
    ia (StoreWord c x v) s P ->
    interpret_action (StoreWord c x v) b (fun v b' => exists s', Rm Dom s' b' /\ P v s') (fun _ => False).
  Proof.
    intros R Hc Hd H. subst c.
    destruct b as [bregs bpc bnpc bmem bxa blog btr].
    destruct R as (R1 & R2 & R3 & R4 & R5). cbn [getRegs getPc getNextPc getMem] in R1, R2, R3, R4, R5.
    set (M' := map.putmany bmem (map.of_list_word_at x (le_split 4 (Zmod.unsigned v)))).
    assert (HLB: exists bs, coqutil.Map.Memory.load_bytes bmem x (length (le_split 4 (Zmod.unsigned v))) = Some bs).
    { rewrite length_le_split. apply coqutil.Map.Memory.load_bytes_all.
      intros i Hi. exact (R5 _ (Hd i Hi)). }
    destruct HLB as (bs & HLB).
    assert (HS: riscv.Platform.Memory.store_bytes 4 bmem x v = Some M').
    { unfold riscv.Platform.Memory.store_bytes, store_Z, coqutil.Map.Memory.store_bytes.
      match goal with |- context [coqutil.Map.Memory.load_bytes ?m ?a ?n] => assert (E: coqutil.Map.Memory.load_bytes m a n = Some bs) by exact HLB; rewrite E end. reflexivity. }
    unfold interpret_action, store.
    match goal with |- context [riscv.Platform.Memory.store_bytes ?n ?m ?a ?w] =>
      assert (HS': riscv.Platform.Memory.store_bytes n m a w = Some M') by exact HS; rewrite HS' end.
    cbn [getMem]. 
    exists (storew s x v). split; [|exact H].
    unfold Rm. cbn [getRegs getPc getNextPc getMem withXAddrs withMem].
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    - intros r Hr. rewrite getr_storew by (unfold MB; lia). exact (R1 r Hr).
    - rewrite pc_storew. exact R2.
    - rewrite npc_storew. exact R3.
    - exact (store_rel bmem s x v R4).
    - intros a Ha. destruct (R5 a Ha) as (y & Hy). subst M'. rewrite map.get_putmany_dec.
      destruct (map.get (map.of_list_word_at x (le_split 4 (Zmod.unsigned v))) a); [eexists; reflexivity | eexists; exact Hy].
  Qed.

  (** Lemme [ia_restriction] : pour chacune des six primitives de [ia], si la relation et la garde tiennent, ce que dit
      [ia] est exactement ce que dit l'interprétation de MinimalMMIO, avec un état d'arrivée en relation. *)
  Lemma ia_restriction Dom (a: @riscv_primitive 32 _) s (b: RM) P :
    Rm Dom s b -> Grd Dom a -> ia a s P ->
    interpret_action a b (fun v b' => exists s', Rm Dom s' b' /\ P v s') (fun _ => False).
  Proof.
    intros R G H. destruct a; try (cbn [ia] in H; contradiction); cbn [Grd] in G.
    - eapply prim_getreg; eauto.
    - eapply prim_setreg; eauto.
    - eapply prim_loadbyte; eauto; apply G.
    - eapply prim_storeword; eauto; apply G.
    - eapply prim_getpc; eauto.
    - eapply prim_setpc; eauto.
  Qed.

  Definition iaG (Dom: W -> Prop) (a: @riscv_primitive 32 _) (s: st) (P: primitive_result a -> st -> Prop) : Prop :=
    Grd Dom a /\ ia a s P.

  (** Tout calcul de la monade libre qui n'emploie que ces primitives et qui réussit dans [ia] (avec les gardes à chaque
      pas) réussit dans MinimalMMIO, avec la même postcondition sur un état en relation. *)
  Theorem run_restriction Dom T (m: free.free (@riscv_primitive 32 _) (@primitive_result 32 _) T) :
    forall s (b: RM) P, Rm Dom s b -> free.interp (iaG Dom) m s P ->
    free.interpret interpret_action m b (fun v b' => exists s', Rm Dom s' b' /\ P v s') (fun _ => False).
  Proof.
    induction m as [a k IH | x]; intros s b P R Hi.
    - rewrite free.interp_act in Hi. destruct Hi as (G & H).
      rewrite free.interpret_act.
      eapply interpret_action_weaken_post; [| |eapply ia_restriction; [exact R | exact G | exact H]].
      + intros r b' (s' & R' & Hp). eapply IH; [exact R' | exact Hp].
      + intros b' [].
    - rewrite free.interp_ret in Hi. rewrite free.interpret_ret. exists s. split; [exact R | exact Hi].
  Qed.

  Lemma iaG_ia T (m: free.free (@riscv_primitive 32 _) (@primitive_result 32 _) T) Dom :
    forall s P, free.interp (iaG Dom) m s P -> free.interp ia m s P.
  Proof.
    induction m as [a k IH | x]; intros s P Hi.
    - rewrite free.interp_act in Hi. destruct Hi as (G & H). rewrite free.interp_act.
      revert H. 
      (* monotonie de ia dans la postcondition *)
      destruct a; cbn [ia]; try contradiction; intros H; eapply IH in H; exact H.
    - rewrite free.interp_ret in Hi. exact Hi.
  Qed.

  (** * PrivPlatform : même résultat, avec la PMP (ce qui compte en mode U) *)

  Local Notation PM := (@PrivMachine 32 _ Mem Regs).

  Definition Rp (Dom: W -> Prop) (cs: PrivRegs) (md: PrivMode) (s: st) (pm: PM) : Prop :=
    Rm Dom s (pbase pm) /\ pcsrs pm = cs /\ pmode pm = md.

  (** Garde supplémentaire : la PMP, dans le mode et les registres courants, laisse passer l'accès. *)
  Definition GrdP (cs: PrivRegs) (md: PrivMode) (a: @riscv_primitive 32 _) : Prop :=
    match a with
    | LoadByte c x => pmp_gate c cs md (ld_access c) (regToZ_unsigned x) 1 = true
    | StoreWord c x _ => pmp_gate c cs md Store (regToZ_unsigned x) 4 = true
    | _ => True
    end.

  Lemma ia_restriction_priv Dom cs md (a: @riscv_primitive 32 _) s (pm: PM) P :
    Rp Dom cs md s pm -> Grd Dom a -> GrdP cs md a -> ia a s P ->
    interpret_priv a pm (fun v pm' => exists s', Rp Dom cs md s' pm' /\ P v s') (fun _ => False).
  Proof.
    destruct pm as [pb pcs pmd]. intros (R & Hcs & Hmd) G GP H. cbn [pbase pcsrs pmode] in R, Hcs, Hmd. subst pcs pmd.
    pose proof (ia_restriction Dom a s pb P R G H) as A.
    destruct a; try (cbn [ia] in H; contradiction); cbn [GrdP] in GP;
      cbn [interpret_priv pcsrs pmode pbase]; try (match type of GP with _ = _ => rewrite GP end);
      (eapply interpret_action_weaken_post; [| |exact A]);
      try (intros r b' (s' & R' & Hp); exists s'; split; [exact (conj R' (conj eq_refl eq_refl)) | exact Hp]);
      try (intros b' []).
  Qed.

  Theorem run_restriction_priv Dom cs md T (m: free.free (@riscv_primitive 32 _) (@primitive_result 32 _) T) :
    forall s (pm: PM) P, Rp Dom cs md s pm ->
    free.interp (fun a s P => iaG Dom a s P /\ GrdP cs md a) m s P ->
    free.interpret interpret_priv m pm (fun v pm' => exists s', Rp Dom cs md s' pm' /\ P v s') (fun _ => False).
  Proof.
    induction m as [a k IH | x]; intros s pm P R Hi.
    - rewrite free.interp_act in Hi. destruct Hi as ((G & H) & GP).
      rewrite free.interpret_act.
      eapply interpret_priv_weaken_post; [| |eapply ia_restriction_priv; [exact R | exact G | exact GP | exact H]].
      + intros r pm' (s' & R' & Hp). eapply IH; [exact R' | exact Hp].
      + intros b' [].
    - rewrite free.interp_ret in Hi. rewrite free.interpret_ret. exists s. split; [exact R | exact Hi].
  Qed.

  (** * [translate] : dans le programme monadique de l'instance utilisée par le dépôt, [translate] est [Return]
      (instance [DefaultRiscvState] de Spec/Machine.v) : il n'y a ni primitive de traduction ni vérification
      d'alignement, donc rien à relier ; [ia] n'a pas de cas pour lui et n'en a pas besoin. *)
  Lemma translate_is_return k al a :
    (Machine.translate k al a : M W) = free.ret a.
  Proof. reflexivity. Qed.

  (** * Un cycle : [execute i] puis [endCycleNormal] *)

  (** [Rc Dom s b] : relation en début de cycle ([start s] a [npc = pc + 4], comme la machine réelle). *)
  Definition Rc (Dom: W -> Prop) (s: st) (b: RM) : Prop := Rm Dom (start s) b.

  Definition stepG (Dom: W -> Prop) (i: InstructionI) (s: st) (P: st -> Prop) : Prop :=
    free.interp (iaG Dom) (@ExecuteI.execute M W _ _ _ _ i) (start s) (fun _ s1 => P (fin s1)).

  (** [stepG] avec les gardes implique [T8Sim.step] : le pas réduit est celui que les lemmes de simulation calculent. *)
  Lemma stepG_step Dom i s P : stepG Dom i s P -> T8Sim.step i s P.
  Proof. intros H. exact (iaG_ia _ _ Dom _ _ H). Qed.

  Theorem cycle_restriction Dom i s (b: RM) P :
    Rc Dom s b -> stepG Dom i s P ->
    free.interpret interpret_action
      (free.bind (@ExecuteI.execute M W _ _ _ _ i) (fun _ => (Machine.endCycleNormal : M unit)))
      b (fun _ b' => exists s', Rc Dom s' b' /\ P s') (fun _ => False).
  Proof.
    intros R H.
    apply (proj2 (free.interpret_bind interpret_action interpret_action_weaken_post _ _ _ _ _)).
    eapply (free.interpret_weaken_post interpret_action interpret_action_weaken_post _ _
              (fun v b1 => exists s1, Rm Dom s1 b1 /\ P (fin s1)) _ (fun _ => False) (fun _ => False));
      [ | intros; assumption | exact (run_restriction Dom _ _ (start s) b _ R H) ].
    intros v b1 (s1 & R1 & HP).
    destruct b1 as [bregs bpc bnpc bmem bxa blog btr].
    destruct R1 as (R1 & R2 & R3 & R4 & R5). cbn [getRegs getPc getNextPc getMem] in R1, R2, R3, R4, R5.
    cbn [Machine.endCycleNormal free.interpret free.interpret_fix free.interpret_body interpret_action].
    exists (fin s1). split; [|exact HP].
    unfold Rc, Rm. unfold MinimalMMIO.updatePc. cbn [getRegs getPc getNextPc getMem withPc withNextPc start fin regs pc npc].
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    - intros r Hr. exact (R1 r Hr).
    - exact R3.
    - rewrite R3. reflexivity.
    - intros a. exact (R4 a).
    - exact R5.
  Qed.

  (** * Réciproque de [stepG_step], forme par forme : sous les gardes, [T8Sim.step] implique [stepG]. *)
  Lemma interp_get (G: forall a, st -> (primitive_result a -> st -> Prop) -> Prop) T r (k: W -> M T) s P :
    free.interp G (Bind (getRegister r) k) s P = G (GetRegister r) s (fun x s1 => free.interp G (k x) s1 P).
  Proof. reflexivity. Qed.
  Lemma interp_set (G: forall a, st -> (primitive_result a -> st -> Prop) -> Prop) T r v (k: unit -> M T) s P :
    free.interp G (Bind (setRegister r v) k) s P = G (SetRegister r v) s (fun x s1 => free.interp G (k x) s1 P).
  Proof. reflexivity. Qed.
  Lemma interp_ret' (G: forall a, st -> (primitive_result a -> st -> Prop) -> Prop) T (x:T) s P :
    free.interp G (Return x : M T) s P = P x s.
  Proof. reflexivity. Qed.
  Lemma interp_set1 (G: forall a, st -> (primitive_result a -> st -> Prop) -> Prop) r v s P :
    free.interp G (setRegister r v : M unit) s P = G (SetRegister r v) s (fun x s1 => P x s1).
  Proof. reflexivity. Qed.
  Lemma stepG_addi Dom rd rs imm s P : 0 <= rd < 32 -> 0 <= rs < 32 -> T8Sim.step (Addi rd rs imm) s P -> stepG Dom (Addi rd rs imm) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H.
    cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get in H |- *.
    unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|].
    exact H.
  Qed.
  Lemma interp_getpc (G: forall a, st -> (primitive_result a -> st -> Prop) -> Prop) T (k: W -> M T) s P :
    free.interp G (Bind getPC k) s P = G GetPC s (fun x s1 => free.interp G (k x) s1 P).
  Proof. reflexivity. Qed.
  Lemma interp_loadb (G: forall a, st -> (primitive_result a -> st -> Prop) -> Prop) T c x (k: _ -> M T) s P :
    free.interp G (Bind (Machine.loadByte c x) k) s P = G (LoadByte c x) s (fun y s1 => free.interp G (k y) s1 P).
  Proof. reflexivity. Qed.
  Lemma interp_storew (G: forall a, st -> (primitive_result a -> st -> Prop) -> Prop) c x v s P :
    free.interp G (Machine.storeWord c x v : M unit) s P = G (StoreWord c x v) s (fun y s1 => P y s1).
  Proof. reflexivity. Qed.

  Lemma stepG_add Dom rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Add rd a b) s P -> stepG Dom (Decode.Add rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H3|].
    cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_lui Dom rd imm s P : 0 <= rd < 32 -> T8Sim.step (Lui rd imm) s P -> stepG Dom (Lui rd imm) s P.
  Proof.
    intros H1 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_slli Dom rd a sh s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Slli rd a sh) s P -> stepG Dom (Slli rd a sh) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma interp_tr (G: forall a, st -> (primitive_result a -> st -> Prop) -> Prop) T k al a (f: W -> M T) s P :
    free.interp G (Bind (Spec.VirtualMemory.translate k al a) f) s P = free.interp G (f a) s P.
  Proof. reflexivity. Qed.
  Lemma stepG_lbu Dom rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 ->
    Dom (Utility.add (getr (start s) a) (ZToReg imm)) ->
    T8Sim.step (Lbu rd a imm) s P -> stepG Dom (Lbu rd a imm) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_tr, interp_loadb. unfold iaG. split; [exact (conj eq_refl H3)|].
    cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_sw Dom a b imm s P : 0 <= a < 32 -> 0 <= b < 32 ->
    (forall i, (i < 4)%nat -> Dom (Zmod.add (Utility.add (getr (start s) a) (ZToReg imm)) (bits.of_Z 32 (Z.of_nat i)))) ->
    T8Sim.step (Sw a b imm) s P -> stepG Dom (Sw a b imm) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H1|]. cbn [ia]. rewrite interp_tr, interp_get. unfold iaG. split; [exact H2|].
    cbn [ia]. rewrite interp_storew. unfold iaG. split; [exact (conj eq_refl H3)|]. exact H.
  Qed.
  Lemma stepG_auipc Dom rd imm s P : 0 <= rd < 32 -> T8Sim.step (Auipc rd imm) s P -> stepG Dom (Auipc rd imm) s P.
  Proof.
    intros H1 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_getpc. unfold iaG. split; [exact I|]. cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma interp_setpc1 (G: forall a, st -> (primitive_result a -> st -> Prop) -> Prop) v s P :
    free.interp G (setPC v : M unit) s P = G (SetPC v) s (fun x s1 => P x s1).
  Proof. reflexivity. Qed.
  Lemma stepG_jal Dom rd imm s P : 0 <= rd < 32 -> T8Sim.step (Jal rd imm) s P -> stepG Dom (Jal rd imm) s P.
  Proof.
    intros H1 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_getpc. unfold iaG. split; [exact I|]. cbn [ia]. 
    rewrite interp_getpc in H. cbn [ia] in H. cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    match type of H with context [if ?c then _ else _] => destruct c eqn:E2 end.
    - exfalso. cbv in H. exact H.
    - destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E3; [exfalso; congruence|].
      rewrite interp_set. unfold iaG. split; [exact H1|]. cbn [ia]. rewrite interp_setpc1. unfold iaG. split; [exact I|].
      exact H.
  Qed.
  Lemma stepG_jalr Dom rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Jalr rd a imm) s P -> stepG Dom (Jalr rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_getpc. unfold iaG. split; [exact I|]. cbn [ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H. cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    match type of H with context [if ?c then _ else _] => destruct c eqn:E2 end.
    - exfalso. cbv in H. exact H.
    - rewrite interp_set. unfold iaG. split; [exact H1|]. cbn [ia]. rewrite interp_setpc1. unfold iaG. split; [exact I|].
      exact H.
  Qed.
  Lemma stepG_beq Dom a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Beq a b imm) s P -> stepG Dom (Beq a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H1|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_getpc. unfold iaG. split; [exact I|]. cbn [ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    destruct (reg_eqb (getr (start s) a) (getr (start s) b)) eqn:E1.
    - destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1. unfold iaG. split; [exact I|]. exact H.
    - exact H.
  Qed.
  (** Formes ajoutées par l'élargissement (tranches 1 à 5) : même schéma que [stepG_add], [stepG_slli], [stepG_beq]. *)
  Lemma stepG_sub Dom rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Sub rd a b) s P -> stepG Dom (Decode.Sub rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H3|].
    cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_and Dom rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.And rd a b) s P -> stepG Dom (Decode.And rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H3|].
    cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_or Dom rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Or rd a b) s P -> stepG Dom (Decode.Or rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H3|].
    cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_xor Dom rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Xor rd a b) s P -> stepG Dom (Decode.Xor rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H3|].
    cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_slt Dom rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Slt rd a b) s P -> stepG Dom (Decode.Slt rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H3|].
    cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_sltu Dom rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Sltu rd a b) s P -> stepG Dom (Decode.Sltu rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H3|].
    cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_sll Dom rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Sll rd a b) s P -> stepG Dom (Decode.Sll rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H3|].
    cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_srl Dom rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Srl rd a b) s P -> stepG Dom (Decode.Srl rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H3|].
    cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_sra Dom rd a b s P : 0 <= rd < 32 -> 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Decode.Sra rd a b) s P -> stepG Dom (Decode.Sra rd a b) s P.
  Proof.
    intros H1 H2 H3 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H3|].
    cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_andi Dom rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Andi rd a imm) s P -> stepG Dom (Andi rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_ori Dom rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Ori rd a imm) s P -> stepG Dom (Ori rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_xori Dom rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Xori rd a imm) s P -> stepG Dom (Xori rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_slti Dom rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Slti rd a imm) s P -> stepG Dom (Slti rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_sltiu Dom rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Sltiu rd a imm) s P -> stepG Dom (Sltiu rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_srli Dom rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Srli rd a imm) s P -> stepG Dom (Srli rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_srai Dom rd a imm s P : 0 <= rd < 32 -> 0 <= a < 32 -> T8Sim.step (Srai rd a imm) s P -> stepG Dom (Srai rd a imm) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_set1. unfold iaG. split; [exact H1|]. exact H.
  Qed.
  Lemma stepG_bne Dom a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Bne a b imm) s P -> stepG Dom (Bne a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H1|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_getpc. unfold iaG. split; [exact I|]. cbn [ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    revert H.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:E1 end.
    - intros H. destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1. unfold iaG. split; [exact I|]. exact H.
    - intros H. exact H.
  Qed.
  Lemma stepG_blt Dom a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Blt a b imm) s P -> stepG Dom (Blt a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H1|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_getpc. unfold iaG. split; [exact I|]. cbn [ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    revert H.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:E1 end.
    - intros H. destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1. unfold iaG. split; [exact I|]. exact H.
    - intros H. exact H.
  Qed.
  Lemma stepG_bge Dom a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Bge a b imm) s P -> stepG Dom (Bge a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H1|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_getpc. unfold iaG. split; [exact I|]. cbn [ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    revert H.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:E1 end.
    - intros H. destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1. unfold iaG. split; [exact I|]. exact H.
    - intros H. exact H.
  Qed.
  Lemma stepG_bltu Dom a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Bltu a b imm) s P -> stepG Dom (Bltu a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H1|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_getpc. unfold iaG. split; [exact I|]. cbn [ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    revert H.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:E1 end.
    - intros H. destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1. unfold iaG. split; [exact I|]. exact H.
    - intros H. exact H.
  Qed.
  Lemma stepG_bgeu Dom a b imm s P : 0 <= a < 32 -> 0 <= b < 32 -> T8Sim.step (Bgeu a b imm) s P -> stepG Dom (Bgeu a b imm) s P.
  Proof.
    intros H1 H2 H. unfold stepG. unfold T8Sim.step, run in H. cbv [ExecuteI.execute] in H |- *.
    rewrite interp_get. unfold iaG. split; [exact H1|]. cbn [ia]. rewrite interp_get. unfold iaG. split; [exact H2|]. cbn [ia]. rewrite interp_getpc. unfold iaG. split; [exact I|]. cbn [ia].
    rewrite interp_get in H. cbn [ia] in H. rewrite interp_get in H. cbn [ia] in H. rewrite interp_getpc in H. cbn [ia] in H.
    cbn [pc start] in H |- *; cbv zeta beta in H |- *.
    unfold when in H |- *.
    revert H.
    lazymatch goal with |- context [if ?c then _ else _] => destruct c eqn:E1 end.
    - intros H. destruct (negb (reg_eqb (remu (add (pc s) (ZToReg imm)) (ZToReg 4)) (ZToReg 0))) eqn:E2.
      + exfalso. cbv in H. exact H.
      + rewrite interp_setpc1. unfold iaG. split; [exact I|]. exact H.
    - intros H. exact H.
  Qed.
  (** * Un cycle complet, lecture de l'instruction comprise ([run1]) *)
  Lemma Rm_leak Dom s (b: RM) e : Rm Dom s b -> Rm Dom s (withLeakageEvent e b).
  Proof. destruct b. intros H. exact H. Qed.

  Theorem run1_restriction Dom i (w: W) s (b: RM) P :
    Rc Dom s b ->
    decode RV32IM (Zmod.unsigned w) = IInstruction i ->
    coqutil.Map.Memory.load_Z (getMem b) (getPc b) 4 = Some (Zmod.unsigned w) ->
    isXAddr4 (getPc b) (getXAddrs b) ->
    free.interp (iaG Dom) (leakage_of_instr (Machine.getRegister : Z -> M W) (IInstruction i)) (start s) (fun _ s1 => s1 = start s) ->
    stepG Dom i s P ->
    free.interpret interpret_action (riscv.Platform.Run.run1 RV32IM : M unit) b
      (fun _ b' => exists s', Rc Dom s' b' /\ P s') (fun _ => False).
  Proof.
    intros R Hdec HL HX Hleak Hstep.
    pose proof R as R0.
    destruct b as [bregs bpc bnpc bmem bxa blog btr].
    unfold riscv.Platform.Run.run1. cbn [free.interpret free.interpret_fix free.interpret_body interpret_action].
    cbn [getPc getXAddrs getMem withLeakageEvent] in *.
    split; [intros _; exact HX|].
    match goal with |- context [load_Z ?m ?a 4] => assert (E: load_Z m a 4 = Some (Zmod.unsigned w)) by exact HL; rewrite E end.
    rewrite Zmod.of_Z_unsigned. cbn [free.bind]. rewrite Hdec.
    apply (proj2 (free.interpret_bind interpret_action interpret_action_weaken_post _ _ _ _ _)).
    eapply (free.interpret_weaken_post interpret_action interpret_action_weaken_post _ _
              (fun v b1 => exists s1, Rm Dom s1 b1 /\ s1 = start s) _ (fun _ => False) (fun _ => False));
      [ | intros; assumption | exact (run_restriction Dom _ _ (start s) _ _ (Rm_leak Dom (start s) _ _ R0) Hleak) ].
    intros ev b1 (s1 & R1 & ->).
    cbn [free.interpret free.interpret_fix free.interpret_body interpret_action].
    exact (cycle_restriction Dom i s _ P (Rm_leak Dom (start s) b1 ev R1) Hstep).
  Qed.
  (** * Le programme de fuite de chaque forme ne lit que des registres : hypothèse [Hleak] de [run1_restriction] *)
  Definition LeakOK Dom (i : InstructionI) (s : st) : Prop :=
    free.interp (iaG Dom) (leakage_of_instr (Machine.getRegister : Z -> M W) (IInstruction i)) s (fun _ s1 => s1 = s).
  Ltac lk := unfold LeakOK, leakage_of_instr; cbn; first [ reflexivity | (split; [assumption|]; cbn; first [reflexivity | (split; [assumption|]; reflexivity)]) ].
  Lemma leak_addi Dom rd rs imm s : LeakOK Dom (Addi rd rs imm) s. Proof. lk. Qed.
  Lemma leak_add Dom rd a b s : LeakOK Dom (Decode.Add rd a b) s. Proof. lk. Qed.
  Lemma leak_lui Dom rd imm s : LeakOK Dom (Lui rd imm) s. Proof. lk. Qed.
  Lemma leak_slli Dom rd a sh s : LeakOK Dom (Slli rd a sh) s. Proof. lk. Qed.
  Lemma leak_auipc Dom rd imm s : LeakOK Dom (Auipc rd imm) s. Proof. lk. Qed.
  Lemma leak_jal Dom rd imm s : LeakOK Dom (Jal rd imm) s. Proof. lk. Qed.
  Lemma leak_lbu Dom rd a imm s : 0 <= a < 32 -> LeakOK Dom (Lbu rd a imm) s. Proof. intros; lk. Qed.
  Lemma leak_sw Dom a b imm s : 0 <= a < 32 -> LeakOK Dom (Sw a b imm) s. Proof. intros; lk. Qed.
  Lemma leak_jalr Dom rd a imm s : 0 <= a < 32 -> LeakOK Dom (Jalr rd a imm) s. Proof. intros; lk. Qed.
  Lemma leak_beq Dom a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOK Dom (Beq a b imm) s. Proof. intros; lk. Qed.
  Lemma leak_sub Dom rd a b s : LeakOK Dom (Decode.Sub rd a b) s. Proof. lk. Qed.
  Lemma leak_and Dom rd a b s : LeakOK Dom (Decode.And rd a b) s. Proof. lk. Qed.
  Lemma leak_or Dom rd a b s : LeakOK Dom (Decode.Or rd a b) s. Proof. lk. Qed.
  Lemma leak_xor Dom rd a b s : LeakOK Dom (Decode.Xor rd a b) s. Proof. lk. Qed.
  Lemma leak_slt Dom rd a b s : LeakOK Dom (Decode.Slt rd a b) s. Proof. lk. Qed.
  Lemma leak_sltu Dom rd a b s : LeakOK Dom (Decode.Sltu rd a b) s. Proof. lk. Qed.
  Lemma leak_sll Dom rd a b s : LeakOK Dom (Decode.Sll rd a b) s. Proof. lk. Qed.
  Lemma leak_srl Dom rd a b s : LeakOK Dom (Decode.Srl rd a b) s. Proof. lk. Qed.
  Lemma leak_sra Dom rd a b s : LeakOK Dom (Decode.Sra rd a b) s. Proof. lk. Qed.
  Lemma leak_andi Dom rd a imm s : LeakOK Dom (Andi rd a imm) s. Proof. lk. Qed.
  Lemma leak_ori Dom rd a imm s : LeakOK Dom (Ori rd a imm) s. Proof. lk. Qed.
  Lemma leak_xori Dom rd a imm s : LeakOK Dom (Xori rd a imm) s. Proof. lk. Qed.
  Lemma leak_slti Dom rd a imm s : LeakOK Dom (Slti rd a imm) s. Proof. lk. Qed.
  Lemma leak_sltiu Dom rd a imm s : LeakOK Dom (Sltiu rd a imm) s. Proof. lk. Qed.
  Lemma leak_srli Dom rd a imm s : LeakOK Dom (Srli rd a imm) s. Proof. lk. Qed.
  Lemma leak_srai Dom rd a imm s : LeakOK Dom (Srai rd a imm) s. Proof. lk. Qed.
  Lemma leak_bne Dom a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOK Dom (Bne a b imm) s. Proof. intros; lk. Qed.
  Lemma leak_blt Dom a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOK Dom (Blt a b imm) s. Proof. intros; lk. Qed.
  Lemma leak_bge Dom a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOK Dom (Bge a b imm) s. Proof. intros; lk. Qed.
  Lemma leak_bltu Dom a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOK Dom (Bltu a b imm) s. Proof. intros; lk. Qed.
  Lemma leak_bgeu Dom a b imm s : 0 <= a < 32 -> 0 <= b < 32 -> LeakOK Dom (Bgeu a b imm) s. Proof. intros; lk. Qed.
  (** * Variantes à métriques : MetricMinimalMMIO et PrivPlatform à métriques (celle des preuves du noyau) *)
  Local Notation MM := (@MetricRiscvMachine 32 _ Regs Mem).
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Theorem run_restriction_metric Dom T (m: Mt T) :
    forall s (mm: MM) P, Rm Dom s (getMachine mm) ->
    free.interp (fun a s0 P0 => iaG Dom (snd a) s0 P0) m s P ->
    free.interp MetricMinimalMMIO.interp_action m mm (fun v mm' => exists s', Rm Dom s' (getMachine mm') /\ P v s').
  Proof.
    induction m as [a k IH | x]; intros s mm P R Hi.
    - rewrite free.interp_act in Hi. destruct Hi as (G & H).
      rewrite free.interp_act. cbv [MetricMinimalMMIO.interp_action].
      eapply interpret_action_weaken_post; [| | eapply ia_restriction; [exact R | exact G | exact H]].
      + intros r b' (s' & R' & Hp). eapply (IH r s' (mkMetricRiscvMachine b' (fst a (getMetrics mm))) P); [exact R' | exact Hp].
      + intros b' [].
    - rewrite free.interp_ret in Hi. rewrite free.interp_ret. exists s. split; [exact R | exact Hi].
  Qed.

  Definition Rpm (Dom: W -> Prop) (cs: PrivRegs) (md: PrivMode) (s: st) (mp: MPrivMachine) : Prop :=
    Rm Dom s (getMachine (mpbase mp)) /\ mpcsrs mp = cs /\ mpmode mp = md.

  Theorem run_restriction_priv_metric Dom cs md T (m: Mt T) :
    forall s (mp: MPrivMachine) P, Rpm Dom cs md s mp ->
    free.interp (fun a s0 P0 => iaG Dom (snd a) s0 P0 /\ GrdP cs md (snd a)) m s P ->
    free.interpret interp_action_priv m mp (fun v mp' => exists s', Rpm Dom cs md s' mp' /\ P v s') (fun _ => False).
  Proof.
    induction m as [a k IH | x]; intros s mp P R Hi.
    - rewrite free.interp_act in Hi. destruct Hi as ((G & H) & GP).
      rewrite free.interpret_act. cbv [interp_action_priv].
      destruct R as (R & Hcs & Hmd).
      eapply interpret_priv_weaken_post; [| |
        eapply (ia_restriction_priv Dom cs md (snd a) s (mkPrivMachine (getMachine (mpbase mp)) (mpcsrs mp) (mpmode mp)) _
                  (conj R (conj Hcs Hmd)) G GP H)].
      + intros r p' (s' & (R' & Hc' & Hm') & Hp). eapply (IH r s' (rewrap a mp p') P); [|exact Hp].
        cbv [rewrap Rpm]. cbn. exact (conj R' (conj Hc' Hm')).
      + intros p' [].
    - rewrite free.interp_ret in Hi. rewrite free.interpret_ret. exists s. split; [exact R | exact Hi].
  Qed.
End Real.
