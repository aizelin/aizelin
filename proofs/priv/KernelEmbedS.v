(** * B2 (essai) : enfouissement de [runsTo] avec un invariant de domaine mémoire.

    [RT_embed] exige que la PMP laisse passer tout accès.  Ici on la remplace par une condition sur l'ensemble
    [S] des adresses que la mémoire peut contenir : tout accès dont tous les octets sont dans [S] (ou qui est
    un accès de périphérique aligné) est permis par la PMP ([GateS]).  L'invariant « le domaine de la mémoire
    est dans [S] » ([dom_in]) est conservé par chaque primitive ([interpret_action_dom]). *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import coqutil.Map.Memory coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform.

Local Open Scope Z_scope.

Section EmbedS.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.

  Definition dom_in (S: word -> Prop) (b: RiscvMachine) : Prop :=
    forall k, map.get b.(getMem) k <> None -> S k.

  (** Tous les octets d'un accès de [n] octets en [a] sont dans [S]. *)
  Definition window_in (S: word -> Prop) (a: word) (n: nat) : Prop :=
    forall i, (i < n)%nat -> S (Zmod.add a (bits.of_Z width (Z.of_nat i))).

  Lemma getMem_wx x (b: RiscvMachine) : getMem (withXAddrs x b) = getMem b. Proof. destruct b; reflexivity. Qed.
  Lemma getMem_wl i (b: RiscvMachine) : getMem (withLogItem i b) = getMem b. Proof. destruct b; reflexivity. Qed.
  Lemma getMem_wm m (b: RiscvMachine) : getMem (withMem m b) = m. Proof. destruct b; reflexivity. Qed.
  Lemma getMem_wr r (b: RiscvMachine) : getMem (withRegs r b) = getMem b. Proof. destruct b; reflexivity. Qed.
  Lemma getMem_wle e (b: RiscvMachine) : getMem (withLeakageEvent e b) = getMem b. Proof. destruct b; reflexivity. Qed.
  Lemma getMem_wnp p (b: RiscvMachine) : getMem (withNextPc p b) = getMem b. Proof. destruct b; reflexivity. Qed.
  Lemma getMem_wpc p (b: RiscvMachine) : getMem (withPc p b) = getMem b. Proof. destruct b; reflexivity. Qed.
  Lemma getMem_upc (b: RiscvMachine) : getMem (updatePc b) = getMem b. Proof. destruct b; reflexivity. Qed.

  Lemma store_post_dom S n c a v (b: RiscvMachine) (post: RiscvMachine -> Prop) :
    dom_in S b ->
    store n c a v b post ->
    store n c a v b (fun b' => post b' /\ dom_in S b').
  Proof.
    intros Hd. cbv [store nonmem_store].
    destruct (Memory.store_bytes n (getMem b) a v) as [m|] eqn:E.
    - intros H. split; [exact H|].
      intros k Hk. apply Hd. rewrite getMem_wx, getMem_wm in Hk.
      destruct (map.get m k) as [w|] eqn:Em; [|exfalso; apply Hk; reflexivity].
      pose proof (Memory.store_bytes_preserves_domain _ _ _ _ _ E) as Hsd.
      destruct (proj2 Hsd k w Em) as (w' & Hb). rewrite Hb. discriminate.
    - intros (H1 & H2 & H3). refine (conj H1 (conj H2 _)). split; [exact H3|].
      intros k Hk. apply Hd. rewrite getMem_wx, getMem_wl in Hk. exact Hk.
  Qed.

  Lemma load_post_dom S n c a (b: RiscvMachine) (post: bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
    dom_in S b ->
    (c = Fetch -> isXAddr4 a b.(getXAddrs)) /\
      (match Memory.load_bytes n b.(getMem) a with Some v => post v b | None => nonmem_load n c a b post end) ->
    (c = Fetch -> isXAddr4 a b.(getXAddrs)) /\
      (match Memory.load_bytes n b.(getMem) a with Some v => post v b /\ dom_in S b
                                               | None => nonmem_load n c a b (fun v b' => post v b' /\ dom_in S b') end).
  Proof.
    intros Hd (H1 & H2). split; [exact H1|].
    destruct (Memory.load_bytes n (getMem b) a) as [v|].
    - exact (conj H2 Hd).
    - cbv [nonmem_load] in *. destruct H2 as (A & B & C & D). refine (conj A (conj B (conj C _))).
      intros v Hv. split; [exact (D v Hv)|].
      intros k Hk. apply Hd. rewrite getMem_wl in Hk. exact Hk.
  Qed.

  Lemma interpret_action_dom S a b postF :
    dom_in S b -> interpret_action a b postF (fun _ => False) ->
    interpret_action a b (fun r b' => postF r b' /\ dom_in S b') (fun _ => False).
  Proof.
    intros Hd H.
    destruct a; cbn [interpret_action] in H |- *;
      first
        [ exact (conj H Hd)
        | exact H
        | (refine (conj H _); intros k Hk; apply Hd; rewrite ?getMem_wr, ?getMem_wnp, ?getMem_wle, ?getMem_upc, ?getMem_wpc in Hk; exact Hk)
        | exact (load_post_dom S _ _ _ _ _ Hd H)
        | exact (store_post_dom S _ _ _ _ _ _ Hd H)
        | idtac ].
  Qed.

  (** Ce que dit la sûreté d'un chargement : tous ses octets sont dans la mémoire (donc dans [S]), ou c'est un
      accès de périphérique aligné. *)
  Lemma load_access S n c a (b: RiscvMachine) (post: bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
    dom_in S b ->
    (c = Fetch -> isXAddr4 a b.(getXAddrs)) /\
      (match Memory.load_bytes n b.(getMem) a with Some v => post v b | None => nonmem_load n c a b post end) ->
    window_in S a n \/ (isMMIOAddr a /\ isMMIOAligned n a).
  Proof.
    intros Hd (_ & H).
    destruct (Memory.load_bytes n (getMem b) a) as [v|] eqn:E.
    - left. cbv [Memory.load_Z Map.Memory.load_Z] in E.
      destruct (Map.Memory.load_bytes (getMem b) a n) as [bs|] eqn:E2; [|discriminate].
      intros i Hi. apply Hd.
      pose proof (Map.Memory.nth_error_load_bytes _ _ _ _ E2 i Hi) as Hn.
      pose proof (Map.Memory.length_load_bytes _ _ _ _ E2) as Hl.
      destruct (nth_error bs i) as [x|] eqn:En.
      + rewrite <- Hn. discriminate.
      + exfalso. apply nth_error_None in En. lia.
    - right. cbv [nonmem_load] in H. destruct H as (A & B & _). exact (conj A B).
  Qed.

  Lemma store_access S n c a v (b: RiscvMachine) (post: RiscvMachine -> Prop) :
    dom_in S b -> store n c a v b post ->
    window_in S a n \/ (isMMIOAddr a /\ isMMIOAligned n a).
  Proof.
    intros Hd. cbv [store nonmem_store].
    destruct (Memory.store_bytes n (getMem b) a v) as [m|] eqn:E.
    - intros _. left.
      cbv [Memory.store_bytes Memory.store_Z Map.Memory.store_Z Map.Memory.store_bytes] in E.
      rewrite length_le_split in E.
      destruct (Map.Memory.load_bytes (getMem b) a n) as [bs|] eqn:E2; [|discriminate].
      intros i Hi. apply Hd.
      pose proof (Map.Memory.nth_error_load_bytes _ _ _ _ E2 i Hi) as Hn.
      pose proof (Map.Memory.length_load_bytes _ _ _ _ E2) as Hl.
      destruct (nth_error bs i) as [x|] eqn:En.
      + rewrite <- Hn. discriminate.
      + exfalso. apply nth_error_None in En. lia.
    - intros (A & B & _). right. exact (conj A B).
  Qed.

  (** La PMP laisse passer tout accès de 1, 2 ou 4 octets dont les octets sont dans [S] ou qui est un accès de
      périphérique aligné. *)
  Definition GateS (S: word -> Prop) (cs: PrivRegs) (md: PrivMode) : Prop :=
    forall at_ (x: word) n, (n = 1 \/ n = 2 \/ n = 4)%nat ->
      (window_in S x n \/ (isMMIOAddr x /\ isMMIOAligned n x)) ->
      pmp_gate Execute cs md at_ (regToZ_unsigned x) (Z.of_nat n) = true.

  Lemma gate_of_access S cs md src at_ (x: word) n sz :
    (window_in S x n \/ (isMMIOAddr x /\ isMMIOAligned n x)) ->
    GateS S cs md -> (sz = 1 \/ sz = 2 \/ sz = 4) -> sz = Z.of_nat n ->
    pmp_gate src cs md at_ (regToZ_unsigned x) sz = true.
  Proof.
    intros Ha Hg Hz Hs.
    assert (Hn : (n = 1 \/ n = 2 \/ n = 4)%nat) by lia.
    destruct src; try reflexivity;
      first [ (rewrite Hs; exact (Hg at_ x n Hn Ha))
            | (cbn [pmp_gate]; destruct md; try reflexivity; rewrite Hs; exact (Hg at_ x n Hn Ha)) ].
  Qed.

  Lemma interpret_embed_S S a (b: RiscvMachine) cs md
        (postF: primitive_result a -> RiscvMachine -> Prop)
        (PostF: primitive_result a -> PrivMachine -> Prop) PostA :
    GateS S cs md -> dom_in S b ->
    (forall r b', postF r b' -> dom_in S b' -> PostF r (mkPrivMachine b' cs md)) ->
    interpret_action a b postF (fun _ => False) ->
    interpret_priv a (mkPrivMachine b cs md) PostF PostA.
  Proof.
    intros Hg Hd HF H.
    pose proof (interpret_action_dom S a b postF Hd H) as H'.
    destruct a; cbn [interpret_priv]; cbn [pcsrs pmode];
      try (cbn [interpret_action] in H; contradiction);
      try first
        [ (match goal with
           | |- context [pmp_gate ?src _ _ ?at_ _ ?sz] =>
               first [ pose proof (load_access S _ _ _ b _ Hd H) as Hacc | pose proof (store_access S _ _ _ _ b _ Hd H) as Hacc ];
               rewrite (gate_of_access S cs md src at_ _ _ sz Hacc Hg
                          ltac:(first [left; reflexivity | right; left; reflexivity | right; right; reflexivity])
                          ltac:(reflexivity))
           end;
           (eapply interpret_action_weaken_post; [| intros ? Hf; exact (False_rect _ Hf) | exact H']);
           intros r b' (A & B); exact (HF r b' A B))
        | ((eapply interpret_action_weaken_post; [| intros ? Hf; exact (False_rect _ Hf) | exact H']);
           intros r b' (A & B); exact (HF r b' A B)) ].

  Qed.
End EmbedS.

Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import processor.KernelRT.

Section EmbedSMetric.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  Lemma mcomp_sat_embed_S {A} (m: M A) (b: MetricRiscvMachine) cs md S
        (postF: A -> MetricRiscvMachine -> Prop) (PostF: A -> MPrivMachine -> Prop) PostA :
    GateS S cs md -> dom_in S b.(getMachine) ->
    (forall r b', postF r b' -> dom_in S b'.(getMachine) -> PostF r (mkMPrivMachine b' cs md)) ->
    free.interp interp_action m b postF ->
    mcomp_sat_priv m (mkMPrivMachine b cs md) PostF PostA.
  Proof.
    intros Hg. revert b. induction m as [a k IH | x]; intros b Hd HF Hi.
    - cbv [mcomp_sat_priv free.interpret] in Hi |- *.
      cbn [free.interpret_fix free.interpret_body] in Hi |- *.
      cbn [free.interp_fix free.interp_body] in Hi.
      cbv [interp_action interp_action_priv] in Hi |- *.
      cbn [mpbase mpcsrs mpmode getMachine getMetrics].
      eapply interpret_embed_S; [exact Hg | exact Hd | | exact Hi].
      intros r b' Hb' Hd'. eapply IH; [exact Hd' | exact HF | exact Hb'].
    - exact (HF _ _ Hi Hd).
  Qed.

  (** Un [runsTo] de bedrock2 sur [MetricMinimalMMIO] donne un [RT] sur la plateforme privilégiée, pourvu que
      la mémoire ait son domaine dans [S] et que la PMP laisse passer les accès dans [S]. *)
  Lemma RT_embed_S cs md S (Q: MPrivMachine -> Prop) (P: MetricRiscvMachine -> Prop) b :
    md = Machine ->
    GateS S cs md -> dom_in S b.(getMachine) ->
    runsToNonDet.runsTo (fun (b: MetricRiscvMachine) (mid: MetricRiscvMachine -> Prop) =>
                           free.interp interp_action (run1 RV32IM : M unit) b (fun _ => mid)) b P ->
    (forall b', P b' -> dom_in S b'.(getMachine) -> RT (mkMPrivMachine b' cs md) Q) ->
    RT (mkMPrivMachine b cs md) Q.
  Proof.
    intros Hmd Hg Hd H HP. revert Hd. induction H as [b0 P0 Hb | b0 P0 midset Hs Hm IH]; intros Hd.
    - exact (HP _ Hb Hd).
    - apply RT_step; [exact Hmd|]. eapply mcomp_sat_embed_S; [exact Hg | exact Hd | | exact Hs].
      intros r b' Hb' Hd'. exact (IH b' Hb' HP Hd').
  Qed.
End EmbedSMetric.
