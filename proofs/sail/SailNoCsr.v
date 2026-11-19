(** * Les instructions RV32IM ne changent ni les CSR ni le mode de la spécification (issue normale)

    [okK m d K] : le programme [m] de la monade libre, démarré avec le drapeau [d] (« un CSR ou le mode a déjà changé »), atteint son
    retour avec [K d' x] ; [SetCSRField] et [SetPrivMode] lèvent le drapeau ; [EndCycleEarly] (issue anticipée) est toujours acceptée.
    [exec_free_okK] : si [okK m false (fun d _ => d = false)] et si [exec_free m s] a une issue normale, alors [mpcsrs] et [mpmode] n'ont
    pas changé.  [exec_free_I_csrs] et [exec_free_M_csrs] : c'est le cas de toute instruction de [InstructionI] et de [InstructionM] (les
    sauts désalignés lèvent une exception, qui sort par [EndCycleEarly] : issue anticipée, traitée par les entrées en trap).

    Axiomes : [functional_extensionality_dep] seulement (monade libre de riscv-coq). *)

From Stdlib Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI riscv.Spec.ExecuteM.
Require Import riscv.Spec.Primitives riscv.Spec.CSRField.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine
  riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MetricMinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.SpecExec.
Local Open Scope Z_scope.

Fixpoint okK {T} (m: free action result T) (d: bool) (K: bool -> T -> Prop) : Prop :=
  match m with
  | free.ret x => K d x
  | free.act a k =>
      match snd a with
      | EndCycleEarly _ => True
      | SetCSRField _ _ => forall r, okK (k r) true K
      | SetPrivMode _ => forall r, okK (k r) true K
      | _ => forall r, okK (k r) d K
      end
  end.

Lemma okK_bind {A B} (m: free action result A) (f: A -> free action result B) d K :
  okK m d (fun d' x => okK (f x) d' K) -> okK (Monads.Bind m f) d K.
Proof.
  revert d. induction m as [a k IH | x]; intros d H.
  - change (okK (free.act a (fun r => free.bind (k r) f)) d K). cbn [okK] in H |- *.
    destruct (snd a); try exact I; intros r; apply IH; apply H.
  - exact H.
Qed.

Lemma okK_ret {A} (x: A) d K : K d x -> okK (Monads.Return x : free action result A) d K.
Proof. exact (fun H => H). Qed.

Lemma okK_getRegister r d K : (forall x, K d x) -> okK (Spec.Machine.getRegister (M := free action result) r) d K.
Proof. exact (fun H => H). Qed.

Lemma okK_setRegister r v d K : K d tt -> okK (Spec.Machine.setRegister (M := free action result) r v) d K.
Proof. intros H r0. destruct r0. exact H. Qed.

Lemma okK_getPC d K : (forall x, K d x) -> okK (Spec.Machine.getPC (M := free action result)) d K.
Proof. exact (fun H => H). Qed.

Lemma okK_setPC v d K : K d tt -> okK (Spec.Machine.setPC (M := free action result) v) d K.
Proof. intros H r0. destruct r0. exact H. Qed.

Lemma okK_translate a n v d K : K d v -> okK (Spec.Machine.translate (M := free action result) a n v) d K.
Proof. exact (fun H => H). Qed.

Lemma okK_loadByte c v d K : (forall x, K d x) -> okK (Spec.Machine.loadByte (M := free action result) c v) d K.
Proof. exact (fun H => H). Qed.

Lemma okK_loadHalf c v d K : (forall x, K d x) -> okK (Spec.Machine.loadHalf (M := free action result) c v) d K.
Proof. exact (fun H => H). Qed.

Lemma okK_loadWord c v d K : (forall x, K d x) -> okK (Spec.Machine.loadWord (M := free action result) c v) d K.
Proof. exact (fun H => H). Qed.

Lemma okK_storeByte c a v d K : K d tt -> okK (Spec.Machine.storeByte (M := free action result) c a v) d K.
Proof. intros H r0. destruct r0. exact H. Qed.

Lemma okK_storeHalf c a v d K : K d tt -> okK (Spec.Machine.storeHalf (M := free action result) c a v) d K.
Proof. intros H r0. destruct r0. exact H. Qed.

Lemma okK_storeWord c a v d K : K d tt -> okK (Spec.Machine.storeWord (M := free action result) c a v) d K.
Proof. intros H r0. destruct r0. exact H. Qed.

Lemma okK_fence a b d K : K d tt -> okK (Spec.Machine.fence (M := free action result) a b) d K.
Proof. intros H r0. destruct r0. exact H. Qed.

Lemma okK_when (b: bool) (m: free action result unit) d K :
  (b = true -> okK m d K) -> (b = false -> K d tt) -> okK (Monads.when b m) d K.
Proof. intros H1 H2. unfold Monads.when. destruct b; [apply H1; reflexivity | apply H2; reflexivity]. Qed.

Lemma okK_getCSRField f d K : (forall x, K d x) -> okK (Spec.Machine.getCSRField (M := free action result) f) d K.
Proof. exact (fun H => H). Qed.

Lemma okK_setCSRField f v d K : K true tt -> okK (Spec.Machine.setCSRField (M := free action result) f v) d K.
Proof. intros H r0. destruct r0. exact H. Qed.

Lemma okK_endCycleEarly {A} d K : okK (Spec.Machine.endCycleEarly (M := free action result) A) d K.
Proof. exact I. Qed.

Ltac okstep := match goal with
  | |- okK (Monads.Bind _ _) _ _ => apply okK_bind
  | |- okK (Spec.Machine.getRegister _) _ _ => apply okK_getRegister
  | |- okK (Spec.Machine.setRegister _ _) _ _ => apply okK_setRegister
  | |- okK Spec.Machine.getPC _ _ => apply okK_getPC
  | |- okK (Spec.Machine.setPC _) _ _ => apply okK_setPC
  | |- okK (Spec.Machine.getCSRField _) _ _ => apply okK_getCSRField
  | |- okK (Spec.Machine.setCSRField _ _) _ _ => apply okK_setCSRField
  | |- okK (Spec.Machine.endCycleEarly _) _ _ => apply okK_endCycleEarly
  | |- okK (Spec.Machine.translate _ _ _) _ _ => apply okK_translate
  | |- okK (Spec.Machine.loadByte _ _) _ _ => apply okK_loadByte
  | |- okK (Spec.Machine.loadHalf _ _) _ _ => apply okK_loadHalf
  | |- okK (Spec.Machine.loadWord _ _) _ _ => apply okK_loadWord
  | |- okK (Spec.Machine.storeByte _ _ _) _ _ => apply okK_storeByte
  | |- okK (Spec.Machine.storeHalf _ _ _) _ _ => apply okK_storeHalf
  | |- okK (Spec.Machine.storeWord _ _ _) _ _ => apply okK_storeWord
  | |- okK (Spec.Machine.fence _ _) _ _ => apply okK_fence
  | |- okK (Monads.when _ _) _ _ => apply okK_when
  | |- okK (Monads.Return _) _ _ => apply okK_ret
  | |- okK (if ?c then _ else _) _ _ => destruct c
  | |- forall _, _ => intro
  | |- (fun _ _ => _) _ _ => progress cbv beta
  | |- ?a = ?a => reflexivity
  | |- (_ = true -> _) => intro
  | |- (_ = false -> _) => intro
  end.

Ltac okt0 := repeat okstep.

Lemma okK_raise {A} i c info d K : okK (Spec.Machine.raiseExceptionWithInfo (M := free action result) (A := A) i c info) d K.
Proof. unfold Spec.Machine.raiseExceptionWithInfo. okt0. Qed.

Lemma okK_raise2 {A} i c d K : okK (Spec.Machine.raiseException (M := free action result) (A := A) i c) d K.
Proof. apply okK_raise. Qed.

Ltac okt := repeat first
  [ match goal with |- okK (Spec.Machine.raiseExceptionWithInfo _ _ _) _ _ => apply okK_raise end
  | match goal with |- okK (Spec.Machine.raiseException _ _) _ _ => apply okK_raise2 end
  | okstep ].

Section T.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Registers: map.map Register (bits 32)}.
  Context {Regs_ok: map.ok Registers}.

  Lemma lift_keeps {R} (s: PrivMachine) (o: outcome R RiscvMachine) r s' :
    lift s o = ONormal r s' -> pcsrs s' = pcsrs s /\ pmode s' = pmode s.
  Proof. destruct o as [r0 b|b|w]; cbn; intros H; try discriminate. injection H as <- <-. split; reflexivity. Qed.

  Lemma exec_priv_nocsr (p: riscv_primitive) (s: PrivMachine) r s' :
    (match p with SetCSRField _ _ => False | SetPrivMode _ => False | EndCycleEarly _ => False | _ => True end) ->
    exec_priv p s = ONormal r s' -> pcsrs s' = pcsrs s /\ pmode s' = pmode s.
  Proof.
    destruct p; cbn [exec_priv]; intros Hp H; try contradiction;
      repeat match goal with
        | H: context [match regs_get ?r ?f with _ => _ end] |- _ => destruct (regs_get r f) eqn:?
        | H: context [if ?c then _ else _] |- _ => destruct c eqn:?
        | H: context [match ?o with _ => _ end] |- _ => destruct o eqn:?
        end;
      try discriminate; cbn in H; try (injection H as <- <-; split; reflexivity);
      try (injection H as <-; split; reflexivity);
      try (exact (lift_keeps _ _ _ _ H)).
  Qed.

  Lemma exec_priv_early (A: Type) (s: PrivMachine) r s' : exec_priv (EndCycleEarly A) s <> ONormal r s'.
  Proof. cbn [exec_priv]. destruct (trap_okb (pcsrs s)); discriminate. Qed.

  Lemma exec_aprim_nocsr (a: action) (s: MPrivMachine) r s' :
    (match snd a with SetCSRField _ _ => False | SetPrivMode _ => False | EndCycleEarly _ => False | _ => True end) ->
    exec_aprim a s = ONormal r s' -> mpcsrs s' = mpcsrs s /\ mpmode s' = mpmode s.
  Proof.
    intros Hp. unfold exec_aprim.
    destruct (exec_priv (snd a) (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s))) as [r0 p|p|w] eqn:E; intros H; try discriminate.
    injection H as <- <-. destruct (exec_priv_nocsr _ _ _ _ Hp E) as [H1 H2]. cbn [pcsrs pmode] in H1, H2.
    cbv [rewrap]. cbn [mpcsrs mpmode]. split; assumption.
  Qed.

  Lemma exec_aprim_early (a: action) (s: MPrivMachine) r s' A : snd a = EndCycleEarly A -> exec_aprim a s <> ONormal r s'.
  Proof.
    destruct a as [f p]. cbn [snd]. intros E. subst p. unfold exec_aprim. cbn [snd].
    destruct (exec_priv (EndCycleEarly A) _) as [r0 p|p|w] eqn:E2; intros H; try discriminate.
    exact (exec_priv_early A _ _ _ E2).
  Qed.

  Lemma exec_free_okK {T} (m: free action result T) : forall d s x s',
    okK m d (fun d' _ => d' = false) -> exec_free m s = ONormal x s' ->
    d = false /\ mpcsrs s' = mpcsrs s /\ mpmode s' = mpmode s.
  Proof.
    induction m as [a k IH | x0]; intros d s x s' Hk H.
    - cbn [exec_free] in H. cbn [okK] in Hk.
      destruct (exec_aprim a s) as [r s1|s1|w] eqn:E; try discriminate.
      destruct (snd a) eqn:Ea; cbn in Hk;
        try (destruct (IH r d s1 x s' (Hk r) H) as (H0 & H1 & H2);
             destruct (exec_aprim_nocsr a s r s1 ltac:(rewrite Ea; exact I) E) as [H3 H4];
             split; [exact H0 | split; congruence]).
      + destruct (IH r true s1 x s' (Hk r) H) as (H0 & _). discriminate H0.
      + destruct (IH r true s1 x s' (Hk r) H) as (H0 & _). discriminate H0.
      + exfalso. exact (exec_aprim_early a s r s1 _ Ea E).
    - cbn [exec_free okK] in *. injection H as <- <-. split; [exact Hk | split; reflexivity].
  Qed.
End T.

Lemma okK_I (i: InstructionI) : okK (Execute.execute (IInstruction i)) false (fun d _ => d = false).
Proof.
  destruct i; cbv [Execute.execute ExecuteI.execute]; okt.
Qed.

Lemma okK_M (i: InstructionM) : okK (Execute.execute (MInstruction i)) false (fun d _ => d = false).
Proof.
  destruct i; cbv [Execute.execute ExecuteM.execute]; okt.
Qed.

Section Res.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Registers: map.map Register (bits 32)}.
  Context {Regs_ok: map.ok Registers}.

  Theorem exec_free_I_csrs (i: InstructionI) (s s': MPrivMachine) x :
    exec_free (Execute.execute (IInstruction i)) s = ONormal x s' -> mpcsrs s' = mpcsrs s /\ mpmode s' = mpmode s.
  Proof. intros H. destruct (exec_free_okK _ false s x s' (okK_I i) H) as (_ & H1). exact H1. Qed.

  Theorem exec_free_M_csrs (i: InstructionM) (s s': MPrivMachine) x :
    exec_free (Execute.execute (MInstruction i)) s = ONormal x s' -> mpcsrs s' = mpcsrs s /\ mpmode s' = mpmode s.
  Proof. intros H. destruct (exec_free_okK _ false s x s' (okK_M i) H) as (_ & H1). exact H1. Qed.
End Res.
