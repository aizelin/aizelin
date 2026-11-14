(** * T8 (point (c) d'EcallLink) : un pas sans écriture conserve la mémoire et les xaddrs de la machine

    [same_base mp mp1] : [getMem] et [getXAddrs] de la machine de base sont les mêmes.  [nostore p] : la primitive [p] n'est
    pas une écriture.  [uses_nostore m] : tout programme de la monade à métriques [m] n'émet que de telles primitives.

    DÉMONTRÉ.
    - [DetAct_unique] : deux résultats d'une primitive déterministe sont égaux ;
    - [det_run_inv] : inverse de [det_run_bind] ;
    - [pres_act] : une primitive sans écriture, déterministe sur [mp], laisse [same_base] ; la démonstration prend l'instance
      [True] de la postcondition (qui donne les préconditions du pas), puis l'instance [same_base] ([I_pres]) ;
    - [pres_run] : tout programme [m] avec [uses_nostore m] déterministe sur [mp] laisse [same_base]. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Spec.LeakageOfInstr riscv.Platform.MetricLogging riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.PmpSpec riscv.Spec.CSRField.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8LinkDet t8.T8LinkPriv.
Import ListNotations.
Local Open Scope Z_scope.

Local Arguments det_run : simpl never.

Section Pres.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation Mt := (free.free (@action 32 _) (@result 32 _)).

  Definition same_base (mp mp1: MPrivMachine) : Prop :=
    getMem (getMachine (mpbase mp1)) = getMem (getMachine (mpbase mp)) /\
    getXAddrs (getMachine (mpbase mp1)) = getXAddrs (getMachine (mpbase mp)).

  Lemma same_base_refl mp : same_base mp mp. Proof. split; reflexivity. Qed.
  Lemma same_base_trans a b c : same_base a b -> same_base b c -> same_base a c.
  Proof. intros [H1 H2] [H3 H4]. split; congruence. Qed.

  Definition nostore (p: @riscv_primitive 32 _) : Prop :=
    match p with
    | GetRegister _ | SetRegister _ _ | GetPC | SetPC _ | StartCycle | EndCycleNormal | LeakEvent _
    | LoadByte _ _ | LoadHalf _ _ | LoadWord _ _
    | GetCSRField _ | SetCSRField _ _ | GetPrivMode | SetPrivMode _ | EndCycleEarly _ => True
    | _ => False
    end.

  Fixpoint uses_nostore {T} (m: Mt T) : Prop :=
    match m with
    | free.ret _ => True
    | free.act a k => nostore (snd a) /\ forall r, uses_nostore (k r)
    end.

  Lemma DetAct_unique {state} {action} {result: action -> Type}
    (ia: forall a: action, state -> (result a -> state -> Prop) -> (state -> Prop) -> Prop) a s r1 s1 r2 s2 :
    DetAct ia a s r1 s1 -> DetAct ia a s r2 s2 -> r1 = r2 /\ s1 = s2.
  Proof.
    intros H1 H2.
    assert (A : ia a s (fun r s' => r = r1 /\ s' = s1) (fun _ => False)) by (apply H1; split; reflexivity).
    apply H2 in A. destruct A as [A1 A2]. split; [symmetry; exact A1 | symmetry; exact A2].
  Qed.

  Lemma det_run_inv {A B} (p: Mt A) (f: A -> Mt B) mp r mp' :
    det_run interp_action_priv (free.bind p f) mp r mp' ->
    exists a mp1, det_run interp_action_priv p mp a mp1 /\ det_run interp_action_priv (f a) mp1 r mp'.
  Proof.
    revert mp. induction p as [a k IH | x]; intros mp H.
    - cbn [free.bind] in H. unfold det_run in H. cbn in H. destruct H as (r1 & mp1 & Hd & H).
      destruct (IH r1 mp1 H) as (a0 & mp2 & Hp & Hf). exists a0, mp2. split; [|exact Hf].
      unfold det_run. cbn. exists r1, mp1. split; assumption.
    - cbn [free.bind] in H. exists x, mp. split; [unfold det_run; cbn; split; reflexivity | exact H].
  Qed.

  Lemma I_pres (a: @action 32 _) mp : nostore (snd a) ->
    interp_action_priv a mp (fun _ _ => True) (fun _ => True) ->
    interp_action_priv a mp (fun _ m' => same_base mp m') (fun m' => same_base mp m').
  Proof.
    destruct mp as [mm csrs mode]. destruct mm as [b met]. destruct b as [bregs bpc bnpc bmem bxa blog btr].
    destruct a as [f p]. intros Hn H. cbn [snd] in Hn. unfold interp_action_priv, rewrap in H |- *.
    cbn [snd mpbase mpcsrs mpmode getMachine getMetrics getMem getXAddrs] in H |- *.
    destruct p; cbn [nostore] in Hn; try contradiction; cbn [interpret_priv] in H |- *;
      cbn [interpret_action] in H |- *;
      try (unfold same_base; cbn; split; reflexivity).
    all: try (cbn [pbase pcsrs pmode getMem getXAddrs getPc getRegs] in H |- *; revert H;
      match goal with |- context [if pmp_gate ?s1 ?r1 ?m1 ?a1 ?x1 ?z1 then _ else _] =>
        destruct (pmp_gate s1 r1 m1 a1 x1 z1) eqn:Eg end;
      intro H; cbn iota in H |- *;
      [ destruct H as (Hpre & H); refine (conj Hpre _); revert H;
        match goal with |- context [load_Z ?m ?a ?n] => destruct (load_Z m a n) as [z0|] eqn:EL end;
        intro H; cbn iota in H |- *;
        [ unfold same_base; cbn; split; reflexivity
        | unfold MinimalMMIO.nonmem_load in H |- *; destruct H as (A & B & C & D);
          refine (conj A (conj B (conj C _))); intros v Hv; unfold same_base; cbn; split; reflexivity ]
      | unfold pmp_fault; cbn; unfold same_base; cbn; split; reflexivity ]).
    all: first
      [ (revert H; match goal with |- context [match regs_get ?c ?f with Some _ => _ | None => _ end] =>
           destruct (regs_get c f) eqn:Ec end;
         intro H; cbn iota in H |- *;
         [ unfold same_base; cbn; split; reflexivity | exfalso; exact H ])
      | (revert H; match goal with |- context [match regs_set ?c ?f ?v with Some _ => _ | None => _ end] =>
           destruct (regs_set c f v) eqn:Ec end;
         intro H; cbn iota in H |- *;
         [ unfold same_base; cbn; split; reflexivity | exfalso; exact H ])
      | (destruct H as (Htr & _); refine (conj Htr _); unfold finalize_trap; unfold same_base; cbn; split; reflexivity) ].
  Qed.

  Lemma pres_act (a: @action 32 _) mp r1 mp1 : nostore (snd a) ->
    DetAct interp_action_priv a mp r1 mp1 -> same_base mp mp1.
  Proof.
    intros Hn Hd.
    assert (T : interp_action_priv a mp (fun _ _ => True) (fun _ => True)) by (apply (Hd (fun _ _ => True) (fun _ => True)); exact I).
    pose proof (I_pres a mp Hn T) as S.
    exact (proj1 (Hd (fun _ m' => same_base mp m') (fun m' => same_base mp m')) S).
  Qed.

  Lemma pres_run {T} (m: Mt T) : forall mp r mp', uses_nostore m -> det_run interp_action_priv m mp r mp' -> same_base mp mp'.
  Proof.
    induction m as [a k IH | x]; intros mp r mp' Hu H.
    - unfold det_run in H. cbn in H. destruct H as (r1 & mp1 & Hd & H). cbn [uses_nostore] in Hu. destruct Hu as (Hn & Hk).
      exact (same_base_trans _ _ _ (pres_act a mp r1 mp1 Hn Hd) (IH r1 mp1 r mp' (Hk r1) H)).
    - unfold det_run in H. cbn in H. destruct H as [_ <-]. apply same_base_refl.
  Qed.

  Lemma uses_nostore_bind {A B} (p: Mt A) (f: A -> Mt B) :
    uses_nostore p -> (forall a, uses_nostore (f a)) -> uses_nostore (free.bind p f).
  Proof.
    induction p as [a k IH | x]; intros Hp Hf; cbn [free.bind uses_nostore] in *.
    - destruct Hp as (Hn & Hk). split; [exact Hn|]. intros r. exact (IH r (Hk r) Hf).
    - exact (Hf x).
  Qed.
End Pres.

Print Assumptions I_pres.
Print Assumptions pres_run.
Print Assumptions uses_nostore_bind.
