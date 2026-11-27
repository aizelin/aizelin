(** * T14 lot 3a : du compteur d'instructions de [MetricMinimalMMIO] aux pas comptés.

    - [Cnt d m] : toute exécution du calcul monadique [m] ajoute exactement [d] au compteur d'instructions
      (les primitives n'ajoutent que des chargements, rangements et sauts, sauf [endCycleNormal] qui ajoute 1 ;
      [endCycleEarly] est une fin anticipée, refusée par [interp_action]) ; [Cnt 1 (run1 RV32IM)].
    - [cstep_counted] : un [runsTo] de la plateforme de base (celui de [compiler_correct_wp]) dont les états
      d'arrivée ont au plus [ib] instructions est un [runsToN] de [ib - instructions initiales] pas
      (via [KernelCount.runsToN_of_metric_inv] : chaque pas a une issue, par [run1_sane]).
    - [RTN_embed_S] : version comptée de [KernelEmbedS.RT_embed_S] : le [runsToN] de la plateforme de base donne
      un [runsToN RTstep] de la plateforme privilégiée, à compte égal.

    Aucun axiome. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.Monads.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.MetricPrimitives.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteI.
Require Import riscv.Spec.ExecuteM riscv.Spec.ExecuteI64 riscv.Spec.ExecuteM64 riscv.Spec.ExecuteA riscv.Spec.ExecuteA64 riscv.Spec.ExecuteCSR.
Require Import riscv.Spec.LeakageOfInstr.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MetricSane.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.CsrSpec.
Require Import processor.PrivPlatform.
Require Import processor.KernelRT.
Require Import processor.KernelEmbedS.
Require Import processor.KernelCount.

Local Open Scope Z_scope.

Section CountRun.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation instr := riscv.Platform.MetricLogging.instructions.

  Inductive Cnt {A: Type} : Z -> M A -> Prop :=
  | Cnt_ret x : Cnt 0 (free.ret x)
  | Cnt_act f p (k: primitive_result p -> M A) e d :
      (forall mc, instr (f mc) = instr mc + e) -> (forall r, Cnt d (k r)) -> Cnt (e + d) (free.act (f, p) k)
  | Cnt_early f B (k: primitive_result (EndCycleEarly B) -> M A) d : Cnt d (free.act (f, EndCycleEarly B) k).

  Lemma Cnt_bind {A B} d1 d2 d (m: M A) (k: A -> M B) :
    Cnt d1 m -> (forall x, Cnt d2 (k x)) -> d = d1 + d2 -> Cnt d (Bind m k).
  Proof.
    intros Hm Hk ->. induction Hm as [x | f p k0 e d' Hf Hk0 IH | f B0 k0 d'].
    - cbn [Bind free.Monad_free]. cbv [free.bind]. cbn. exact (Hk x).
    - cbn [Bind free.Monad_free]. cbv [free.bind]. cbn.
      replace (e + d' + d2) with (e + (d' + d2)) by lia.
      apply Cnt_act; [exact Hf | intros r; apply IH].
    - cbn [Bind free.Monad_free]. cbv [free.bind]. cbn. apply Cnt_early.
  Qed.

  Lemma Cnt_if {A} d (c: bool) (t e: M A) : Cnt d t -> Cnt d e -> Cnt d (if c then t else e).
  Proof. destruct c; auto. Qed.

  Ltac cnt0 :=
    first
      [ apply Cnt_ret
      | apply Cnt_early
      | (apply Cnt_if; cnt0)
      | (eapply Cnt_bind with (d1 := 0) (d2 := 0); [cnt0 | let x := fresh "x" in intro x; cnt0 | reflexivity])
      | (eapply Cnt_act with (e := 0) (d := 0);
         [let mc := fresh "mc" in intro mc; cbv [id]; riscv.Platform.MetricLogging.solve_MetricLog
         | let r := fresh "r" in intro r; cnt0])
      | (cbv [when]; apply Cnt_if; cnt0)
      | (match goal with |- context [match ?x with _ => _ end] => destruct x; cnt0 end) ].

  Lemma Cnt_raise {A} i1 i2 i3 : Cnt 0 (raiseExceptionWithInfo (A := A) i1 i2 i3 : M A).
  Proof. unfold raiseExceptionWithInfo. cnt0. Qed.
  Lemma Cnt_getCSR f : Cnt 0 (CSRSpec.getCSR f : M word).
  Proof. destruct f; simpl; unfold when; cnt0. Qed.
  Lemma Cnt_setCSR f v : Cnt 0 (CSRSpec.setCSR f v : M unit).
  Proof. destruct f; simpl; unfold when; cnt0. Qed.

  Ltac cnt0 ::=
    first
      [ apply Cnt_ret
      | apply Cnt_early
      | apply Cnt_raise
      | apply Cnt_getCSR
      | apply Cnt_setCSR
      | (apply Cnt_if; cnt0)
      | (eapply Cnt_bind with (d1 := 0) (d2 := 0); [cnt0 | let x := fresh "x" in intro x; cnt0 | reflexivity])
      | (eapply Cnt_act with (e := 0) (d := 0);
         [let mc := fresh "mc" in intro mc; cbv [id]; riscv.Platform.MetricLogging.solve_MetricLog
         | let r := fresh "r" in intro r; cnt0])
      | (cbv [when]; apply Cnt_if; cnt0)
      | (match goal with |- context [match ?x with _ => _ end] => destruct x; cnt0 end) ].

  Lemma Cnt_end : Cnt 1 (endCycleNormal : M unit).
  Proof.
    eapply Cnt_act with (e := 1) (d := 0);
      [intro mc; cbv [id]; riscv.Platform.MetricLogging.solve_MetricLog | intro r; apply Cnt_ret].
  Qed.
  Ltac unfold_fam :=
    cbv [LeakageOfInstr.leakage_of_instr_M64 LeakageOfInstr.leakage_of_instr_M LeakageOfInstr.leakage_of_instr_I64
         LeakageOfInstr.leakage_of_instr_I LeakageOfInstr.instr_leakage
         ExecuteI.execute ExecuteM.execute ExecuteI64.execute ExecuteM64.execute ExecuteA.execute
         ExecuteA64.execute ExecuteCSR.execute ExecuteCSR.checkPermissions].

  Lemma Cnt_tail ins : Cnt 1 (tail_of ins).
  Proof.
    unfold tail_of.
    eapply Cnt_bind with (d1 := 0) (d2 := 1); [| intro le | reflexivity].
    - unfold LeakageOfInstr.leakage_of_instr.
      destruct ins as [i | i | i | i | i | i | i | i | i | i]; simpl; try destruct i.
      all: unfold_fam.
      all: try cnt0.
    - eapply Cnt_bind with (d1 := 0) (d2 := 1); [cnt0 | intros _ | reflexivity].
      eapply Cnt_bind with (d1 := 0) (d2 := 1); [| intros _; exact Cnt_end | reflexivity].
      cbv [Execute.execute].
      destruct ins as [i | i | i | i | i | i | i | i | i | i]; simpl; try destruct i.
      all: unfold_fam.
      all: try cnt0.
  Qed.

  Lemma Cnt_run1 iset : Cnt 1 (run1 iset : M unit).
  Proof.
    cbv [run1].
    eapply Cnt_bind with (d1 := 0) (d2 := 1); [cnt0 | intro pc | reflexivity].
    eapply Cnt_bind with (d1 := 0) (d2 := 1); [cnt0 | intros _ | reflexivity].
    eapply Cnt_bind with (d1 := 0) (d2 := 1); [cnt0 | intro inst | reflexivity].
    exact (Cnt_tail _).
  Qed.
  Lemma interp_action_metric a b post :
    interp_action a b post ->
    interp_action a b (fun r b1 => post r b1 /\ getMetrics b1 = fst a (getMetrics b)).
  Proof.
    cbv [interp_action]. intros H. eapply MinimalMMIO.interpret_action_weaken_post; [| | exact H].
    - intros r s Hp. split; [exact Hp | reflexivity].
    - intros s Hf. exact Hf.
  Qed.

  Lemma Cnt_interp {A} d (m: M A) : Cnt d m -> forall b post,
    free.interp interp_action m b post ->
    free.interp interp_action m b (fun r b' => post r b' /\ instr (getMetrics b') = instr (getMetrics b) + d).
  Proof.
    intros Hc. induction Hc as [x | f p k e d' Hf Hk IH | f B0 k d']; intros b post H.
    - cbv [free.interp] in H |- *. cbn [free.interp_fix free.interp_body] in H |- *.
      split; [exact H | lia].
    - cbv [free.interp] in H |- *. cbn [free.interp_fix free.interp_body] in H |- *.
      pose proof (interp_action_metric _ _ _ H) as H1.
      eapply interp_action_weaken_post; [| exact H1].
      intros r b1 (Hi & Hm). cbn [fst] in Hm.
      pose proof (IH r b1 post Hi) as IH1.
      unshelve eapply (free.interp_weaken_post interp_action interp_action_weaken_post _ _ _ _ _ IH1).
      intros r2 b2 (Hp & Hq). split; [exact Hp |].
      rewrite Hq. rewrite Hm. rewrite Hf. lia.
    - cbv [free.interp] in H |- *. cbn [free.interp_fix free.interp_body] in H |- *.
      cbv [interp_action MinimalMMIO.interpret_action] in H |- *. cbn in H |- *. exact H.
  Qed.

  Lemma run1_cnt b post :
    free.interp interp_action (run1 RV32IM : M unit) b post ->
    free.interp interp_action (run1 RV32IM : M unit) b
      (fun r b' => post r b' /\ instr (getMetrics b') = instr (getMetrics b) + 1).
  Proof. intros H. exact (Cnt_interp _ _ (Cnt_run1 RV32IM) b post H). Qed.

  (** ** Pas de la plateforme de base, et comptage *)

  Definition cstep (b: MetricRiscvMachine) (mid: MetricRiscvMachine -> Prop) : Prop :=
    free.interp interp_action (run1 RV32IM : M unit) b (fun _ => mid).

  (** Un pas depuis une machine valide a une issue, ajoute exactement 1 au compteur et conserve la validité. *)
  Lemma cstep_inc b mid :
    valid_machine b -> cstep b mid ->
    cstep b (fun b' => mid b' /\ instr (getMetrics b') = instr (getMetrics b) + 1 /\ valid_machine b') /\
    exists b', mid b'.
  Proof.
    intros V H.
    pose proof (run1_sane RV32IM b (fun _ => mid) V H) as [(a & st' & Hm & _) S2].
    split; [| exists st'; exact Hm].
    pose proof (run1_cnt _ _ S2) as H3.
    unshelve eapply (free.interp_weaken_post interp_action interp_action_weaken_post _ _ _ _ _ H3).
    intros r b' (((Hm' & _) & V') & Hi). exact (conj Hm' (conj Hi V')).
  Qed.

  Theorem cstep_counted (b0: MetricRiscvMachine) (P: MetricRiscvMachine -> Prop) (ib: Z) :
    valid_machine b0 -> (forall t, P t -> instr (getMetrics t) <= ib) ->
    runsToNonDet.runsTo cstep b0 P ->
    runsToN cstep (Z.to_nat (ib - instr (getMetrics b0))) b0 P.
  Proof.
    intros V HP H.
    pose (i0 := instr (getMetrics b0)).
    pose proof (@runsToN_of_metric_inv MetricRiscvMachine cstep
                  (fun t => Z.to_nat (instr (getMetrics t) - i0))
                  (fun t => valid_machine t /\ i0 <= instr (getMetrics t))) as K.
    assert (E: (Z.to_nat (ib - i0) - Z.to_nat (instr (getMetrics b0) - i0))%nat = Z.to_nat (ib - instr (getMetrics b0))).
    { unfold i0. replace (instr (getMetrics b0) - instr (getMetrics b0)) with 0 by lia. cbn. lia. }
    rewrite <- E.
    refine (proj2 (K _ _ (Z.to_nat (ib - i0)) P _ b0 _ H)).
    - intros s mid (Vs & Is) Hs. destruct (cstep_inc _ _ Vs Hs) as [Hs2 _].
      unshelve eapply (free.interp_weaken_post interp_action interp_action_weaken_post _ _ _ _ _ Hs2).
      intros r b' (Hm & Hi & Vb). refine (conj Hm (conj _ (conj Vb _))); cbn beta; lia.
    - intros s mid (Vs & Is) Hs. exact (proj2 (cstep_inc _ _ Vs Hs)).
    - intros t Ht. specialize (HP _ Ht). cbn beta. lia.
    - split; [exact V | lia].
  Qed.

  (** ** Enfouissement compté *)

  Lemma RTN_embed_S cs md S (Q: MPrivMachine -> Prop) (P: MetricRiscvMachine -> Prop) b n m :
    md = Machine ->
    GateS S cs md -> dom_in S b.(getMachine) ->
    runsToN cstep n b P ->
    (forall b', P b' -> dom_in S b'.(getMachine) -> runsToN RTstep m (mkMPrivMachine b' cs md) Q) ->
    runsToN RTstep (n + m) (mkMPrivMachine b cs md) Q.
  Proof.
    intros Hmd Hg Hd H HP. revert Hd.
    induction H as [n0 s P0 HP0 | n0 s P0 mid Hs Hmid IH]; intros Hd.
    - eapply runsToN_mono; [| exact (HP _ HP0 Hd)]. lia.
    - refine (rtnStep RTstep (n0 + m) _ _ (fun s' => exists b', s' = mkMPrivMachine b' cs md /\ mid b' /\ dom_in S b'.(getMachine)) _ _).
      + cbv [RTstep]. split; [exact Hmd|]. eapply mcomp_sat_embed_S; [exact Hg | exact Hd | | exact Hs].
        intros r b' Hb' Hd'. exists b'. split; [reflexivity | split; [exact Hb' | exact Hd']].
      + intros s' (b' & -> & Hb' & Hd'). exact (IH b' Hb' HP Hd').
  Qed.

  (** Forme utilisée par l'assemblage : un [runsTo] de [compiler_correct_wp] dont les fins ont au plus
      [B] instructions de plus que le départ est un [runsToN] de [B] pas. *)
  Theorem runsTo_bound_N (b0: MetricRiscvMachine) (R: MetricRiscvMachine -> Prop) (B: Z) :
    valid_machine b0 ->
    runsToNonDet.runsTo cstep b0 (fun t => R t /\ instr (getMetrics t) <= instr (getMetrics b0) + B) ->
    runsToN cstep (Z.to_nat B) b0 R.
  Proof.
    intros V H.
    pose proof (cstep_counted b0 _ (instr (getMetrics b0) + B) V (fun t Ht => proj2 Ht) H) as K.
    replace (instr (getMetrics b0) + B - instr (getMetrics b0)) with B in K by lia.
    eapply runsToN_weaken; [exact K | intros t Ht; exact (proj1 Ht)].
  Qed.
End CountRun.
