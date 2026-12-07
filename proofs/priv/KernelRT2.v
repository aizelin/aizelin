(** * J6 : atteignabilité sans l'hypothèse « la PMP permet tout accès ».

    [KernelRT.RT_after_embed] exigeait que la PMP laisse passer **tous** les accès du mode M
    ([forall src at_ x n, pmp_gate ... = true]) : fausse dès qu'une entrée PMP est allumée (un accès
    non aligné à cheval sur la frontière d'une région échoue même en mode M).  Mais la sûreté [RT]
    de la suite sur la plateforme privilégiée contient déjà la réussite de chaque accès : un accès
    refusé termine le pas par un trap, que [RT] exclut.

    [RT_after_base] : si le noyau (un [runsTo] de bedrock2 sur [MetricMinimalMMIO]) atteint [Pk] et
    que la suite est sûre jusqu'à [Q] sur la plateforme privilégiée, alors la suite est sûre depuis
    chaque état [Pk] atteint — sans aucune hypothèse sur la configuration de la PMP. *)

From Coq Require Import ZArith List.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.Transfer.
Require Import processor.KernelRT.

Local Open Scope Z_scope.

Section KernelRT2.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  Lemma if_ap (c: bool) (A1 A2 A3: Prop) :
    (A1 -> A2 -> A3) -> (if c then A1 else False) -> A2 -> (if c then A3 else False).
  Proof. destruct c; auto. Qed.

  (** Une primitive sûre sur la plateforme privilégiée (sans fin anticipée) et sur la plateforme de
      base : les postconditions se conjuguent. *)
  Lemma interp_action_priv_base_and a (b: MetricRiscvMachine) cs md
        (PF: primitive_result (snd a) -> MPrivMachine -> Prop)
        (R: primitive_result (snd a) -> MetricRiscvMachine -> Prop) :
    interp_action_priv a (mkMPrivMachine b cs md) PF (fun _ => False) ->
    interp_action a b R ->
    interp_action_priv a (mkMPrivMachine b cs md)
      (fun r s' => PF r s' /\ exists b', s' = mkMPrivMachine b' cs md /\ R r b') (fun _ => False).
  Proof.
    intros H1 H2. destruct a as [f p].
    unfold interp_action_priv in *. unfold interp_action in H2.
    cbn [snd fst mpbase mpcsrs mpmode getMachine getMetrics rewrap] in *.
    destruct p;
      first
        [ (cbn [MinimalMMIO.interpret_action] in H2; contradiction H2)
        | ( cbv [interpret_priv] in H1 |- *;
            first
              [ ( refine (if_ap _ _ _ _ (fun X1 X2 => _) H1 H2);
                  eapply MinimalMMIO.interpret_action_weaken_post;
                  [ | | exact (interpret_action_and _ _ _ _ X1 X2) ];
                  [ intros r mach [Hp Hr];
                    exact (conj Hp (ex_intro _ (mkMetricRiscvMachine mach (f (getMetrics b))) (conj eq_refl Hr)))
                  | intros s' Hf; exact Hf ] )
              | ( eapply MinimalMMIO.interpret_action_weaken_post;
                  [ | | exact (interpret_action_and _ _ _ _ H1 H2) ];
                  [ intros r mach [Hp Hr];
                    exact (conj Hp (ex_intro _ (mkMetricRiscvMachine mach (f (getMetrics b))) (conj eq_refl Hr)))
                  | intros s' Hf; exact Hf ] ) ] ) ].
  Qed.

  (** Un calcul entier : sûr sur la plateforme privilégiée sans fin anticipée, et sûr sur la plateforme
      de base. *)
  Lemma mcomp_sat_priv_base_and {A} (m: M A) (b: MetricRiscvMachine) cs md
        (PF: A -> MPrivMachine -> Prop) (R: A -> MetricRiscvMachine -> Prop) :
    mcomp_sat_priv m (mkMPrivMachine b cs md) PF (fun _ => False) ->
    free.interp interp_action m b R ->
    mcomp_sat_priv m (mkMPrivMachine b cs md)
      (fun r s' => PF r s' /\ exists b', s' = mkMPrivMachine b' cs md /\ R r b') (fun _ => False).
  Proof.
    revert b PF R. induction m as [a k IH | x]; intros b PF R H1 H2.
    - cbv [mcomp_sat_priv free.interpret] in H1 |- *.
      cbn [free.interpret_fix free.interpret_body] in H1 |- *.
      cbn [free.interp_fix free.interp_body] in H2.
      eapply (interp_action_priv_weaken_post); [| | exact (interp_action_priv_base_and a b cs md _ _ H1 H2)].
      + intros r s' [Hs (b' & -> & Hb')]. exact (IH r b' _ _ Hs Hb').
      + intros s' Hf. exact Hf.
    - exact (conj H1 (ex_intro _ b (conj eq_refl H2))).
  Qed.

  Lemma RT_after_base cs (Q: MPrivMachine -> Prop) (Pk: MetricRiscvMachine -> Prop) b0 :
    (forall s, Q s -> mpmode s <> Machine) ->
    runsToNonDet.runsTo (fun (b: MetricRiscvMachine) (mid: MetricRiscvMachine -> Prop) =>
                           free.interp interp_action (run1 RV32IM : M unit) b (fun _ => mid)) b0 Pk ->
    RT (mkMPrivMachine b0 cs Machine) Q ->
    RT (mkMPrivMachine b0 cs Machine)
       (fun s => (exists b', s = mkMPrivMachine b' cs Machine /\ Pk b') /\ RT s Q).
  Proof.
    intros HQ H. induction H as [bb P0 Hb | bb P0 midset Hs Hm IH]; intros HR.
    - apply RT_done. split; [exists bb; split; [reflexivity|exact Hb] | exact HR].
    - assert (Hn: ~ Q (mkMPrivMachine bb cs Machine)).
      { intros Hq. exact (HQ _ Hq eq_refl). }
      pose proof (RT_step_inv _ _ HR Hn) as A.
      pose proof (mcomp_sat_priv_base_and _ _ _ _ _ _ A Hs) as C.
      apply RT_step; [reflexivity|].
      eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [| | exact C].
      + intros r s' (HRs & b' & -> & Hmb'). exact (IH b' Hmb' HRs).
      + intros s' Hf. exact Hf.
  Qed.
End KernelRT2.
