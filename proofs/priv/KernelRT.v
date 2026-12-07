(** * J4.4 : atteignabilité sur la plateforme privilégiée, et enfouissement de [runsTo].

    [RT s post] : toute exécution depuis [s] est sûre (aucun trap) et atteint un état vérifiant
    [post] (c'est [runsTo] de bedrock2 sur la plateforme privilégiée).

    - [RT_step_inv] : si [post] est faux en [s], un pas est sûr ;
    - [RT_embed] : un [runsTo] de bedrock2 (par exemple celui de [compiler_correct]) donne un [RT]
      sur la plateforme privilégiée, pourvu que la PMP permette tout accès ;
    - [RT_after_embed] : si le noyau (un [runsTo] de bedrock2) atteint [Pk] et que la suite est sûre
      jusqu'à [post], alors elle l'est depuis chaque état [Pk] atteint (conjonction des deux
      sûretés, [interp_action_priv_and]). *)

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
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.CsrSpec.
Require Import processor.PrivPlatform.
Require Import processor.Transfer.

Local Open Scope Z_scope.

Section KernelRT.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  (** Un pas du mode M (interruptions, palier 3 : le mode de départ est exigé, pour que [RT] ne fasse jamais de pas
      depuis un état utilisateur, où une interruption pourrait être prise). *)
  Definition RTstep (s: MPrivMachine) (mid: MPrivMachine -> Prop) : Prop :=
    mpmode s = Machine /\
    mcomp_sat_priv (run1 RV32IM : M unit) s (fun _ => mid) (fun _ => False).

  Definition RT (s: MPrivMachine) (post: MPrivMachine -> Prop) : Prop :=
    runsToNonDet.runsTo RTstep s post.

  Lemma RT_done s post : post s -> RT s post.
  Proof. intros H. apply runsToDone. exact H. Qed.

  Lemma RT_step_inv s post :
    RT s post -> ~ post s ->
    mcomp_sat_priv (run1 RV32IM : M unit) s (fun _ s' => RT s' post) (fun _ => False).
  Proof.
    intros H Hn. destruct H as [H | mid Hs Hm]; [contradiction|].
    destruct Hs as [_ Hs].
    eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [| | exact Hs].
    - intros r s' Hs'. exact (Hm _ Hs').
    - intros s' Hf. exact Hf.
  Qed.

  Lemma RT_step s post :
    mpmode s = Machine ->
    mcomp_sat_priv (run1 RV32IM : M unit) s (fun _ s' => RT s' post) (fun _ => False) -> RT s post.
  Proof. intros Hmd H. eapply runsToStep; [exact (conj Hmd H)|]. intros mid Hm. exact Hm. Qed.

  (** La conjonction de deux sûretés (sans trap) est une sûreté. *)
  Lemma interpret_priv_and a s (P1 P2: primitive_result a -> PrivMachine -> Prop) :
    interpret_priv a s P1 (fun _ => False) -> interpret_priv a s P2 (fun _ => False) ->
    interpret_priv a s (fun r p => P1 r p /\ P2 r p) (fun _ => False).
  Proof.
    intros H1 H2.
    destruct a; cbn [interpret_priv] in *;
      first
        [ exact (conj H1 H2)
        | (destruct (regs_get _ _); [exact (conj H1 H2) | contradiction])
        | (destruct (regs_set _ _ _); [exact (conj H1 H2) | contradiction])
        | (destruct H1 as [_ []])
        | (match goal with
           | H: context [if pmp_gate ?a ?b ?c ?d ?e ?f then _ else _] |- _ =>
               destruct (pmp_gate a b c d e f);
               [ exact (interpret_action_and _ _ _ _ H1 H2) | contradiction ]
           end)
        | exact (interpret_action_and _ _ _ _ H1 H2) ].
  Qed.

  Lemma mcomp_sat_priv_and {A} (m: M A) s (P1 P2: A -> MPrivMachine -> Prop) :
    mcomp_sat_priv m s P1 (fun _ => False) -> mcomp_sat_priv m s P2 (fun _ => False) ->
    mcomp_sat_priv m s (fun r s' => P1 r s' /\ P2 r s') (fun _ => False).
  Proof.
    revert s. induction m as [a k IH | x]; intros s H1 H2.
    - cbv [mcomp_sat_priv free.interpret] in *.
      cbn [free.interpret_fix free.interpret_body] in *.
      cbv [interp_action_priv] in *.
      eapply interpret_priv_and in H2; [|exact H1].
      eapply interpret_priv_weaken_post; [| | exact H2]; cbn.
      + intros r p [A1 A2]. exact (IH r _ A1 A2).
      + intros p Hf. exact Hf.
    - exact (conj H1 H2).
  Qed.

  (** Un [runsTo] de bedrock2 sur [MetricMinimalMMIO] (par exemple celui de [compiler_correct]) donne
      un [RT] sur la plateforme privilégiée, à registres privilégiés et mode fixes. *)
  Lemma RT_embed cs md (Q: MPrivMachine -> Prop) (P: MetricRiscvMachine -> Prop) b :
    md = Machine ->
    (forall src at_ x n, pmp_gate src cs md at_ x n = true) ->
    runsToNonDet.runsTo (fun (b: MetricRiscvMachine) (mid: MetricRiscvMachine -> Prop) =>
                           free.interp interp_action (run1 RV32IM : M unit) b (fun _ => mid)) b P ->
    (forall b', P b' -> RT (mkMPrivMachine b' cs md) Q) ->
    RT (mkMPrivMachine b cs md) Q.
  Proof.
    intros Hmd Hpmp H HP. induction H as [b0 P0 Hb | b0 P0 midset Hs Hm IH].
    - exact (HP _ Hb).
    - apply RT_step; [exact Hmd|]. eapply mcomp_sat_embed; [exact Hpmp | | exact Hs].
      intros r b' Hb'. exact (IH b' Hb' HP).
  Qed.

  Lemma RT_after_embed cs (Q: MPrivMachine -> Prop) (Pk: MetricRiscvMachine -> Prop) b0 :
    (forall src at_ x n, pmp_gate src cs Machine at_ x n = true) ->
    (forall s, Q s -> mpmode s <> Machine) ->
    runsToNonDet.runsTo (fun (b: MetricRiscvMachine) (mid: MetricRiscvMachine -> Prop) =>
                           free.interp interp_action (run1 RV32IM : M unit) b (fun _ => mid)) b0 Pk ->
    RT (mkMPrivMachine b0 cs Machine) Q ->
    RT (mkMPrivMachine b0 cs Machine)
       (fun s => (exists b', s = mkMPrivMachine b' cs Machine /\ Pk b') /\ RT s Q).
  Proof.
    intros Hpmp HQ H. induction H as [bb P0 Hb | bb P0 midset Hs Hm IH]; intros HR.
    - apply RT_done. split; [exists bb; split; [reflexivity|exact Hb] | exact HR].
    - assert (Hn: ~ Q (mkMPrivMachine bb cs Machine)).
      { intros Hq. exact (HQ _ Hq eq_refl). }
      pose proof (RT_step_inv _ _ HR Hn) as A.
      assert (B: mcomp_sat_priv (run1 RV32IM : M unit) (mkMPrivMachine bb cs Machine)
                   (fun _ s' => exists b', s' = mkMPrivMachine b' cs Machine /\ midset b') (fun _ => False)).
      { eapply mcomp_sat_embed; [exact Hpmp | | exact Hs].
        intros r b' Hb'. exists b'. split; [reflexivity|exact Hb']. }
      pose proof (mcomp_sat_priv_and _ _ _ _ A B) as C.
      apply RT_step; [reflexivity|].
      eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [| | exact C].
      + intros r s' (HRs & b' & -> & Hmb'). exact (IH b' Hmb' HRs).
      + intros s' Hf. exact Hf.
  Qed.
End KernelRT.
