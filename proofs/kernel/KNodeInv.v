(** * Interruptions, phase 2, lot L2 : invariants de nœud de la phase utilisateur (branche d'interruption).

    La branche d'interruption de [good2_after_cycle_irq] et [Pending] exigent de l'état [u] interrompu : [nextPc = pc + 4],
    la configuration PMP du pc ([PmpPc]) et l'alignement du pc.  Ce fichier livre les deux premiers :

    - [NN] : [nextPc = pc + 4] pour *toutes* les issues de [run1] (normale, trap, faute PMP) : [run1] finit toujours par
      [EndCycleNormal] ou [EndCycleEarly] ([updatePc]) et les fautes PMP passent par [updatePc] ([run1_NN]) ;
      [UT_XSI_PCN] : [UT_XSI_PC] avec [NN] dans l'invariant de nœud et [UT u P] à l'obligation d'interruption ;
    - [node_pmppc] : [PmpPc] du pc d'un nœud [u] de [UT u P] (les états d'arrêt de [P] sont des trap en un [site] dont le
      pc est dans la région du processus) : si le fetch est permis par la PMP, [user_fetch_confined] ; sinon la faute de
      fetch est une issue du pas, donc un état de [P], dont [mepc] est le pc de [u] (l alignement de [u] est une
      hypothèse). *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie KHwInvI KUserPC KIrqPhase KUCon.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr processor.KernelUnch
  processor.KernelUProd processor.KernelUSys processor.Transfer.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** [nextPc = pc + 4] *)
Definition NNp (p : PrivMachine) : Prop :=
  RiscvMachine.getNextPc (pbase p) = Zmod.add (RiscvMachine.getPc (pbase p)) (bits.of_Z 32 4).
Definition NN (s : MPrivMachine) : Prop :=
  RiscvMachine.getNextPc (getMachine (mpbase s)) = Zmod.add (RiscvMachine.getPc (getMachine (mpbase s))) (bits.of_Z 32 4).

Lemma NN_finalize (s : PrivMachine) : NNp (finalize_trap s).
Proof. destruct s as [[regs pc npc mem xa lg tr] cs md]. unfold NNp, finalize_trap. cbn [pbase]. reflexivity. Qed.

Lemma NN_pmp_fault (s : PrivMachine) at_ addr : NNp (pmp_fault s at_ addr).
Proof. destruct s as [[regs pc npc mem xa lg tr] cs md]. unfold NNp, pmp_fault. cbn [pbase]. reflexivity. Qed.

(** Toute issue anticipée d'une primitive est finie par [updatePc]. *)
Lemma interpret_priv_postA_NN a (s : PrivMachine) postF postA :
  interpret_priv a s postF postA -> interpret_priv a s postF (fun s' => postA s' /\ NNp s').
Proof.
  intros H.
  destruct a; cbn [interpret_priv] in H |- *.
  all: first
    [ exact H
    | (destruct H as [Hok H]; exact (conj Hok (conj H (NN_finalize s))))
    | (revert H;
       match goal with |- context [if pmp_gate ?a ?b ?c ?d ?e ?f then _ else _] => destruct (pmp_gate a b c d e f) end;
       [ (intro H; eapply interpret_action_anyA; [exact I | exact H])
       | (intro H; exact (conj H (NN_pmp_fault _ _ _))) ])
    | (eapply interpret_action_anyA; [exact I | exact H]) ].
Qed.

Lemma sat_postA_NN {A} (m : M A) : forall (s : MPrivMachine) PF PA,
  mcomp_sat_priv m s PF PA -> mcomp_sat_priv m s PF (fun s' => PA s' /\ NN s').
Proof.
  induction m as [a k IH | x]; intros s PF PA H.
  - cbv [mcomp_sat_priv free.interpret] in H |- *.
    cbn [free.interpret_fix free.interpret_body] in H |- *.
    cbv [interp_action_priv] in H |- *.
    pose proof (interpret_priv_postA_NN _ _ _ _ H) as H1.
    eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact H1 ].
    + intros r p Hk. exact (IH r _ _ _ Hk).
    + intros p Hp. exact Hp.
  - exact H.
Qed.

Definition ENN {A} (m : M A) : Prop :=
  forall (s : MPrivMachine) PF PA, mcomp_sat_priv m s PF PA ->
    mcomp_sat_priv m s (fun r s' => PF r s' /\ NN s') (fun s' => PA s' /\ NN s').

Lemma ENN_bind {A B} (m : M A) (f : A -> M B) : (forall x, ENN (f x)) -> ENN (free.bind m f).
Proof.
  intros Hf s PF PA H. apply sat_bindM in H. apply sat_bindM.
  pose proof (sat_postA_NN _ _ _ _ H) as H1.
  eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact H1 ].
  - intros x s' Hx. exact (Hf x s' _ _ Hx).
  - intros s' Hs'. exact Hs'.
Qed.

Lemma ENN_Bind {A B} (m : M A) (f : A -> M B) : (forall x, ENN (f x)) -> ENN (Bind m f).
Proof. exact (ENN_bind m f). Qed.

Lemma ENN_end : ENN (endCycleNormal : M unit).
Proof.
  intros s PF PA H.
  destruct s as [[[regs pc npc mem xa lg tr] mc] cs md].
  cbv [endCycleNormal MetricMaterialize] in H |- *.
  cbv [mcomp_sat_priv free.interpret] in H |- *.
  cbn [free.interpret_fix free.interpret_body] in H |- *.
  cbv [interp_action_priv] in H |- *.
  cbn [interpret_priv snd interpret_action] in H |- *.
  exact (conj H eq_refl).
Qed.

Theorem run1_NN : ENN (run1 RV32IM : M unit).
Proof.
  cbv [run1].
  repeat (apply ENN_Bind; intros ?).
  exact ENN_end.
Qed.

(** [UT_XSI_PC] avec [NN] dans l'invariant de nœud, et la dérivation [UT u P] à l'obligation d'interruption. *)
Theorem UT_XSI_PCN K mem0 xa0 s0 P Q :
  mpmode s0 = User -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 -> NN s0 ->
  UT s0 P -> (forall t, P t -> runsTo XSI t Q) ->
  (forall u b, UT u P -> PC K s0 u -> Unch mem0 xa0 u -> NN u -> irq_taken b u ->
     r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
  runsTo XSI s0 Q.
Proof.
  intros Hm HK HU0 HN0 HUT Hc Hi.
  refine (UT_XSI_I (fun u => PC K s0 u /\ Unch mem0 xa0 u /\ NN u) s0 P Q HUT (conj (PC_refl K s0) (conj HU0 HN0)) _ Hc _).
  - intros u mid (Hpc & Hun & _) Hmu Hs.
    pose proof Hpc as (_ & Hcs & Hmd).
    pose proof (run1_NN u _ _ Hs) as H1.
    pose proof (run1_upc (Hw := eq_refl) K (mpcsrs s0) u (fun _ t => mid t /\ NN t) (fun t => mid t /\ NN t) HK
                  (conj Hmu Hcs) H1) as H2.
    pose proof (sat_unch (Hw := eq_refl) mem0 xa0 (run1 RV32IM : M unit) u _ _ Hun H2) as H3.
    unfold sat_step. eapply sat_weaken; [ | | exact H3 ].
    + intros r t (((Ht & Hn) & Hp) & Hu). split; [exact Ht | left; exact (conj (PC_trans K _ _ _ Hpc Hp) (conj Hu Hn))].
    + intros t (((Ht & Hn) & Hm' & _) & Hu). split; [exact Ht | right; exact Hm'].
  - intros u b HUu (Hpc & Hun & Hn) Ht. exact (Hi u b HUu Hpc Hun Hn Ht).
Qed.

Lemma UT_machine' t P : UT t P -> mpmode t = Machine -> P t.
Proof. intros H Hm. exact (UT_machine t P Hm H). Qed.

(** [PmpPc] du pc d'un nœud [u] de la dérivation, [u] aligné. *)
Section NodePmp.
  Context {UC : UCon}.

  Lemma node_pmppc (P : MPrivMachine -> Prop) h u :
    (forall t, P t -> mpmode t = Machine /\ exists lg, TrapAnyG (@site UC) lg h t) ->
    @hw_ok 32 h -> PmpAny h -> mpcsrs u = of_hw h -> mpmode u = User ->
    Z.land (Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase u)))) (-4) = Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase u))) ->
    UT u P -> PmpPc (RiscvMachine.getPc (getMachine (mpbase u))) h.
  Proof.
    intros HP Hok HA Hcs Hmd Hal HUT.
    assert (Hpos : 0 <= 32) by lia.
    destruct u as [[m mc] cs md]. cbn [mpcsrs mpmode mpbase getMachine] in Hcs, Hmd, Hal |- *. subst cs md.
    destruct (pmp_fetchR (of_hw h) User (regToZ_unsigned (RiscvMachine.getPc m))) eqn:Hfg.
    - pose proof (user_fetch_confined h _ HA Hfg) as Hc.
      cbv [PmpPc].
      destruct Hc as [(C & H1 & H2) | [(C & H1 & H2) | (C & H1 & H2)]];
        [ (assert (Hlt : forall x : Z, x + 4 <= 0x3000 -> x < 0x3000) by (intros; lia);
           exact (cfgpc0 _ _ (conj H1 (Hlt _ H2)) C))
        | exact (cfgpc1 _ _ H1 C)
        | (assert (Hlt : forall x : Z, 0x1C00 <= x -> x + 4 <= 0x1E00 -> x < 0x2000) by (intros; lia);
           exact (cfgpc2 _ _ (Hlt _ H1 H2) C)) ].
    - unfold UT in HUT. destruct HUT as [HP0 | mid Hs Hmid].
      + exfalso. destruct (HP _ HP0) as (Hm0 & _). cbn in Hm0. discriminate Hm0.
      + destruct Hs as [_ Hsat].
        pose proof (run1_fetch_fault RV32IM m mc (of_hw h) User _ _ Hfg Hsat) as Hpost.
        assert (Hsame : same_but_trace
                  (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr (RiscvMachine.getPc m))) m) m).
        { cbv [same_but_trace]. destruct m; cbn; repeat split; reflexivity. }
        pose proof (TrapState_of_fault (width := 32) m mc h (pmp_cause Instr) (regToZ_unsigned (RiscvMachine.getPc m))
                      (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr (RiscvMachine.getPc m))) m)
                      (addMetricLoads 1 mc) Hok (pmp_cause_range (width := 32) _)
                      (bits.unsigned_range _ Hpos) Hsame) as HTS.
        pose proof (Hmid _ Hpost) as HUt.
        pose proof (UT_machine' _ P HUt eq_refl) as HPt.
        destruct (HP _ HPt) as (_ & lg & m' & mc' & HTS' & pcE & Hpcm & Hsite & Hcfg & _).
        destruct HTS as (c1 & i1 & ma1 & mc1 & _ & _ & _ & _ & _ & Ht1 & _).
        destruct HTS' as (c2 & i2 & ma2 & mc2 & _ & _ & _ & _ & _ & Ht2 & _).
        pose proof (f_equal mpcsrs (eq_trans (eq_sym Ht1) Ht2)) as Hcs2.
        pose proof (f_equal r_mepc Hcs2) as E0.
        assert (E : Z.land (Zmod.unsigned (RiscvMachine.getPc m)) (-4) = Z.land (Zmod.unsigned (RiscvMachine.getPc m')) (-4)) by exact E0.
        pose proof (site_range _ _ Hsite) as (Hs1 & Hs2 & Hs3).
        assert (HpcE : Zmod.unsigned (RiscvMachine.getPc m') = pcE).
        { rewrite Hpcm. unfold pcZ. rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia). reflexivity. }
        rewrite HpcE, Hs3 in E. cbv [PmpPc]. rewrite Hal in E. rewrite E. exact Hcfg.
  Qed.
End NodePmp.
