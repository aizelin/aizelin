(** * Interruptions, phase 2, lot L2 : invariants de nœud avec l alignement du pc.

    [UT_XSI_PCNA] : [KNodeInv.UT_XSI_PCN] avec l alignement du pc ([AlPc], [KUserAl.run1_al]) dans l invariant de
    nœud ; [node_pmppc_A] : [KNodeInv.node_pmppc] sans l hypothèse d alignement (donnée par [AlPc u]).  Les
    obligations d interruption reçoivent ainsi, pour chaque nœud [u] de la dérivation [UT u P] : [PC K s0 u], [Unch],
    [nextPc = pc + 4] et [pc] aligné. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie KHwInvI KUserPC KIrqPhase KUCon KNodeInv KUserAl.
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

Lemma land_m4 (a: Z) : a mod 4 = 0 -> Z.land a (-4) = a.
Proof.
  intros H. apply Z.mod_divide in H; [|lia]. destruct H as [k Hk]. subst a.
  assert (E1: Z.shiftl k 2 = 4 * k) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  assert (E2: Z.shiftl (-1) 2 = -4) by reflexivity.
  pose proof (Z.shiftl_land k (-1) 2) as H. rewrite Z.land_m1_r, E1, E2 in H.
  rewrite (Z.mul_comm k 4). symmetry. exact H.
Qed.

(** [nextPc = pc + 4] et [pc] aligné donnent [nextPc] aligné. *)
Lemma NA_of_NN_Al (s : MPrivMachine) : NN s -> AlPc s -> NAm s.
Proof.
  intros HN HA. unfold NAm, NAb. unfold NN in HN. rewrite HN.
  unfold AlPc in HA.
  pose proof (bits.unsigned_range (RiscvMachine.getPc (getMachine (mpbase s))) (ltac:(lia) : 0 <= 32)) as Hr.
  assert (E4 : Zmod.unsigned (bits.of_Z 32 4 : bits 32) = 4) by (vm_compute; reflexivity).
  rewrite Zmod.unsigned_add, E4.
  remember (Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase s)))) as a eqn:Ea. clear Ea.
  change (2 ^ 32) with 4294967296 in *.
  lia.
Qed.

Theorem UT_XSI_PCNA K mem0 xa0 s0 P Q :
  mpmode s0 = User -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 -> NN s0 -> AlPc s0 ->
  UT s0 P -> (forall t, P t -> runsTo XSI t Q) ->
  (forall u b, UT u P -> PC K s0 u -> Unch mem0 xa0 u -> NN u -> AlPc u -> irq_taken b u ->
     r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
  runsTo XSI s0 Q.
Proof.
  intros Hm HK HU0 HN0 HA0 HUT Hc Hi.
  refine (UT_XSI_I (fun u => PC K s0 u /\ Unch mem0 xa0 u /\ NN u /\ AlPc u) s0 P Q HUT
            (conj (PC_refl K s0) (conj HU0 (conj HN0 HA0))) _ Hc _).
  - intros u mid (Hpc & Hun & Hn & Ha) Hmu Hs.
    pose proof Hpc as (_ & Hcs & Hmd).
    pose proof (run1_NN u _ _ Hs) as H1.
    pose proof (run1_al (Hw := eq_refl) (mpcsrs u) u _ _ (conj Hmu eq_refl) (NA_of_NN_Al u Hn Ha) H1) as H1a.
    pose proof (run1_upc (Hw := eq_refl) K (mpcsrs s0) u (fun _ t => (mid t /\ NN t) /\ AlPc t) (fun t => mid t /\ NN t) HK
                  (conj Hmu Hcs) H1a) as H2.
    pose proof (sat_unch (Hw := eq_refl) mem0 xa0 (run1 RV32IM : M unit) u _ _ Hun H2) as H3.
    unfold sat_step. eapply sat_weaken; [ | | exact H3 ].
    + intros r t ((((Ht & Hn') & Ha') & Hp) & Hu).
      split; [exact Ht | left; exact (conj (PC_trans K _ _ _ Hpc Hp) (conj Hu (conj Hn' Ha')))].
    + intros t (((Ht & Hn') & Hm' & _) & Hu). split; [exact Ht | right; exact Hm'].
  - intros u b HUu (Hpc & Hun & Hn & Ha) Ht. exact (Hi u b HUu Hpc Hun Hn Ha Ht).
Qed.

Section NodePmpA.
  Context {UC : UCon}.

  Lemma node_pmppc_A (P : MPrivMachine -> Prop) h u :
    (forall t, P t -> mpmode t = Machine /\ exists lg, TrapAnyG (@site UC) lg h t) ->
    @hw_ok 32 h -> PmpAny h -> mpcsrs u = of_hw h -> mpmode u = User -> AlPc u ->
    UT u P -> PmpPc (RiscvMachine.getPc (getMachine (mpbase u))) h.
  Proof.
    intros HP Hok HA Hcs Hmd Hal HUT.
    exact (node_pmppc P h u HP Hok HA Hcs Hmd (land_m4 _ Hal) HUT).
  Qed.
End NodePmpA.

Print Assumptions UT_XSI_PCNA.
Print Assumptions node_pmppc_A.
