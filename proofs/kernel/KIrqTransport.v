(** * Interruptions, palier 3 : transport de [UT] à la reprise d un processus interrompu.

    [ut_resume] : de [UT u P] pour l état [u] interrompu, à l état de reprise [r] (mêmes registres, pc, adresses exécutables ;
    CSR reliés par [CsrRel] ; mémoire égale sur la région accessible [Acc cs0] ; PMP égale) : [UT r P] où [P] est
    l image de [P].  Composition de [KUtCsr.ut_csr] (CSR) et [KernelUserNI.ut_ni] (mémoire hors de [Acc]). *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie KUtCsr KUtRel.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr processor.KernelUserNI.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.
Require Import coqutil.Map.Interface.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

Lemma BEq_withMem cs (b: RiscvMachine.RiscvMachine) m :
  (forall x, Acc cs x -> map.get (RiscvMachine.getMem b) x = map.get m x) -> BEq cs b (RiscvMachine.withMem m b).
Proof. destruct b. cbn. intros H. repeat split; auto. Qed.

Lemma hlog_fe : forall n l l' a v, MMIOReadOK n l a v -> MMIOReadOK n l' a v.
Proof. intros. exact I. Qed.

(** À la reprise : [bu] (état interrompu) et [br] (état repris) ont mêmes registres, pc, trace ; adresses exécutables
    équivalentes ; le journal de [br] prolonge celui de [bu] ; mémoires égales sur la région accessible. *)
Theorem ut_resume cs0 u r P :
  UT u P -> mpmode u = User -> mpmode r = User -> CsrRel (mpcsrs u) (mpcsrs r) -> pmpsame (mpcsrs u) cs0 ->
  RiscvMachine.getRegs (getMachine (mpbase u)) = RiscvMachine.getRegs (getMachine (mpbase r)) ->
  RiscvMachine.getPc (getMachine (mpbase u)) = RiscvMachine.getPc (getMachine (mpbase r)) ->
  RiscvMachine.getNextPc (getMachine (mpbase u)) = RiscvMachine.getNextPc (getMachine (mpbase r)) ->
  RiscvMachine.getTrace (getMachine (mpbase u)) = RiscvMachine.getTrace (getMachine (mpbase r)) ->
  XEq (RiscvMachine.getXAddrs (getMachine (mpbase u))) (RiscvMachine.getXAddrs (getMachine (mpbase r))) ->
  (forall x, Acc cs0 x -> map.get (RiscvMachine.getMem (getMachine (mpbase u))) x = map.get (RiscvMachine.getMem (getMachine (mpbase r))) x) ->
  UT r (fun t2 => exists t1', (exists t1, P t1 /\ MRel cs0 t1 t1') /\
          RelS (RiscvMachine.getLog (getMachine (mpbase u))) (RiscvMachine.getLog (getMachine (mpbase r))) t1' t2).
Proof.
  intros HUT Hu Hr Hc Hs Hrg Hpc Hnpc Htr Hxa HM.
  set (sm := mkMPrivMachine (mkMetricRiscvMachine (RiscvMachine.withMem (RiscvMachine.getMem (getMachine (mpbase r))) (getMachine (mpbase u)))
                              (getMetrics (mpbase u))) (mpcsrs u) User).
  assert (HR : MRel cs0 u sm).
  { cbv [MRel sm]. cbn [mpbase mpcsrs mpmode getMachine getMetrics].
    refine (conj eq_refl (conj Hu (conj Hs (conj eq_refl _)))).
    exact (BEq_withMem cs0 _ _ HM). }
  pose proof (ut_ni (Hw := eq_refl) cs0 u P HUT sm HR) as H2.
  assert (HRel : RelS (RiscvMachine.getLog (getMachine (mpbase u))) (RiscvMachine.getLog (getMachine (mpbase r))) sm r).
  { cbv [RelS sm]. cbn [mpbase mpcsrs mpmode getMachine].
    refine (conj _ (conj (eq_sym Hr) (conj Hc (vmu _ _ _ eq_refl)))).
    exact (BRel_of_withMem _ _ _ _ Hrg Hpc Hnpc Htr Hxa eq_refl eq_refl). }
  pose proof (ut_rel (Hw := eq_refl) hlog_fe _ _ sm _ H2 r HRel) as H3.
  eapply runsToNonDet.runsTo_weaken; [ exact H3 | ].
  intros t2 (t1' & Hp & HR1). exists t1'. exact (conj Hp HR1).
Qed.
