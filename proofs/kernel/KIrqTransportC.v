(** * Interruptions, phase 2, lot L3 : transport de [UT] à la reprise d un processus interrompu, sans condition sur les traces.

    [ut_resumeC] : comme [KIrqTransportB.ut_resumeB], mais par [KUtRelC] : la trace de fuite de [u] et celle de [r]
    ne sont pas comparées (l exécution ne la lit pas).  Les CSR de [u] et de [r] ne sont reliés que par [C.erase]
    ([mscratch], [mtie], [msie] ignorés) ; l état d arrêt en mode M garde [mscratch], [mtie] et [msie] de [r]
    ([C.RelS] porte [tieOf (mpcsrs u)] et [tieOf (mpcsrs r)]). *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie KUtRel KUtRelC KIrqTransport.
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

Theorem ut_resumeC cs0 u r P :
  UT u P -> mpmode u = User -> mpmode r = User -> C.erase (mpcsrs u) = C.erase (mpcsrs r) -> pmpsame (mpcsrs u) cs0 ->
  C.RegAgree (RiscvMachine.getRegs (getMachine (mpbase u))) (RiscvMachine.getRegs (getMachine (mpbase r))) ->
  RiscvMachine.getPc (getMachine (mpbase u)) = RiscvMachine.getPc (getMachine (mpbase r)) ->
  RiscvMachine.getNextPc (getMachine (mpbase u)) = RiscvMachine.getNextPc (getMachine (mpbase r)) ->
  C.XSubP (RiscvMachine.getXAddrs (getMachine (mpbase u))) (RiscvMachine.getXAddrs (getMachine (mpbase r))) ->
  C.XAccProg (mpcsrs u) (RiscvMachine.getXAddrs (getMachine (mpbase u))) ->
  (forall x, Acc cs0 x -> map.get (RiscvMachine.getMem (getMachine (mpbase u))) x = map.get (RiscvMachine.getMem (getMachine (mpbase r))) x) ->
  UT r (fun t2 => exists t1', (exists t1, P t1 /\ MRel cs0 t1 t1') /\
          C.RelS (C.tieOf (mpcsrs u)) (C.tieOf (mpcsrs r))
                 (RiscvMachine.getLog (getMachine (mpbase u))) (RiscvMachine.getLog (getMachine (mpbase r))) t1' t2).
Proof.
  intros HUT Hu Hr Hc Hs Hrg Hpc Hnpc Hxa HXA HM.
  set (sm := mkMPrivMachine (mkMetricRiscvMachine (RiscvMachine.withMem (RiscvMachine.getMem (getMachine (mpbase r))) (getMachine (mpbase u)))
                              (getMetrics (mpbase u))) (mpcsrs u) User).
  assert (HR : MRel cs0 u sm).
  { cbv [MRel sm]. cbn [mpbase mpcsrs mpmode getMachine getMetrics].
    refine (conj eq_refl (conj Hu (conj Hs (conj eq_refl _)))).
    exact (BEq_withMem cs0 _ _ HM). }
  pose proof (ut_ni (Hw := eq_refl) cs0 u P HUT sm HR) as H2.
  assert (HRel : C.RelS (C.tieOf (mpcsrs u)) (C.tieOf (mpcsrs r))
                   (RiscvMachine.getLog (getMachine (mpbase u))) (RiscvMachine.getLog (getMachine (mpbase r))) sm r).
  { cbv [C.RelS sm]. cbn [mpbase mpcsrs mpmode getMachine].
    refine (conj _ (conj (eq_sym Hr) (conj (conj Hc (conj eq_refl eq_refl)) (C.vmu _ _ _ eq_refl)))).
    exact (C.BRelT_of_withMem _ _ _ _ Hrg Hpc Hnpc Hxa eq_refl eq_refl). }
  assert (HI : C.XInv sm).
  { intros _. cbv [sm]. cbn [mpbase mpcsrs getMachine]. revert HXA. cbn [mpbase getMachine].
    generalize (getMachine (mpbase u)) as bu. intros bu. destruct bu. cbn. intros HXA. exact HXA. }
  pose proof (C.ut_rel (Hw := eq_refl) _ _ hlog_fe _ _ sm _ H2 HI r HRel) as H3.
  eapply runsToNonDet.runsTo_weaken; [ exact H3 | ].
  intros t2 (t1' & Hp & HR1). exists t1'. exact (conj Hp HR1).
Qed.

Print Assumptions ut_resumeC.
