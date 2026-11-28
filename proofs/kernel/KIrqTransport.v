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
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie KUtCsr.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr processor.KernelUserNI.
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

Theorem ut_resume cs0 u r P :
  UT u P -> mpmode u = User -> mpmode r = User -> CsrRel (mpcsrs u) (mpcsrs r) ->
  pmpsame (mpcsrs r) cs0 -> BEq cs0 (getMachine (mpbase u)) (getMachine (mpbase r)) ->
  UT r (fun t2 => exists t1 t1', P t1 /\ RelS t1 t1' /\ MRel cs0 t1' t2).
Proof.
  intros HUT Hu Hr Hc Hs HB.
  set (sm := mkMPrivMachine (mkMetricRiscvMachine (getMachine (mpbase u)) (getMetrics (mpbase r))) (mpcsrs r) User).
  assert (HR : RelS u sm) by (cbv [RelS sm]; cbn [mpbase mpcsrs mpmode getMachine]; exact (conj eq_refl (conj Hu Hc))).
  pose proof (ut_csr (Hw := eq_refl) u P HUT sm HR) as H1.
  assert (HM : MRel cs0 sm r).
  { cbv [MRel sm]. cbn [mpbase mpcsrs mpmode getMachine getMetrics].
    refine (conj eq_refl (conj (eq_sym Hr) (conj Hs (conj eq_refl HB)))). }
  pose proof (ut_ni (Hw := eq_refl) cs0 sm _ H1 r HM) as H2.
  eapply runsToNonDet.runsTo_weaken; [ exact H2 | ].
  intros t2 (t1' & (t1 & Hp & HR1) & HM1). exists t1, t1'. exact (conj Hp (conj HR1 HM1)).
Qed.
