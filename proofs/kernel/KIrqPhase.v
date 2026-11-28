(** * Interruptions, palier 3 : la phase utilisateur dans le pas permissif, avec l invariant [PC K s0].

    [UT_XSI_PC] : [UT_XSI_I] avec l invariant de nœud [PC K s0] (mêmes CSR et mode que le départ, [K] et les
    registres définis conservés), préservé par toutes les issues de tout pas du mode U ([KUserPC.run1_upc]).  Les
    obligations d interruption reçoivent donc [PC K s0 u] pour chaque nœud [u] de la dérivation. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie KHwInvI KUserPC.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr.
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

Theorem UT_XSI_PC K s0 P Q :
  mpmode s0 = User -> HprotC K (mpcsrs s0) ->
  UT s0 P -> (forall t, P t -> runsTo XSI t Q) ->
  (forall u b, PC K s0 u -> irq_taken b u -> r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
  runsTo XSI s0 Q.
Proof.
  intros Hm HK HUT Hc Hi.
  refine (UT_XSI_I (PC K s0) s0 P Q HUT (PC_refl K s0) _ Hc _).
  - intros u mid Hpc Hmu Hs.
    pose proof Hpc as (_ & Hcs & Hmd).
    pose proof (run1_upc (Hw := eq_refl) K (mpcsrs s0) u (fun _ => mid) mid HK
                  (conj Hmu Hcs) Hs) as H2.
    unfold sat_step. eapply sat_weaken; [ | | exact H2 ].
    + intros r t (Ht & Hp). split; [exact Ht | left; exact (PC_trans K _ _ _ Hpc Hp)].
    + intros t (Ht & Hm'). split; [exact Ht | right; exact Hm'].
  - intros u b _ Hpc Ht. exact (Hi u b Hpc Ht).
Qed.
