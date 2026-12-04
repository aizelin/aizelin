(** * Interruptions, phase 2, lot L4 (c-3) : le nœud interrompu réel comme témoin de [PuB].

    [UT_PuB_node] : sous la configuration du producteur ([cfgP0]), si [s0] (état de départ de la phase) et [u] (nœud
    interrompu, même journal : [LogSame]) ont un pc admis par [PmpPc], alors la phase restante de [u] vers un trap du
    site avec le journal de la phase de [s0] ([P0] de [UT_XSI_TAULQ]) est exactement [PuB h0 u] : aucun fantôme ni
    relation [BRelT] plus faible n'est nécessaire pour le journal ([phase_log_node]).

    [PuB] et [P0] ne diffèrent que par le journal de phase ; l'égalité vient de [phase_log_node] (KNodeInvL). *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.Memory riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie KHwInvI KUserPC KIrqPhase KIrqDrive.
Require Import KChain6 KChain8 KUCon KStepIA KNodeInv KUserAl KNodeInvA KLogU KNodeInvL KGoodIB KSiteExt.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelUProd processor.KernelUSys processor.KernelPmpProc.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Utility.runsToNonDet.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Section IrqPend.
  Context {UC : UCon} {SE : SiteExt UC}.
  Local Notation TrapAny := (TrapAnyG (@site UC)).
  Local Notation Regs u := (RiscvMachine.getRegs (getMachine (mpbase u))).
  Local Notation Pc u := (RiscvMachine.getPc (getMachine (mpbase u))).
  Local Notation Lg u := (RiscvMachine.getLog (getMachine (mpbase u))).

  (** [UT u P0] donne directement [UT u (PuB h0 u)]. *)
  Lemma UT_PuB_node h0 (s0 u : MPrivMachine) :
    h_pmpcfg0 h0 = cfgP0 -> PmpPc (Pc s0) h0 -> PmpPc (Pc u) h0 -> LogSame s0 u ->
    UT u (fun t => mpmode t = Machine /\ TrapAny (phase_log (Pc s0) (Regs s0) (Lg s0)) h0 t) ->
    UT u (PuB h0 u).
  Proof.
    intros Hc H0 Hu Hl HUT. unfold PuB.
    rewrite (phase_log_node h0 s0 u Hc H0 Hu Hl). exact HUT.
  Qed.
End IrqPend.

Print Assumptions UT_PuB_node.
