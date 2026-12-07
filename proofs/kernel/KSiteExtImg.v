(** * Interruptions, phase 2 : instance [SiteExt] pour les deux binaires du dépôt ([UC_img]).

    [TrapSite] n'interroge les registres que par [getReg] (1, 8, 17) : deux tables [C.RegAgree] la satisfont ensemble. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import compiler.util.Common.
Require Import riscv.Platform.MinimalLogging bedrock2.MetricLogging riscv.Platform.MetricMinimal.
Require Import riscv.Utility.Utility riscv.Utility.Encode coqutil.Map.SortedList coqutil.Tactics.fwd.
Require Import compiler.MemoryLayout compiler.StringNameGen riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MMIO bedrock2.FE310CSemantics coqutil.Map.SortedListZ.
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
Require Import processor.KernelBoot.
Require Import processor.KernelPmpProc processor.KernelUSysR.
Require Import KUCon KUtRel KUtRelC KUConImg KSiteExt.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelUSys processor.KernelUProd processor.KernelUCons processor.KernelUIdle.
Require Import riscv.Platform.MinimalMMIO.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Lemma trapsite_agree pcE (r r' : @Interface.map.rep Z (bits 32) KCompile.localsL32) :
  C.RegAgree r r' -> TrapSite pcE r -> TrapSite pcE r'.
Proof.
  intros H Hs. unfold TrapSite, SendRp, YieldRp, RecvRp, CYieldRp, RelRecvRp, RelSendRp in Hs |- *.
  try rewrite <- (H 17); try rewrite <- (H 1); try rewrite <- (H 8); try rewrite <- (H 10); try rewrite <- (H 11).
  exact Hs.
Qed.

#[global] Instance SiteExt_img : SiteExt UC_img := fun pcE r r' H Hs => trapsite_agree pcE r r' H Hs.

Print Assumptions SiteExt_img.
