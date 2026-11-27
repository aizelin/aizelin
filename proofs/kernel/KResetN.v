(** * T14 lot 5.5 (a) : le démarrage compté (engendré par scripts/mk-resetn.py).

    [reset_boot_steps] : de tout état de reset (pc 0, mode M, CSR valides, registres définis, RAM = image), toute exécution de la machine de spécification atteint [GoodO 0] en 26 pas. *)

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
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized compiler.GoFlatToRiscv.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import coqutil.Map.OfListWord coqutil.Word.LittleEndianList coqutil.Lift1Prop coqutil.Datatypes.PropSet.
Require Import KImageLayout KImageStat KChain8 KImageBoot KLayout KExist KImageMem KImageEx.
Require Import KImageWords KImageHex KImageHex2 KSafeImg KFinal.
Require Import processor.KernelMT processor.KernelBootRT.
Require Import KReset KRTEmbedQ KChain9.

Open Scope Z_scope.
Local Open Scope list_scope.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Platform.FE310ExtSpec riscv.Platform.MetricLogging riscv.Platform.RiscvMachine.
Require Import Kami.Syntax Kami.Semantics.
Require Import processor.KamiRiscv processor.KamiPrivEnd processor.Consistency.
Require Import processor.KernelXLe processor.KernelUnch processor.KernelIrq processor.KernelIrqRun.
Require Import processor.KernelUSysR.
Require Import KHwInv KHwMem KHwIrq KHw KChain10 KOut KHwOut.

Open Scope Z_scope.
Local Open Scope list_scope.

Require Import KLive KBound KBoundSys KImageHex KImageHex2 KReset KFinalC.
Require Import processor.KernelCount processor.KernelBootN processor.KernelMTN.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** Jumeau compté de [KOut.system_from_reset_O] : du reset à un bon état [GoodO 0], boot.s fait 26 pas. *)
Theorem system_from_reset_ON (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  RTsN (length boot_head + S (length boot_stub1 + S (S 0))) (St (Wd 0) regs img_mem xs_img2 nil h) (GoodO 0).
Proof.
  intros Hok Hregs.
  apply (boot_RTN (Hw := eq_refl) (n := 0) (Wd 0) (Wd 0xD8) regs img_mem xs_img2 nil h _ img_CodeAt img_XAt img_CodeAt_stub img_XAt_stub ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  intros s0 Hs0. apply rtnDone. destruct (dynboot_hex2 regs Hregs) as (DB & Hhi).
  exact (boot_goodO (mach_img2 regs) h Hok DB Hhi eq_refl s0 Hs0).
Qed.

(** En pas de la machine de spécification : 26 pas [XS] depuis le reset. *)
Theorem reset_boot_steps (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s, St (Wd 0) regs img_mem xs_img2 nil h s -> runsToN XS 26 s (GoodO 0).
Proof.
  intros Hok Hregs s Hs.
  pose proof (system_from_reset_ON h regs Hok Hregs s Hs) as H.
  exact (runsToN_step_mono _ _ RTstep_XS _ _ _ H).
Qed.
