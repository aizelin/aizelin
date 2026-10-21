(** * J8 / A3 : énoncé final de bouclage pour l'image réelle.

    Instancie [boot_live2] avec les paramètres de [scripts/mk-image.py] ([imgP], voir [KImageStat]). Les hypothèses
    restantes sont exactement : [KSafe imgP] (sûreté du noyau compilé, voir l'obstacle B2 de [docs/tcb.md]), l'existence
    d'une mémoire satisfaisant [Pcode] (témoin de non-vacuité de la disposition), l'état d'amorçage concret
    ([DynBoot], [UHi], [CtxAll], à établir pour le contenu de l'image : plan A2) et le matériel en bon état de marche. *)

Require Import Coq.Lists.List.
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
Require Import KSend KRecv KArr Kernel KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KImageLayout KImageStat KChain8 KImageBoot KImageEx.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

Theorem system_runs (Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c)) (HKS : KSafe imgP)
  (mb : RiscvMachine.RiscvMachine) (h : HW) curp ctxs qs R :
  curp = Wd 0 -> ctxs = ctxs_img -> @hw_ok 32 h ->
  DynBoot imgP curp ctxs qs R mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (hboot h) s0 ->
  forall n, Live imgP n s0.
Proof.
  intros Hcur Hctxs Hok DB Hhi s0 Hs0 n.
  refine (boot_live2 Hled imgP mb h curp ctxs qs R (stat2_img E_pcode_ex) HKS eq_refl eq_refl _ Hok DB Hhi _ s0 Hs0 n).
  - subst curp. vm_compute. reflexivity.
  - subst ctxs. exact ctxs_img_all.
Qed.
