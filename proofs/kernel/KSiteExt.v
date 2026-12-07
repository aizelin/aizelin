(** * Interruptions, phase 2 : le [site] ne dépend des registres que par leurs valeurs lues.

    [C.RegAgree] (KUtRelC) ne compare que les valeurs lues par [getReg] ; la reprise d'une phase interrompue relie deux
    tables de registres qui ne diffèrent que par des clés hors de 1..31.  [SiteExt UC] dit que le [site] du contrat
    [UCon] respecte cette équivalence ; l'instance du dépôt est dans [KSiteExtImg]. *)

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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7 KTrapG.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelConf processor.KernelConf2 processor.KernelUserNI processor.KernelPhase processor.KernelUser.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Utility.runsToNonDet riscv.Spec.Machine riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import coqutil.Map.Interface.


Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Require Import KUCon KUtRel KUtRelC.

Class SiteExt (UC : UCon) : Prop :=
  site_agree : forall pcE (r r' : @Interface.map.rep Z (bits 32) KCompile.localsL32),
    C.RegAgree r r' -> @site UC pcE r -> @site UC pcE r'.
