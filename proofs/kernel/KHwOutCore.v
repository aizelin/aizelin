(** * Noyau pur de KHwOut : [outev], [msgw_not_m1], [outlog_S], [outlog_suffix].
    Ne dépend ni de KHw ni de KHwIrq (donc ni de IrqOff / static_ok). Emprunté par les T8Cons*. *)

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
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Platform.FE310ExtSpec riscv.Platform.MetricLogging riscv.Platform.RiscvMachine.
Require Import processor.KernelUSysR.
Require Import KHwInv KHwMem KChain10 KOut.

Open Scope Z_scope.
Local Open Scope list_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** ** La sortie attendue, explicitement *)
Definition outev (i : Z) : LogItem :=
  mmioStoreEvent (n := 4) (pcZ 0x1001200c) (regToInt32 (Utility.sll (msgw i) 16)).

Lemma msgw_not_m1 i : 0 <= i <= 19 -> Utility.reg_eqb (msgw i) (ZToReg (-1)) = false.
Proof.
  intros Hi.
  assert (E: i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/
             i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18 \/ i = 19) by lia.
  repeat (destruct E as [-> | E]; [vm_compute; reflexivity|]). subst i. vm_compute. reflexivity.
Qed.

Lemma outlog_S k : outlog (S k) = outev (Z.of_nat (k mod 20)) :: outlog k.
Proof.
  cbn [outlog]. unfold cons_out. rewrite msgw_not_m1; [reflexivity|].
  pose proof (Nat.mod_upper_bound k 20 ltac:(lia)). lia.
Qed.

Lemma outlog_suffix k l : LogExt l (outlog k) -> exists j, l = outlog j.
Proof.
  revert l. induction k as [|k IH]; intros l (ev & Hev).
  - destruct ev; [exists 0%nat; exact (eq_sym Hev)|discriminate Hev].
  - rewrite outlog_S in Hev. destruct ev as [|x ev].
    + exists (S k). rewrite outlog_S. exact (eq_sym Hev).
    + injection Hev as _ Hev. exact (IH l (ex_intro _ ev Hev)).
Qed.

