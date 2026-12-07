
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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
Require Import KChain8 KImageStat.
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
Require Import KImageLayout KImageStat KChain8.
Require Import processor.KernelPmpProc processor.KernelPmpSnip.

Open Scope Z_scope.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Lemma len_k : length instrs_kernel = 303%nat.
Proof. unfold instrs_kernel. vm_compute. reflexivity. Qed.

Ltac solve_verify :=
  unfold verify, respects_bounds, verify_iset; cbn;
  repeat first [ exact I | (left; reflexivity) | split | lia ];
  try (cbv [verify_R verify_I verify_I_shift_57 verify_I_shift_66 verify_I_system verify_S verify_SB verify_U verify_UJ verify_Fence verify_Invalid]; repeat first [ exact I | split | lia ]);
  try (cbv; intros; discriminate).

Lemma instrs_kernel_valid : forall i, In i instrs_kernel -> verify i RV32IM.
Proof.
  rewrite <- Forall_forall.
  let l := eval vm_compute in instrs_kernel in
  let E := fresh "E" in
  assert (E : instrs_kernel = l) by (vm_compute; reflexivity); rewrite E; clear E.
  repeat apply Forall_cons. all: try apply Forall_nil.
  all: time solve_verify.
Qed.

Ltac valid_list :=
  rewrite <- Forall_forall;
  match goal with |- Forall _ ?L =>
    let l := eval vm_compute in L in
    let E := fresh "E" in
    assert (E : L = l) by (vm_compute; reflexivity); rewrite E; clear E
  end;
  repeat apply Forall_cons; try apply Forall_nil;
  [> solve_verify .. ].

Lemma entry_valid : forall i, In i (entry_prog 172) -> verify i RV32IM.
Proof. valid_list. Qed.
Lemma tramp_valid : forall i, In i (tramp_prog 860) -> verify i RV32IM.
Proof. valid_list. Qed.
Lemma exit_valid : forall i, In i exit_prog_a0 -> verify i RV32IM.
Proof. valid_list. Qed.
Lemma prod_valid : forall i, In i prod_prog -> verify i RV32IM.
Proof. valid_list. Qed.
Lemma cons_valid : forall i, In i cons_prog -> verify i RV32IM.
Proof. valid_list. Qed.
Lemma len_entry : length (entry_prog 172) = 42%nat. Proof. vm_compute. reflexivity. Qed.
Lemma len_tramp : length (tramp_prog 860) = 10%nat. Proof. vm_compute. reflexivity. Qed.
Lemma len_exit : length exit_prog_a0 = 39%nat. Proof. vm_compute. reflexivity. Qed.
Lemma len_prod : length prod_prog = 39%nat. Proof. vm_compute. reflexivity. Qed.
Lemma len_cons : length cons_prog = 31%nat. Proof. vm_compute. reflexivity. Qed.
Lemma snip_valid0 : forall i, In i (snip_prog cfgP0) -> verify i RV32IM.
Proof. valid_list. Qed.
Lemma snip_valid1 : forall i, In i (snip_prog cfgP1) -> verify i RV32IM.
Proof. valid_list. Qed.
Lemma snip_valid2 : forall i, In i (snip_prog cfgP2) -> verify i RV32IM.
Proof. valid_list. Qed.
Lemma idle_valid : forall i, In i idle_prog -> verify i RV32IM.
Proof. valid_list. Qed.
Lemma len_idle : length idle_prog = 10%nat. Proof. vm_compute. reflexivity. Qed.
Lemma len_snip2 : length (snip_prog cfgP2) = 15%nat. Proof. vm_compute. reflexivity. Qed.
Lemma len_snip0 : length (snip_prog cfgP0) = 15%nat. Proof. vm_compute. reflexivity. Qed.
Lemma len_snip1 : length (snip_prog cfgP1) = 15%nat. Proof. vm_compute. reflexivity. Qed.
