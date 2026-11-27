(** * A5.1 : le théorème final, relié à l'exécution.

    Version de [KReset.system_from_reset] où les phases sont celles de l'exécution ([KChain9.LiveC]) : depuis tout
    état de reset (pc 0, mode M, CSR valides, registres définis, RAM = l'image réelle), toute exécution traverse
    [boot.s] et atteint un bon état [s0] tel que, pour tout [n], toute exécution depuis [s0] enchaîne [n] phases
    complètes (phase utilisateur jusqu'à une trap, puis cycle du noyau jusqu'à un nouvel état bon).  [Live], lui,
    ne reliait à l'exécution que la première phase (voir [docs/tcb.md], constat du 2026-10-24). *)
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

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).

(** Depuis l'état d'arrivée de [boot.s], pour une mémoire de démarrage qui satisfait [DynBoot]/[UHi]. *)
Theorem system_runs_C (mb : RiscvMachine.RiscvMachine) (h : HW) curp ctxs qs R :
  curp = Wd 0 -> ctxs = ctxs_img -> @hw_okM 32 h ->
  DynBoot imgP curp ctxs qs R mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (boot_regs (RiscvMachine.getRegs mb) h) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  forall n, LiveC imgP n s0.
Proof.
  intros Hcur Hctxs Hok DB Hhi s0 Hs0 n.
  refine (liveC_all Hled_img imgP (stat2_img E_pcode_ex) ksafeG_img n s0 _).
  refine (boot_good2 imgP mb h curp ctxs qs R eq_refl eq_refl _ Hok DB Hhi _ _ s0 Hs0).
  - subst curp. vm_compute. reflexivity.
  - subst ctxs. exact ctxs_img_all.
  - subst curp ctxs. exact ctxs_img_cfg0.
Qed.

(** Pour la mémoire réelle de l'image. *)
Theorem system_runs_hex_C (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s0, StRet (boot_regs regs h) img_mem xs_img2 nil (hboot h) s0 ->
  forall n, LiveC imgP n s0.
Proof.
  intros Hok Hregs s0 Hs0 n. destruct (dynboot_hex2 regs Hregs) as (DB & Hhi).
  exact (system_runs_C (mach_img2 regs) h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl Hok DB Hhi s0 Hs0 n).
Qed.

(** Depuis l'état de reset. *)
Theorem system_from_reset_C (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  RTs (St (Wd 0) regs img_mem xs_img2 nil h) (fun s0 => forall n, LiveC imgP n s0).
Proof.
  intros Hok Hregs.
  apply (boot_RT (Hw := eq_refl) (Wd 0) (Wd 0xD8) regs img_mem xs_img2 nil h _ img_CodeAt img_XAt img_CodeAt_stub img_XAt_stub ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  intros s0 Hs0. apply RT_done. exact (system_runs_hex_C h regs Hok Hregs s0 Hs0).
Qed.
