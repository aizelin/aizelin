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
Require Import KCfgInj KHiNone KHwOutQ KImageBoot KStepIC KMemHi KStepIF KHwInvI KSafeO KOutQD3 KOutQD11 KOutQD12 KOutQP KUConProlQI KStepIG.
Open Scope Z_scope.

Open Scope Z_scope.
Local Open Scope list_scope.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Platform.FE310ExtSpec riscv.Platform.MetricLogging riscv.Platform.RiscvMachine.
Require Import Kami.Syntax Kami.Semantics.
Require Import processor.KamiRiscv processor.KamiPrivEnd processor.Consistency.
Require Import processor.KernelXLe processor.KernelUnch processor.KernelIrq processor.KernelIrqRun.
Require Import processor.KernelUSysR.
Require Import KHwInv KHwMem KChain10 KOut.

Open Scope Z_scope.
Local Open Scope list_scope.

Require Import KBound KImageHex KImageHex2 KReset KFinalC.
Require Import processor.KernelCount processor.KernelBootN processor.KernelMTN.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

Local Open Scope nat_scope.
(** Copies locales de KBoundSys (qui demande KLive/KHw, non nécessaires ici). *)
Local Lemma runsToN_step_mono {S : Type} (st1 st2 : S -> (S -> Prop) -> Prop) :
  (forall s mid, st1 s mid -> st2 s mid) -> forall n s P, runsToN st1 n s P -> runsToN st2 n s P.
Proof.
  intros H n s P Hr. induction Hr as [n s P HP | n s P mid Hs Hmid IH].
  - exact (rtnDone _ _ _ _ HP).
  - exact (rtnStep _ _ _ _ mid (H _ _ Hs) IH).
Qed.

Local Lemma RTstep_XS s mid : RTstep s mid -> XS s mid.
Proof.
  unfold RTstep, XS, sat_step. intros [_ Hs].
  eapply sat_weaken; [ | | exact Hs]; [intros r s' H'; exact H' | intros s' Hf; contradiction].
Qed.

(** * KResetND : port de [KResetN] sur l'invariant avec interruptions.
    Les 26 pas de [boot.s] (amorce 0xD8 acceptée par [boot_RTN], comme [boot_RT] dans KOutQD12) mènent à un état [BootDoneD], les hypothèses de [prolA_QOD_okC] ; [GoodO 0] n'est pas atteint (l'état d'arrivée n'est pas [QInfoI]). *)

Definition BootDoneD (s : MPrivMachine) : Prop :=
  QInfoAXI cs_img s /\ Unch img_mem xs_img2 s /\ ArmedS s /\ HiNone s.

Lemma boot_doneD (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s0, StRet (boot_regs regs h) img_mem xs_img2 nil (hboot h) s0 -> BootDoneD s0.
Proof.
  intros Hok Hregs s0 Hs0. destruct (dynboot_hex2 regs Hregs) as (DB & Hhi).
  assert (HU : Unch img_mem xs_img2 s0).
  { destruct Hs0 as (_ & m & mc & -> & Hpc & Hnp & Hr & Hm & Hx & Hlg).
    unfold Unch, UnchB. cbn [getMachine mpbase]. exact (conj (fun x Hx' => eq_rect _ (fun l => In x l) Hx' _ Hx) (fun x _ => f_equal (fun mm => map.get mm x) Hm)). }
  assert (HG : Good2LAr (cs_of (Wd 0) ctxs_img qs_img) imgP s0).
  { refine (boot_good2LAr imgP (mach_img2 regs) h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl _ Hok DB Hhi _ _ ctxs_img_cfginj s0 Hs0).
    - vm_compute. reflexivity.
    - exact ctxs_img_all.
    - exact ctxs_img_cfg0. }
  assert (E1 : ZToReg 0x840 = ctx_of (pr_cbase imgP) (W2N (Wd 0))) by (vm_compute; reflexivity).
  assert (E4 : RiscvMachine.getLog (mach_img2 regs) = outlog 0) by (vm_compute; reflexivity).
  destruct (boot_ctx imgP (mach_img2 regs) h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl E1 Hok DB Hhi ctxs_img_all ctxs_img_cfg0
              ctxs_img_cfginj E4 s0 Hs0)
    as (m0 & mc0 & h0 & Hs & HD & Hp & Hu & Hn & Hc & Ha & Hpc & Hl).
  assert (HQ : QInfoAX cs_img s0).
  { rewrite Hs. exact (QInfoAX_entry cs_img (Wd 0) ctxs_img qs_img R_img m0 mc0 h0 HD Hp Hu Hn Hc Ha Hl eq_refl eq_refl eq_refl Hpc). }
  exact (conj (QInfoAX_QInfoAXI _ _ HQ) (conj HU (conj (Good2LAr_ArmedS _ _ HG) (hinone_StRet _ _ _ _ _ Hs0)))).
Qed.

Theorem system_from_reset_OND (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  RTsN (length boot_head + S (length boot_stub1 + S (S 0))) (St (Wd 0) regs img_mem xs_img2 nil h) BootDoneD.
Proof.
  intros Hok Hregs.
  apply (boot_RTN (Hw := eq_refl) (n := 0) (Wd 0) (Wd 0xD8) regs img_mem xs_img2 nil h _ img_CodeAt img_XAt img_CodeAt_stub img_XAt_stub ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  intros s0 Hs0. apply rtnDone. exact (boot_doneD h regs Hok Hregs s0 Hs0).
Qed.

Theorem reset_boot_stepsD (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s, St (Wd 0) regs img_mem xs_img2 nil h s -> runsToN XS 26 s BootDoneD.
Proof.
  intros Hok Hregs s Hs.
  pose proof (system_from_reset_OND h regs Hok Hregs s Hs) as H.
  exact (runsToN_step_mono _ _ RTstep_XS _ _ _ H).
Qed.

Theorem boot_sysinvQOD_N (s0 : MPrivMachine) : BootDoneD s0 -> SysInvQODC s0.
Proof. intros (H1 & H2 & H3 & H4). exact (prolA_QOD_okC s0 H1 H2 H3 H4). Qed.

Print Assumptions reset_boot_stepsD.
Print Assumptions boot_sysinvQOD_N.
