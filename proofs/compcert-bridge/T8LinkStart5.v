(** * T8 (lot d1, EcallLink) : le premier état utilisateur de l'image, après [boot.s]

    DÉMONTRÉ.  À partir des hypothèses d'[ecall_exec_boot] (image, démarrage), le premier état utilisateur [m] vérifie [Dyn imgP]
    avec [pc m = 0x2000] ([KOut.boot_good2_w]) et, par [T8LinkStart4.prod_link_dyn], les relations de départ de CompCert pour le
    producteur : [Rm DomU (reduce m) m], [Rz], puis [srel] / [mrel] après le crt0 ([first_user_prod_link]).

    NON FAIT : l'état de départ du consommateur (atteint après un changement de contexte, enchaînement des rondes). *)
From Coq Require Import ZArith List Lia Bool.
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
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR.

Open Scope Z_scope.

Require Import KChain9 KChain10 KIsoMem KHwInv KImageHex2.
Require Import t8.T8Kernel t8.T8KernelSp t8.T8ExtConf.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
From Coq Require Import ZArith List Lia.
From Stdlib Require Import Zmod.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Utility.Words32Naive.
Require KOut KImageHex.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Ext t8.T8Real.
Require Import compcert.lib.Integers.

Require KOut KImageHex.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Ext t8.T8Run2 t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkStart2 t8.T8LinkStart3 t8.T8LinkStart4.
Require Import t8.T8Producer t8.T8Prod t8.T8Consumer t8.T8Cons KChain8 KImageStat.
Require Import compcert.common.Globalenvs compcert.common.Memory.
Local Open Scope Z_scope.

Section First.
  Context {mmio_spec : MMIOSpec}.

  Theorem first_user_prod_link (Hp : Archi.ptr64 = false) (mm : Memory.Mem.mem) (Hmm : Genv.init_mem (T8Prod.prog Hp) = Some mm)
    (mb : RiscvMachine.RiscvMachine) (h : HW) :
    @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
    forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
                 (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
    exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
      Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU (reduce m) m /\ Rz (reduce m) /\
      T8Sim.step (Auipc 2 16384) (reduce m) (fun s1 => T8Sim.step (Addi 2 2 0) s1 (fun s2 => T8Sim.step (Jal 1 16) s2 (fun s3 =>
         srel (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) T8Prod.rs0 s3 /\
         mrel (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) mm s3))).
  Proof.
    intros Hok DB Hhi s0 Hs0.
    assert (Hc : ZToReg 0x840 = ctx_of (pr_cbase imgP) (W2N (Wd 0))) by (vm_compute; reflexivity).
    destruct (KOut.boot_good2_w imgP mb h (Wd 0) ctxs_img qs_img KImageHex.R_img eq_refl eq_refl Hc Hok DB Hhi ctxs_img_all ctxs_img_cfg0 s0 Hs0)
      as (m & mc & h2 & Hs & HD & Hpa & Hhi2 & Hnpc & Hu & Hca & Hpp & Hpc & _).
    exists m, mc, h2. refine (conj Hs (conj HD _)).
    exact (prod_link_dyn (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 (stat2_img E_pcode_ex) HD Hhi2 Hp mm Hmm Hpc).
  Qed.
End First.
Print Assumptions first_user_prod_link.