(** * C7 : la sortie avance — vivacité, sur la machine de spécification.

    [goodO_reach] : depuis [GoodO k], toute exécution (pas [XS] : un [run1]) atteint [GoodO (k + 1)] — au plus six
    phases, la mesure [KOut.mu] décroissant strictement à chaque phase sans écriture ([KOut.goodO_step_m]).  [goodO_reach_n] :
    [GoodO (n + k)].  [system_output_live] : depuis le reset, pour tout [n], toute exécution atteint [GoodO n], donc un
    état dont le journal est [outlog n] : [n] caractères écrits sur le port.  [system_output] réunit sûreté ([SysInvO] en
    tout état atteint, journal [outlog j]) et vivacité.  Limite : la machine est celle de la spécification ; la
    sémantique de Kami n'impose aucune équité, et [p4mm_priv_sound] ne relie que les préfixes d'exécution du processeur. *)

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

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** Récurrence sur la mesure : depuis [GoodO k] de mesure au plus [d], toute exécution atteint [GoodO (k + 1)]. *)
Lemma goodO_reach_m d : forall k s, GoodO k s -> (muS k s <= d)%nat -> runsTo XS s (GoodO (S k)).
Proof.
  induction d as [|d IH]; intros k s Hg Hm.
  - exfalso. pose proof (mu_bounds k (RiscvMachine.getRegs (getMachine (mpbase s))) (RiscvMachine.getPc (getMachine (mpbase s)))) as Hb. unfold muS in Hm. lia.
  - refine (UT_XS s _ _ (goodO_step_m Hled_img k s Hg) _). intros t (_ & Hrt).
    refine (RT_XS t _ _ Hrt _). intros u [(Hu & Hlt) | Hu].
    + exact (IH k u Hu ltac:(lia)).
    + exact (runsToDone _ _ _ Hu).
Qed.

(** Depuis [GoodO k], toute exécution atteint [GoodO (k + 1)] : un caractère de plus est écrit. *)
Theorem goodO_reach k s : GoodO k s -> runsTo XS s (GoodO (S k)).
Proof.
  intros Hg. apply (goodO_reach_m 12 k s Hg).
  pose proof (mu_bounds k (RiscvMachine.getRegs (getMachine (mpbase s))) (RiscvMachine.getPc (getMachine (mpbase s)))) as Hb. unfold muS. lia.
Qed.

Theorem goodO_reach_n n : forall k s, GoodO k s -> runsTo XS s (GoodO (n + k)).
Proof.
  induction n as [|n IH]; intros k s Hg; [exact (runsToDone _ _ _ Hg)|].
  eapply runsTo_trans; [exact (goodO_reach k s Hg)|].
  intros t Ht. replace (S n + k)%nat with (n + S k)%nat by lia. exact (IH (S k) t Ht).
Qed.

(** ** Depuis le reset *)
Theorem system_output_live (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall n s, St (Wd 0) regs img_mem xs_img2 nil h s -> runsTo XS s (GoodO n).
Proof.
  intros Hok Hregs n s Hs.
  eapply runsTo_trans; [exact (RT_XS s _ _ (system_from_reset_O h regs Hok Hregs s Hs) (fun t Ht => runsToDone _ _ _ Ht))|].
  intros t Ht. rewrite <- (Nat.add_0_r n). exact (goodO_reach_n n 0 t Ht).
Qed.

(** Sûreté et vivacité réunies : depuis tout état de reset, l'invariant de sortie [SysInvO] tient (tout pas le conserve,
    et le journal de tout état qui le vérifie est un [outlog j]) et, pour tout [n], toute exécution atteint un état dont
    le journal est [outlog n]. *)
Theorem system_output (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s, St (Wd 0) regs img_mem xs_img2 nil h s ->
    SysInvO s /\ (forall n, runsTo XS s (fun s' => logOf s' = outlog n)).
Proof.
  intros Hok Hregs s Hs. split; [exact (sysinvO_reset h regs Hok Hregs s Hs)|].
  intros n. eapply runsTo_weaken; [exact (system_output_live h regs Hok Hregs n s Hs)|].
  intros s' (curp & ctxs & qs & R & m0 & mc0 & h0 & -> & _ & _ & _ & _ & _ & _ & _ & Hlog & _). exact Hlog.
Qed.
