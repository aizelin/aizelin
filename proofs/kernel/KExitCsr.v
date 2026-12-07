(** * Interruptions, phase 2, lot L4 (b5) : les CSR après le cycle du noyau, vus par [C.erase].

    [CsrKeep c c'] : les champs de [C.erase] hors PMP (base et mode de [mtvec], [mie], [msip], [tw], [mprv], [meie]) sont
    égaux.  [CsrKeepN c0 c2] : ce que le cycle du noyau garantit entre les CSR de départ [c0] et d'arrivée [c2] : mêmes
    champs, et [meie] nul (le tremplin écrit [mie] à 0).  [exit_csr_keepN] : l'état d'arrivée de la routine de sortie
    ([mret_hw] du matériel [hs_pmp (… (hclr (hs_mscratch h' 0)) …)]) vérifie [CsrKeepN] dès que le matériel du trap [h'] a
    les champs de [h0] ([mpie] du trap = [mie] de [h0]). *)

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
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import KUCon KUConImg.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR.
Require Import KChain9 KStepIA.
Require Import KIrqCycle KGood2I KNodeInv KUserAl KNodeInvA.
Require Import processor.KernelPmpProc processor.KernelPmpSnip.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import processor.KernelPmpSnip.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Definition CsrKeep (c c' : PrivRegs) : Prop :=
  r_mtvb c = r_mtvb c' /\ r_mtvm c = r_mtvm c' /\ r_mie c = r_mie c' /\ r_msip c = r_msip c' /\
  r_tw c = r_tw c' /\ r_mprv c = r_mprv c' /\ r_meie c = r_meie c'.

Definition CsrKeepN (c0 c2 : PrivRegs) : Prop :=
  r_mtvb c2 = r_mtvb c0 /\ r_mtvm c2 = r_mtvm c0 /\ r_mie c2 = r_mie c0 /\ r_msip c2 = r_msip c0 /\
  r_tw c2 = r_tw c0 /\ r_mprv c2 = r_mprv c0 /\ r_meie c2 = 0.

Lemma CsrKeep_trans c1 c2 c3 : CsrKeep c1 c2 -> CsrKeep c2 c3 -> CsrKeep c1 c3.
Proof. intros (A1&A2&A3&A4&A5&A6&A7) (B1&B2&B3&B4&B5&B6&B7). repeat split; congruence. Qed.

(** [CsrKeep] d'un état déjà relié à [c0], suivi d'un cycle : le nouvel état est relié à [c2] (sous [meie c0 = 0]). *)
Lemma CsrKeep_cycle cu c0 c2 : CsrKeep cu c0 -> r_meie c0 = 0 -> CsrKeepN c0 c2 -> CsrKeep cu c2.
Proof.
  intros (A1&A2&A3&A4&A5&A6&A7) Hm (B1&B2&B3&B4&B5&B6&B7). repeat split; congruence.
Qed.

Lemma exit_fields (h' : HW) c z cfg :
  let hh := hs_pmp (hs_mscratch (hs_mepc (hs_mscratch (hclr (hs_mscratch h' 0)) c) z) c) cfg in
  h_mtvec hh = h_mtvec h' /\ h_mpie hh = h_mpie h' /\ h_msip hh = h_msip h' /\ h_tw hh = h_tw h' /\ h_meie hh = 0 /\
  h_mpp hh = h_mpp h'.
Proof. intros hh. repeat split; reflexivity. Qed.

Lemma exit_csr_keepN (h0 h' : HW) c z cfg :
  h_mpp h' = 0 -> Z.shiftl (h_mtvec h') (-2) = Z.shiftl (h_mtvec h0) (-2) ->
  bitSlice (h_mtvec h') 0 2 = bitSlice (h_mtvec h0) 0 2 -> h_mpie h' = h_mie h0 -> h_msip h' = h_msip h0 -> h_tw h' = h_tw h0 ->
  h_mprv h0 = 0 ->
  CsrKeepN (of_hw h0)
    (of_hw (mret_hw (hs_pmp (hs_mscratch (hs_mepc (hs_mscratch (hclr (hs_mscratch h' 0)) c) z) c) cfg))).
Proof.
  intros Hmpp H1 H2 H3 H4 H5 H6.
  destruct (exit_fields h' c z cfg) as (F1 & F2 & F3 & F4 & F5 & F6). cbv zeta in F1, F2, F3, F4, F5, F6.
  remember (hs_pmp (hs_mscratch (hs_mepc (hs_mscratch (hclr (hs_mscratch h' 0)) c) z) c) cfg) as hh eqn:Hhh.
  unfold CsrKeepN, of_hw, mret_hw. cbn [r_mtvb r_mtvm r_mie r_msip r_tw r_mprv r_meie h_mtvec h_mpie h_msip h_tw h_meie h_mprv].
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
  - rewrite F1. exact H1.
  - rewrite F1. exact H2.
  - rewrite F2. exact H3.
  - rewrite F3. exact H4.
  - rewrite F4. exact H5.
  - cbv [mret_mprv]. rewrite F6, Hmpp. cbn. exact (eq_sym H6).
  - exact F5.
Qed.

Print Assumptions exit_csr_keepN.
