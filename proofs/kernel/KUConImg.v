(** * Le contrat [UCon] pour les deux binaires du dépôt.

    Les champs sont les lemmes déjà démontrés pour [imgP] : [USt3_align], [trapsite_ctx], [pccfg_site] (KChain8) et
    [user_UTR] (KernelUSysR). *)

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
Require Import KUCon.
Require Import processor.KernelUSysR.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Section ImgFacts.
  Local Notation word := (bits 32).
  Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
  Lemma USt3_align (w r1 r8 : word) : USt3 w r1 r8 -> ZToReg (Z.land (Zmod.unsigned w) (-4)) = w.
  Proof.
    unfold USt3.
    intros [ H | [ (H & _) | [ (H & _) | [ H | [ (H & _) | [ (H & _) | [ H | [ H | H ] ] ] ] ] ] ] ]; rewrite H; unfold pcZ;
      rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia); reflexivity.
  Qed.

  Lemma trapsite_ctx pcE (r : regsT) :
    TrapSite pcE r -> USt3 (Zmod.add (ZToReg pcE : word) (bits.of_Z 32 4)) (getReg r 1) (getReg r 8).
  Proof.
    unfold TrapSite, USt3.
    intros [ ( -> & H) | [ ( -> & H) | [ ( -> & H) | [ ( -> & H) | [ ( -> & H) | ( -> & H) ] ] ] ] ].
    - destruct H as (_ & H1 & s & Hs & Hr). right; left. refine (conj _ (conj H1 (ex_intro _ s (conj Hs Hr)))). vm_compute; reflexivity.
    - destruct H as (_ & H1 & s & Hs & Hr). right; right; left. refine (conj _ (conj H1 (ex_intro _ s (conj Hs Hr)))). vm_compute; reflexivity.
    - destruct H as (_ & H1). right; right; right; right; left. refine (conj _ H1). vm_compute; reflexivity.
    - destruct H as (_ & H1). right; right; right; right; right; left. refine (conj _ H1). vm_compute; reflexivity.
    - right; right; right; right; right; right; right; left. vm_compute; reflexivity.
    - right; right; right; right; right; right; right; right. vm_compute; reflexivity.
  Qed.

  Lemma pccfg_site pcE (r : regsT) (cfg : word) :
    SnipPc pcE (Zmod.unsigned cfg) -> TrapSite pcE r ->
    PcCfg cfg (Zmod.add (ZToReg pcE : word) (bits.of_Z 32 4)).
  Proof.
    intros H Hs. unfold PcCfg, SnipPc.
    assert (Hu : forall v, 0 <= v -> v + 4 < 2 ^ 32 -> Zmod.unsigned (Zmod.add (ZToReg v : word) (bits.of_Z 32 4)) = v + 4).
    { intros v Hv Hv2. change (Zmod.add (ZToReg v : word) (bits.of_Z 32 4)) with (Utility.add (ZToReg v : word) (ZToReg 4)).
      rewrite add_ZToReg32. apply unsigned_ZToReg32. lia. }
    unfold TrapSite in Hs.
    destruct H as (H2 & H0 & H1).
    destruct Hs as [ (-> & _) | [ (-> & _) | [ (-> & _) | [ (-> & _) | [ (-> & _) | (-> & _) ] ] ] ] ];
      rewrite Hu by (change (2 ^ 32) with 4294967296; lia); refine (conj _ (conj _ _)); intros Hl;
      first [ (apply H2; lia) | (apply H0; lia) | (apply H1; lia) | (exfalso; lia) ].
  Qed.
  Lemma site_range_img pcE (r : regsT) : TrapSite pcE r -> 0 <= pcE /\ pcE + 4 < 4294967296 /\ Z.land pcE (-4) = pcE.
  Proof.
    unfold TrapSite. intros [ (-> & _) | [ (-> & _) | [ (-> & _) | [ (-> & _) | [ (-> & _) | (-> & _) ] ] ] ] ]; (split; [lia | split; [lia | reflexivity] ]).
  Qed.
End ImgFacts.

Definition UC_img : UCon :=
  mkUCon USt3 TrapSite USt3_align trapsite_ctx pccfg_site site_range_img
    (fun r1 r8 => or_introl eq_refl)
    (fun Hled regs pc mem xa lg h HE Hp Hu => user_UTR Hled regs pc mem xa lg h HE Hp Hu).

#[global] Existing Instance UC_img.

Print Assumptions UC_img.
