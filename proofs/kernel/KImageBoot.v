(** * J8 / A2 (partie calculatoire) : contextes initiaux de l'image réelle.

    [ctxs_img] reproduit ce que [scripts/mk-image.py] écrit à 0x840 : pour chaque processus, 36 mots nuls sauf le
    pc (slot 32 : 0x2000 / 0x3000 / 0x1C00), le sp utilisateur (slot 2 : 0x6000 / 0x8000 / 0, le processus 2 n'a pas de pile)
    et la pile du noyau (slot 35 : 0x1800). *)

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
Require Import KImageLayout KImageStat KChain8 KUCon KUConImg.
Require Import processor.KernelPmpProc.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).

(** Mot 0 : l'adresse de la routine de réglage PMP du processus (C4c : 0x60 pour le producteur, 0x9C pour le
    consommateur, 0x7C0 pour le processus 2, voir [KernelPmpSnip]). *)
Definition ctx_img (cfg pc sp : Z) : list word :=
  [Wd cfg; Wd 0] ++ [Wd sp] ++ List.repeat (Wd 0) 29 ++ [Wd pc; Wd 0; Wd 0; Wd 0x1800].

Definition ctxs_img : list word := ctx_img 0x60 0x2000 0x6000 ++ ctx_img 0x9C 0x3000 0x8000 ++ ctx_img 0x7C0 0x1C00 0.

Lemma ctxs_img_length : length ctxs_img = (36 * 3)%nat.
Proof. vm_compute. reflexivity. Qed.

Lemma ctxs_img_shi : forall p, (p < 3)%nat -> nth (36 * p + 35) ctxs_img (bits.of_Z 32 0) = Wd 0x1800.
Proof.
  intros p Hp. destruct p as [ | [ | [ | p ] ] ]; try lia; vm_compute; reflexivity.
Qed.

Lemma ctxs_img_all : CtxAll 3 ctxs_img.
Proof.
  split.
  - intros q Hq. cbv [ust UC_img USt3].
    destruct q as [ | [ | [ | q ] ] ]; try lia.
    + left. vm_compute. reflexivity.
    + right; right; right; left. vm_compute. reflexivity.
    + right; right; right; right; right; right; left. vm_compute. reflexivity.
  - intros q Hq. unfold PcCfg, SnipPc.
    destruct q as [ | [ | [ | q ] ] ]; try lia;
    refine (conj (fun H => _) (conj (fun H => _) (fun H => _)));
    first [ (vm_compute; reflexivity)
          | (exfalso; revert H; vm_compute; intros H;
             first [ discriminate H | exact (H eq_refl) | (destruct H as [H _]; exact (H eq_refl)) | (destruct H as [_ H]; discriminate H) ]) ].
Qed.

Lemma ctxs_img_cfg0 : Zmod.unsigned (nth (36 * W2N (Wd 0)) ctxs_img (bits.of_Z 32 0)) = 0x60.
Proof. vm_compute. reflexivity. Qed.
