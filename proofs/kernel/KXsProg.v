(** * Interruptions, phase 2, lot L4 (c-3), (H1) : premier lemme du plan (W) pour [Xa].

    Les adresses exécutables de l'image ([xs_img2]) à partir de 0x1C00 sont exactement celles des programmes
    ([XProg]) : un octet exécutable d'un nœud utilisateur qui est aussi accessible (donc au-dessus de 0x1C00 sous
    [PmpAny], [acc_ge_1C00]) est un octet de programme.  C'est ce qui permet d'affaiblir la clause
    « [forall a, In a (Xa u) -> XProg a] » de [PendingB] en « [forall a, In a (Xa u) -> Acc cs0 a -> XProg a] »,
    démontrable depuis [Unch] (Xa u ⊆ xs_img2). *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import Kernel KCompile KChain4 KChain6 KChain8 KReset KUCon KAccReg KSafeGI KSafeGOI KCfgInj KFrameL4.
Require KHwMie.
Require Import processor.PrivPlatform processor.CsrSpec processor.PmpSpec processor.KernelConf processor.KernelUserNI
  processor.KernelUProd processor.KernelPmpProc processor.KernelPmpSnip processor.KernelUSysR processor.KernelPhase
  processor.KernelSaves processor.KernelProgs.
Require Import riscv.Platform.FE310ExtSpec.
Require Import coqutil.Map.Interface.
Require Import KImageStat KImageEx KFootFine KFrameL4b KProgBytes KXProg.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).

(** Tout octet de [xs_img2] à partir de 0x1C00 est un octet de programme. *)
Lemma xs_img2_hi_prog (a : word) : In a xs_img2 -> 0x1C00 <= Zmod.unsigned a -> XProg a.
Proof.
  intros Hin Hge. unfold XProg. unfold xs_img2, xs_img in Hin.
  repeat rewrite in_app_iff in Hin.
  destruct Hin as [H | [H | [H | [H | [H | [H | [H | H]]]]]]].
  - apply In_rangeW_rev in H; [ lia | lia | lia | lia ].
  - apply In_rangeW_rev in H; [ lia | lia | lia | lia ].
  - apply In_rangeW_rev in H; [ lia | lia | lia | lia ].
  - apply In_rangeW_rev in H; [ lia | lia | lia | lia ].
  - apply In_rangeW_rev in H; [ lia | lia | lia | lia ].
  - apply In_rangeW_rev in H; [ lia | lia | lia | lia ].
  - apply In_rangeW_rev in H; [ lia | lia | lia | lia ].
  - apply In_rangeW_rev in H; [ lia | lia | lia | lia ].
Qed.

(** Un octet exécutable de l'image qui est accessible sous une PMP de processus est un octet de programme. *)
Lemma xa_acc_prog (h : HW) (a : word) : PmpAny h -> In a xs_img2 -> Acc (of_hw h) a -> XProg a.
Proof.
  intros HPmp Hin Hacc. apply xs_img2_hi_prog; [ exact Hin | ].
  destruct HPmp as [H | [H | H]].
  - exact (acc_ge_1C00 h cfgP0 a H (or_introl eq_refl) Hacc).
  - exact (acc_ge_1C00 h cfgP1 a H (or_intror (or_introl eq_refl)) Hacc).
  - exact (acc_ge_1C00 h cfgP2 a H (or_intror (or_intror eq_refl)) Hacc).
Qed.

Print Assumptions xa_acc_prog.
