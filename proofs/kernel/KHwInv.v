(** * A5 (i) : un invariant de pas tiré du théorème final.

    [KFinalC.system_from_reset_C] est une propriété « toute exécution atteint » ([RT]).  Pour la composer avec
    [KamiPrivEnd.p4mm_priv_sound], il faut un invariant conservé par chaque pas.  [SysInv s] : toute exécution
    depuis [s] (pas [XS] : un [run1] dont les issues normales et les traps sont prises en compte) atteint un bon
    état.  [sysinv_step] : de [SysInv s], toute issue d'un pas vérifie de nouveau [SysInv] — d'un bon état, par
    [KChain9.good2_step] (la phase utilisateur puis le noyau ramènent à un bon état) ; sinon, par définition.
    [sysinv_reset] : depuis l'état de reset, toute exécution atteint un état où [SysInv] vaut, et le reset lui-même
    vérifie [SysInv]. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import compiler.util.Common.
Require Import riscv.Platform.MinimalLogging bedrock2.MetricLogging riscv.Platform.MetricMinimal.
Require Import riscv.Utility.Utility riscv.Utility.Encode coqutil.Map.SortedList coqutil.Tactics.fwd.
Require Import riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MMIO bedrock2.FE310CSemantics coqutil.Map.SortedListZ.
Require Import KCompile KChain6 KChain8 KImageStat KImageEx KImageHex KImageHex2 KReset KChain9 KFinalC KSafeImg.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip
  processor.KernelPhase processor.KernelConf2 processor.KernelMT.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** Un pas de la machine privilégiée, trap comprise. *)
Definition XS (s : MPrivMachine) (mid : MPrivMachine -> Prop) : Prop := sat_step (run1 RV32IM : M unit) s mid.

Definition SysInv (s : MPrivMachine) : Prop := runsTo XS s (Good2 imgP).

Lemma UT_XS s P Q : UT s P -> (forall t, P t -> runsTo XS t Q) -> runsTo XS s Q.
Proof.
  unfold UT. intros H Hc. induction H as [s P HP | s P mid Hs Hmid IH].
  - exact (Hc s HP).
  - destruct Hs as [_ Hsat]. apply (runsToStep _ _ _ mid); [exact Hsat|].
    intros s' Hm. exact (IH s' Hm Hc).
Qed.

Lemma RT_XS s P Q : RT s P -> (forall t, P t -> runsTo XS t Q) -> runsTo XS s Q.
Proof.
  unfold RT. intros H Hc. induction H as [s P HP | s P mid Hs Hmid IH].
  - exact (Hc s HP).
  - apply (runsToStep _ _ _ mid).
    + unfold XS, sat_step. eapply sat_weaken; [ | | exact (proj2 Hs)]; [intros r s' H'; exact H' | intros s' Hf; contradiction].
    + intros s' Hm. exact (IH s' Hm Hc).
Qed.

Lemma Good2_user s : Good2 imgP s -> mpmode s = User.
Proof. intros (curp & ctxs & qs & R & m0 & mc0 & h0 & -> & _). reflexivity. Qed.

(** L'invariant est conservé par tout pas. *)
Theorem sysinv_step s : SysInv s -> XS s SysInv.
Proof.
  intros H. destruct H as [Hg | mid Hs Hmid].
  - pose proof (good2_step Hled_img imgP (stat2_img E_pcode_ex) ksafeG_img s Hg) as HU.
    unfold UT in HU. destruct HU as [HP | mid Hs Hmid].
    + exfalso. destruct HP as [Hm _]. rewrite (Good2_user s Hg) in Hm. discriminate Hm.
    + destruct Hs as [_ Hsat]. unfold XS, sat_step.
      eapply sat_weaken; [ | | exact Hsat]; [ intros r s' Hm | intros s' Hm ];
        (refine (UT_XS s' _ _ (Hmid s' Hm) _); intros t (_ & Hrt);
         refine (RT_XS t _ _ Hrt _); intros u Hu; exact (runsToDone _ _ _ Hu)).
  - unfold XS, sat_step in *.
    eapply sat_weaken; [ | | exact Hs]; [ intros r s' Hm; exact (Hmid s' Hm) | intros s' Hm; exact (Hmid s' Hm) ].
Qed.

(** Depuis le reset : tout état de reset vérifie l'invariant. *)
Theorem sysinv_reset (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s, St (Wd 0) regs img_mem xs_img2 nil h s -> SysInv s.
Proof.
  intros Hok Hregs s Hs.
  refine (RT_XS s _ _ (system_from_reset_C h regs Hok Hregs s Hs) _).
  intros t Ht. exact (runsToDone _ _ _ (Ht O)).
Qed.
