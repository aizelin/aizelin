(** * Interruptions, phase 2, lot L4 (b4) : injectivité des configurations PMP des processus.

    [phase_acc_frame] ([KFrameL4]) exige que la configuration PMP du processus qui s'exécute ([h_pmpcfg0 h0]) soit
    différente de celle du processus interrompu [p0].  Rien dans [CtxAll]/[PmpDyn] ne lie l'indice d'un processus à
    sa configuration : [h_pmpcfg0 h0 = cfg_of_snip (mot 0 du contexte de curp)].  L'invariant [CfgInj npn ctxs] dit que
    les configurations ([cfg_of_snip] du mot 0 de chaque contexte) sont deux à deux distinctes.

    - [CfgInj], [W0Same] (le noyau ne touche pas au mot 0 des contextes) ;
    - [CfgInj_W0Same] : conservation de [CfgInj] par un cycle du noyau qui conserve les mots 0 ;
    - [ctxs_k_W0Same], [entry_W0Same] : l'entrée de trap ([entry_ctxs]) et la transition [ctxs_k] conservent les mots 0 ;
    - [ctxs_img_cfginj] : l'image vérifie [CfgInj 3] (0x60, 0x9C, 0x7C0 donnent [cfgP0], [cfgP1], [cfgP2]) ;
    - [Dyn_cfg_ne] : sous [Dyn] et [CfgInj], pour [p0 <> curp], [h_pmpcfg0 h0] est différente de la configuration de
      [p0], et celle-ci est l'une des trois configurations du système. *)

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
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelPmpProc processor.KernelPmpSnip.
Require Import KChain8 KImageStat KImageBoot.
Require Import coqutil.Map.Interface.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).

(** Les configurations PMP ([cfg_of_snip] du mot 0 du contexte) des [npn] processus sont deux à deux distinctes. *)
Definition CfgInj (npn : nat) (ctxs : list word) : Prop :=
  forall p q, (p < npn)%nat -> (q < npn)%nat -> p <> q ->
    cfg_of_snip (Zmod.unsigned (nth (36 * p) ctxs (bits.of_Z 32 0))) <>
    cfg_of_snip (Zmod.unsigned (nth (36 * q) ctxs (bits.of_Z 32 0))).

(** Les mots 0 des [npn] contextes sont les mêmes. *)
Definition W0Same (npn : nat) (ctxs ctxs' : list word) : Prop :=
  forall j, (j < npn)%nat -> nth (36 * j) ctxs' (bits.of_Z 32 0) = nth (36 * j) ctxs (bits.of_Z 32 0).

Lemma W0Same_refl npn ctxs : W0Same npn ctxs ctxs.
Proof. intros j _. reflexivity. Qed.

Lemma W0Same_trans npn a b c : W0Same npn a b -> W0Same npn b c -> W0Same npn a c.
Proof. intros H1 H2 j Hj. exact (eq_trans (H2 j Hj) (H1 j Hj)). Qed.

Lemma CfgInj_W0Same npn ctxs ctxs' : W0Same npn ctxs ctxs' -> CfgInj npn ctxs -> CfgInj npn ctxs'.
Proof.
  intros HW HI p q Hp Hq Hne. rewrite (HW p Hp), (HW q Hq). exact (HI p q Hp Hq Hne).
Qed.

(** L'entrée de trap ne touche pas au mot 0 des contextes. *)
Lemma entry_W0Same npn p (regs : regsT) h ctxs :
  (p < npn)%nat -> length ctxs = (36 * npn)%nat -> W0Same npn ctxs (entry_ctxs p regs h ctxs).
Proof.
  intros Hp Hl j Hj. exact (nth_entry_ctxs_zero p regs h ctxs npn j Hp Hj Hl).
Qed.

(** La transition [ctxs_k] du noyau, après l'entrée de trap, non plus. *)
Lemma ctxs_k_W0Same npn p (regs : regsT) h ctxs ctxs' :
  (p < npn)%nat -> length ctxs = (36 * npn)%nat ->
  ctxs_k p (entry_ctxs p regs h ctxs) ctxs' -> W0Same npn ctxs ctxs'.
Proof.
  intros Hp Hl Hk j Hj.
  assert (Hlen : length (entry_ctxs p regs h ctxs) = (36 * npn)%nat)
    by (rewrite length_entry_ctxs by (rewrite Hl; lia); exact Hl).
  destruct (ctxs_k_unch _ _ _ Hk) as (_ & Hru).
  rewrite <- (nth_entry_ctxs_zero p regs h ctxs npn j Hp Hj Hl).
  apply Hru.
  - rewrite Hlen. lia.
  - rewrite Nat.mul_comm, Nat.mod_mul by lia. lia.
  - lia.
Qed.

(** L'image : 0x60, 0x9C et 0x7C0 donnent trois configurations distinctes. *)
Lemma ctxs_img_cfginj : CfgInj 3 ctxs_img.
Proof.
  intros p q Hp Hq Hne.
  destruct p as [ | [ | [ | p ] ] ]; try lia; destruct q as [ | [ | [ | q ] ] ]; try lia;
    first [ (exfalso; exact (Hne eq_refl))
          | (intros E; revert E; vm_compute; intros E; first [ discriminate E | lia ]) ].
Qed.

(** Sous [Dyn] et [CfgInj], un processus [p0 <> curp] a une configuration PMP différente de celle du processus courant,
    et c'est l'une des trois configurations du système. *)
Lemma Dyn_cfg_ne (P : Params) curp ctxs qs R m mc (h : HW) p0 :
  Dyn P curp ctxs qs R m mc h -> CfgInj (pr_npn P) ctxs -> (p0 < pr_npn P)%nat -> W2N curp <> p0 ->
  h_pmpcfg0 h <> cfg_of_snip (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0))) /\
  (cfg_of_snip (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0))) = cfgP0 \/
   cfg_of_snip (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0))) = cfgP1 \/
   cfg_of_snip (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0))) = cfgP2).
Proof.
  intros HD HI Hp0 Hne.
  destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbv [Dyn] in HD. cbn [pr_npn] in *.
  destruct HD as (Hl1 & Hl2 & Hcur & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HPD).
  destruct HPD as (HC & _ & Hcfg & _).
  split.
  - rewrite Hcfg. exact (HI (W2N curp) p0 Hcur Hp0 Hne).
  - exact (cfg_of_snip_ok _ (HC p0 Hp0)).
Qed.

Print Assumptions CfgInj_W0Same.
Print Assumptions ctxs_k_W0Same.
Print Assumptions ctxs_img_cfginj.
Print Assumptions Dyn_cfg_ne.
