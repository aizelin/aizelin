#!/usr/bin/env python3
"""T14 lot 4 ter : engendre proofs/kernel/KSafeN.v, les jumeaux comptés de KRTEmbedQ.leaf_safe_Q et de
KChain9.ksafeGW_of_dom / ksafeGW_img (conclusion runsToN RTstep ... au lieu de RT ...), à partir de KCycleN
(trap_cycle_RT_QN).  Aucun fichier existant n'est modifié.  Usage : python3 scripts/mk-leafn.py (racine du dépôt)"""
import re

q = open('proofs/kernel/KRTEmbedQ.v', encoding='utf8').read()
c9 = open('proofs/kernel/KChain9.v', encoding='utf8').read()
cy = open('proofs/kernel/KCycleN.v', encoding='utf8').read()
head = cy[cy.index('Require Import Coq.Lists.List.'):cy.index('Section CycleN.')]
head = head.replace('Require Import KRTEmbed KRTEmbedQ.', 'Require Import KRTEmbed KRTEmbedQ.\nRequire Import KUCon KUConImg KChain9 KSafeImg KImageLayout KImageStat KImageBoot KImageEx.\nRequire Import processor.KernelUSysR KHwInv KHwOut KOut KLive KImageHex2 KBound KBoundSys KBoundDischarge KCycleN KRTEmbedQN2 KKernelCost processor.KernelHwSim.')
assert 'KBoundDischarge' in head


def block(src, start, end_marker):
    i = src.index(start)
    j = src.index(end_marker, i) + len(end_marker)
    return src[i:j]


def once(t, old, new):
    assert t.count(old) == 1, (old, t.count(old))
    return t.replace(old, new)


leaf = block(q, '  Lemma leaf_safe_Q :', '\n  Qed.\n')
leaf = once(leaf, 'Lemma leaf_safe_Q :', 'Lemma leaf_safe_QN (KB : nat -> nat) (KE : KernelExitQN_spec KB) :')
leaf = once(leaf, '      RT t Q.\n  Proof.', '      runsToN RTstep (42 + (10 + KB capn))%nat t Q.\n  Proof.')
leaf = once(leaf, 'refine (trap_cycle_RT_Q p_funcs', 'refine (trap_cycle_RT_QN KB KE p_funcs')

of_dom = block(c9, '  Lemma ksafeGWA_of_dom (P : Params)', '\n  Qed.\n')
of_dom = once(of_dom, 'Lemma ksafeGWA_of_dom (P : Params)', 'Lemma ksafeGWAN_of_dom (KB : nat -> nat) (KE : KernelExitQN_spec KB) (P : Params)')
of_dom = once(of_dom, '    KSafeGWA P.\n  Proof.', '    KSafeGWAN P (42 + (10 + KB (pr_capn P)))%nat.\n  Proof.')
of_dom = once(of_dom, 'refine (leaf_safe_Q pf', 'refine (leaf_safe_QN KB KE pf')

fin = '''
Theorem ksafeGWAN_img (KB : nat -> nat) (KE : KernelExitQN_spec KB) : KSafeGWAN imgP (42 + (10 + KB (pr_capn imgP)))%nat.
Proof.
  refine (ksafeGWAN_of_dom KB KE imgP (stat2_img E_pcode_ex) _).
  intros curp ctxs qs Hl Hlq Hq.
  exact (Fk_dom_img curp ctxs qs Hl Hlq Hq).
Qed.

Theorem ksafeGWN_img (KB : nat -> nat) (KE : KernelExitQN_spec KB) : KSafeGWN imgP (42 + (10 + KB (pr_capn imgP)))%nat.
Proof.
  intros curp ctxs qs R m0 mc0 h0 sl lg t HD Hpmp Hctx HPC HTS HTA.
  eapply runsToN_weaken; [exact (ksafeGWAN_img KB KE curp ctxs qs R m0 mc0 h0 sl lg t HD Hpmp Hctx HPC HTS HTA)|].
  intros s (Hl & HN). exact (conj Hl (nextwa_w _ _ _ _ _ _ HN)).
Qed.

(** Le noyau compilé (lot 3a) suivi de la sortie (lot 3c) : [kernel_exit_RT_QN]. *)
Definition KB_img : nat -> nat := fun capn => (Z.to_nat (KERNEL_COST_B capn) + 54)%nat.

Definition Bk_img : nat := (42 + (10 + KB_img (pr_capn imgP)))%nat.

Theorem ksafeGWN_img_final : KSafeGWN imgP Bk_img.
Proof. exact (ksafeGWN_img KB_img kernel_exit_RT_QN). Qed.

Local Open Scope nat_scope.

(** DÉPASSÉ par [output_char_steps_img] (en pas) et [output_char_cycles_simR] (en cycles) : le conjoint sur [ret] abstrait se
    lit comme une borne matérielle sans en être une.  Conservé pour mémoire.  L'énoncé final : plus d'hypothèse sur le cycle du noyau ; reste la propriété des 9 cycles (SymbiYosys) et le lien
    « un retrait du Verilog = un pas de la spécification ». *)
Theorem output_char_cycles_img (ret : nat -> Prop) :
  (forall i, exists j, i <= j /\ j <= i + 8 /\ ret j) ->
  forall k s, GoodO k s ->
    runsToN XS (12 * (17 + Bk_img)) s (GoodO (S k)) /\\
    forall c, exists d, Retire ret c (12 * (17 + Bk_img)) d /\ d <= c + 9 * (12 * (17 + Bk_img)).
Proof.
  intros Hgap k s Hg. exact (output_char_cycles_final Bk_img ret ksafeGWN_img_final Hgap k s Hg).
Qed.

(** L'énoncé « en pas », sans aucune hypothèse matérielle : un théorème sur la machine de spécification seule. *)
Theorem output_char_steps_img : forall k s, GoodO k s -> runsToN XS (12 * (17 + Bk_img)) s (GoodO (S k)).
Proof.
  intros k s Hg. exact (goodO_reach_cnt Bk_img (kernelbound_of_ksafe Hled_img Bk_img ksafeGWN_img_final) k s Hg).
Qed.

(** Le dernier maillon rendu explicite : si l'exécution matérielle se projette sur la spécification par cycles
    ([HwSim XS exec ret], lot 5.1) et fait un pas toutes les 9 cycles, un caractère de plus est écrit avant
    [c + 9 · 12 (17 + Bk_img)] cycles
    (sur l'image sans interruptions, compilé : 9 · 37 440 = 336 960 ; non compilé sur l'image actuelle). *)
Theorem output_char_cycles_sim (exec : nat -> MPrivMachine) (ret : nat -> bool) :
  HwSim XS exec ret ->
  (forall i, exists j, i <= j /\ j <= i + 8 /\ ret j = true) ->
  forall k c, GoodO k (exec c) ->
    exists d, c <= d /\ d <= c + 9 * (12 * (17 + Bk_img)) /\ GoodO (S k) (exec d).
Proof.
  intros Hs Hgap k c Hg.
  exact (cycles_bound XS exec ret (GoodO (S k)) Hs Hgap _ c (output_char_steps_img k _ Hg)).
Qed.

(** Forme relationnelle (celle que fournit la correction de T-priv, [pkstep1_sound]) : [R c s] = « l'état de la
    spécification [s] représente le matériel au cycle [c] ». *)
Theorem output_char_cycles_simR (R : nat -> MPrivMachine -> Prop) (ret : nat -> bool) :
  HwSimR XS R ret ->
  (forall i, exists j, i <= j /\ j <= i + 8 /\ ret j = true) ->
  forall k c s, R c s -> GoodO k s ->
    exists d s', c <= d /\ d <= c + 9 * (12 * (17 + Bk_img)) /\ R d s' /\ GoodO (S k) s'.
Proof.
  intros Hs Hgap k c s HR Hg.
  exact (cycles_bound_R XS R ret (GoodO (S k)) Hs Hgap _ c s HR (output_char_steps_img k _ Hg)).
Qed.

Eval vm_compute in Bk_img.
'''
hdr = '''(** * T14 lot 4 ter : [KSafeGWN] (engendré par scripts/mk-leafn.py à partir de KRTEmbedQ.v et KChain9.v).

    [leaf_safe_QN], [ksafeGWN_of_dom], [ksafeGWN_img] : jumeaux comptés de [leaf_safe_Q], [ksafeGW_of_dom], [ksafeGW_img],
    à l'interface [KCycleN.KernelExitQN_spec KB] près (le noyau compilé suivi de la sortie, lots 3a et 3c). *)

'''
gwan = '''  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapSite := (@site UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).

  Definition KSafeGWAN (P : Params) (b : nat) : Prop :=
    forall curp ctxs qs R m0 mc0 h0 sl lg t,
      Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAll (pr_npn P) ctxs ->
      PC (Kset_of P curp ctxs qs) (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
      TrapState h0 sl t -> TrapAny lg h0 t -> runsToN RTstep b t (fun s => logOf s = lg /\\ NextWA P curp ctxs qs t s).

'''
body = ('Section LeafN.\n' + gwan + '  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.\n\n' + leaf + '\n' + of_dom + 'End LeafN.\n' + fin)
open('proofs/kernel/KSafeN.v', 'w', encoding='utf8', newline='\n').write(hdr + head + body)
