#!/usr/bin/env python3
"""T14 lot 5.3 : engendre proofs/kernel/KHwCycles.v, l'assemblage final : une trace de p4mm, simulée par la spécification
(KamiHwSim.p4mm_hwsimR), avec un cycle d'horloge par pas (cyc) et un retrait au moins toutes les 9 cycles (Hgap_K), écrit
un caractère de plus en au plus 9 * 12 480 cycles à partir d'un bon état.  Usage : python3 scripts/mk-hwcycles.py (racine)"""
k = open('proofs/kernel/KHwSimN.v', encoding='utf8').read()
i = k.index('Require Import Coq.Lists.List Coq.micromega.Lia.')
j = k.index('Open Scope Z_scope.\nLocal Open Scope list_scope.\n\nExisting Instance')
head = k[i:j].replace('Require Import processor.KernelCount.\n',
                      'Require Import processor.KernelCount processor.KernelHwSim.\nRequire processor.KamiHwSim.\n'
                      'Require Import KSafeN KHwSimN KBoundDischarge KBoundSys KImageHex2.\n')
assert 'KSafeN' in head
src = open('proofs/kernel/KHwOut.v', encoding='utf8').read()
a = src.index('Lemma shadowO_step')
b = src.index('Qed.\n', a) + 5
sh = src[a:b]
old_stmt = ('Lemma shadowO_step (s0 : MPrivMachine) :\n  SysInvO s0 -> Unch img_mem xs_img2 s0 -> IrqOff s0 ->\n'
            '  sat_step (run1 RV32IM : M unit) s0 (fun t => SysInvO t /\\ Unch img_mem xs_img2 t /\\ IrqOff t).')
assert old_stmt in sh
inv = sh.replace(old_stmt, 'Lemma xs_step_inv (s0 : MPrivMachine) (mid : MPrivMachine -> Prop) :\n  XS s0 mid -> Unch img_mem xs_img2 s0 -> IrqOff s0 ->\n'
                 '  sat_step (run1 RV32IM : M unit) s0 (fun t => mid t /\\ Unch img_mem xs_img2 t /\\ IrqOff t).')
old_intro = 'intros HS HU HI.\n  pose proof (sysinvO_step s0 HS) as H1. unfold XS, sat_step in H1.'
assert old_intro in inv
inv = inv.replace(old_intro, 'intros H1 HU HI. unfold XS, sat_step in H1.')

body = r'''
Open Scope Z_scope.
Local Open Scope list_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

''' + inv + r'''

(** Une borne en pas [XS] depuis un état qui vérifie [Unch] et [IrqOff] les conserve jusqu'à la postcondition. *)
Lemma runsToN_inv n s Q : runsToN XS n s Q -> Unch img_mem xs_img2 s -> IrqOff s ->
  runsToN XS n s (fun u => Q u /\ Unch img_mem xs_img2 u /\ IrqOff u).
Proof.
  intros H. induction H as [n s Q HQ | n s Q mid Hstep Hmid IH]; intros HU HI.
  - apply rtnDone. exact (conj HQ (conj HU HI)).
  - refine (rtnStep _ _ _ _ (fun t => mid t /\ Unch img_mem xs_img2 t /\ IrqOff t) (xs_step_inv s mid Hstep HU HI) _).
    intros s' (Hm & HU' & HI'). exact (IH s' Hm HU' HI').
Qed.

Local Open Scope nat_scope.

Section Final.
  Variables (os us : nat -> RegsT) (ls : nat -> LabelT) (cyc : nat -> nat).
  Local Notation P4 := (KamiRiscv.p4mm 12 15 Hi1 Hi2 img_vec).
  Hypothesis Hloaded : KamiHwSim.LoadedStable 12 15 Hi1 Hi2 img_vec.
  Hypotheses (Hstep : forall i, Step P4 (os i) (us i) (ls i))
             (Hnext : forall i, os (S i) = FMap.M.union (us i) (os i))
             (Hre0 : Kami.Semantics.reachable (os 0) P4)
             (Hcyc_mono : forall i j, i <= j -> cyc i <= cyc j)
             (Hgap_K : forall c, exists j, c <= cyc j /\ cyc j <= c + 8 /\ KamiHwSim.retb (ls j) = true).

  (** Depuis un état [os i] relié à une machine [s] au-dessus d'une machine ombre [s0] bonne ([GoodO k s0]), le
      processeur écrit un caractère de plus avant le cycle [time i + 9 · 12 480] : l'état [os d] est relié à une
      machine au-dessus d'une machine ombre [GoodO (S k)]. *)
  Theorem hw_char_cycles i s s0 k :
    KamiHwSim.RR 12 15 Hi1 Hi2 img_vec os i s -> XLeM s0 s -> GoodO k s0 ->
    Unch img_mem xs_img2 s0 -> IrqOff s0 ->
    exists d s', i <= d /\ KamiHwSim.time cyc d <= KamiHwSim.time cyc i + 9 * (4 * (17 + Bk_img)) /\
      KamiHwSim.RR 12 15 Hi1 Hi2 img_vec os d s' /\
      exists u0, XLeM u0 s' /\ GoodO (S k) u0 /\ Unch img_mem xs_img2 u0 /\ IrqOff u0.
  Proof.
    intros HR Hl Hg HU HI.
    pose proof (runsToN_inv _ _ _ (output_char_steps_img k s0 Hg) HU HI) as Hxs.
    pose proof (liveI_evN _ _ _ Hxs s Hl HU HI) as Hps.
    destruct (KamiHwSim.p4mm_cycles_bound 12 15 Hi1 Hi2 Hm1 Hm2 Hm3 img_vec KCompile.localsL32_ok KCompile.mem32_ok
                Hloaded os us ls Hstep Hnext cyc Hcyc_mono Hgap_K _ _ i s HR Hps)
      as (d & s' & H1 & H2 & H3 & u0 & Hl' & (Hg' & HU' & HI')).
    exact (ex_intro _ d (ex_intro _ s' (conj H1 (conj H2 (conj H3 (ex_intro _ u0 (conj Hl' (conj Hg' (conj HU' HI'))))))))).
  Qed.
End Final.
'''
hdr = '''(** * T14 lot 5.3 : assemblage final, une trace de [p4mm] écrit un caractère de plus en au plus [9 · 12 480] cycles.

    [hw_char_cycles] : voir le commentaire du théorème.  Hypothèses : [Hloaded] (« chargé reste chargé », lot 5.2, non
    démontrée), [Hgap_K] (la propriété matérielle des 9 cycles alignée sur les règles retirantes de Kami : SymbiYosys sur
    le Verilog, à aligner sur [f_retire], docs/t14-borne-cycles.md §7), [cyc] (le cycle d'horloge de chaque pas de Kami :
    T3) et le fait que la trace est une exécution de [p4mm] (le matériel, T3/T6). *)

'''
open('proofs/kernel/KHwCycles.v', 'w', encoding='utf8', newline='\n').write(hdr + head + body)
