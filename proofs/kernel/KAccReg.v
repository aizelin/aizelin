(** * Interruptions, phase 2, lot L4 : la région accessible d un processus ne rencontre pas la pile d un autre.

    [acc_region] : tout octet accessible en mode U ([KernelUserNI.Acc]) est dans une région TOR de la PMP, qui
    porte une permission.  [acc_own_disj] : avec les trois configurations par processus ([cfgP0], [cfgP1], [cfgP2] et
    leurs registres d adresse, [PmpC]), un octet accessible d un processus n est pas dans la pile ([OwnSt]) d un autre.
    Sert à conserver la mémoire du processus interrompu pendant les phases des autres. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KUCon.
Require Import processor.PrivPlatform processor.CsrSpec processor.PmpSpec processor.KernelConf processor.KernelUserNI
  processor.KernelUProd processor.KernelPmpProc processor.KernelUSysR.
Require Import riscv.Platform.FE310ExtSpec.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).

Lemma arith_acc (au xu l h n : Z) :
  0 <= au < 4294967296 -> 0 <= xu < 4294967296 -> (n = 1 \/ n = 2 \/ n = 4) ->
  (xu - au) mod 4294967296 < n -> l <= au / 4 -> (au + n - 1) / 4 < h -> 4 * h <= 4294967296 ->
  4 * l <= xu /\ xu < 4 * h.
Proof.
  intros Ha Hx Hn Hin Hl Hh Hh4.
  destruct Hn as [-> | [-> | ->]]; Z.div_mod_to_equations; lia.
Qed.

(** Tout octet accessible est dans une région TOR de la PMP, qui porte une permission (pour un type d accès). *)
Lemma acc_region (cs : PrivRegs) (x : word) : Acc cs x ->
  exists i l h (at_ : AccessType), (i <= 3)%nat /\
    region (r_pmpcfg0 cs) (r_pmpaddr0 cs) (r_pmpaddr1 cs) (r_pmpaddr2 cs) (r_pmpaddr3 cs) i = Some (l, h) /\
    perm (pmp_cfg (r_pmpcfg0 cs) i) at_ = true /\
    (4 * h <= 4294967296 -> 4 * l <= Zmod.unsigned x /\ Zmod.unsigned x < 4 * h).
Proof.
  intros (at_ & a & n & Hn & Hok & Hin).
  unfold pmp_okR in Hok.
  destruct (pmp_ok_user_sound _ _ _ _ _ _ _ _ Hok) as (i & l & h & Hi & Hreg & Hlo & Hhi & Hperm).
  exists i, l, h, at_. refine (conj Hi (conj Hreg (conj Hperm _))).
  intros H4. unfold inwin in Hin.
  pose proof (bits.unsigned_range a ltac:(lia)) as Ra.
  pose proof (bits.unsigned_range x ltac:(lia)) as Rx.
  rewrite Zmod.unsigned_sub in Hin.
  unfold regToZ_unsigned in Hlo, Hhi.
  change (2 ^ 32) with 4294967296 in Ra, Rx, Hin.
  refine (arith_acc (Zmod.unsigned a) (Zmod.unsigned x) l h (Z.of_nat n) Ra Rx _ Hin Hlo Hhi H4).
  destruct Hn as [-> | [-> | ->]]; cbn; lia.
Qed.

Lemma cfgP_ne01 : cfgP0 <> cfgP1.
Proof. vm_compute. discriminate. Qed.

(** La région accessible d un processus (configuration [c], registres d adresse de [c]) ne contient pas la pile
    d un autre processus (configuration [c' <> c]). *)
Lemma acc_own_disj (h : HW) c c' (x : word) :
  PmpC c h -> (c = cfgP0 \/ c = cfgP1 \/ c = cfgP2) -> OwnSt c' x -> c' <> c -> Acc (of_hw h) x -> False.
Proof.
  intros (Hc & A0 & A1 & A2 & A3) Hcc Hown Hne Hacc.
  destruct (acc_region _ x Hacc) as (i & l & hh & at_ & Hi & Hreg & Hperm & Hbox).
  cbv [of_hw r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3] in Hreg, Hperm.
  rewrite Hc in A0, A1, A2, A3.
  rewrite A0, A1, A2, A3, Hc in Hreg. rewrite Hc in Hperm.
  unfold OwnSt in Hown.
  assert (Hi4 : i = 0%nat \/ i = 1%nat \/ i = 2%nat \/ i = 3%nat) by lia.
  clear Hc A0 A1 A2 A3 Hacc Hi.
  destruct Hcc as [E | [E | E]]; subst c;
  destruct Hown as [(E' & Hr) | (E' & Hr)]; subst c';
  try (exact (Hne eq_refl));
  destruct Hi4 as [-> | [-> | [-> | ->]]]; destruct at_;
  vm_compute in Hreg, Hperm;
  try discriminate Hreg; try discriminate Hperm;
  inversion Hreg; subst;
  specialize (Hbox ltac:(lia));
  lia.
Qed.

Print Assumptions acc_own_disj.
