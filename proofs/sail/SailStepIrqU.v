(** * Pont « aucune interruption » en mode Utilisateur

    [SailStepIrq.try_pre_suite] ne suppose rien du privilège : [Hmip] et [Hirq] valent pour le mode Utilisateur comme pour le mode Machine.  Ce fichier donne la condition en mode Utilisateur.

    En mode Utilisateur les interruptions de niveau M sont TOUJOURS ouvertes : dans [getPendingSet], [mIE] vaut [generic_neq priv Machine], donc vrai, sans regarder [mstatus.MIE] ; [sIE] est vrai aussi
    (privilège [User]).  Une interruption est donc prise dès que [(read_mip IncludePlatformInterrupts) & mie] est non nul sur un bit que [findPendingInterrupt] reconnaît (MEI, MSI, MTI, SEI, SSI, STI...).
    La condition exacte de [Hirq] en mode Utilisateur est donc : aucun bit reconnu de [read_mip & mie] n'est à 1 ; [mstatus] n'intervient pas.  Elle est impliquée par [mie = 0]
    ([no_irq_U_mie0], quel que soit l'état des lignes d'interruption de la plateforme et de [mip]).  Au reset [mie] est nul, mais un programme qui écrit [mie] (CSR 0x304, en mode Machine) et
    laisse [mip] non nul perd [Hirq] dès le retour en mode Utilisateur : le pas de [try_step] est alors [handle_interrupt] (non transcrit).

    Axiomes : ceux de [SailStepIrq]. *)

Set Default Timeout 600.
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Utility.Monads.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailMret Aizelin.Sail.SailTrap Aizelin.Sail.SailStepA Aizelin.Sail.SailStepIrq.
Import Defs.
Local Open Scope Z_scope.

Lemma uint_zeros32 : uint (zeros' 32 : mword 32) = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma and_vec_zeros_r (x: mword 32) : and_vec x (zeros' 32) = zeros' 32.
Proof. apply mw_ext. rewrite uint_and_vec, uint_zeros32. apply Z.land_0_r. Qed.

Lemma and_vec_zeros_l (x: mword 32) : and_vec (zeros' 32) x = zeros' 32.
Proof. apply mw_ext. rewrite uint_and_vec, uint_zeros32. apply Z.land_0_l. Qed.

Lemma neq_vec_zeros : neq_vec (zeros' 32 : mword 32) (zeros' 32) = false.
Proof. vm_compute. reflexivity. Qed.

Ltac rrU := repeat first [ rewrite run_bind | rewrite run_retm | rewrite run_ret | rewrite run_rd | rewrite run_rd32 | rewrite run_rd64 | rewrite run_rd64'
                         | rewrite run_rd_sig_meip | rewrite run_rd_sig_seip | rewrite run_rd_sig_ssip | rewrite run_rd_sig_hgeip | rewrite run_ret_bind ]; cbv beta iota.
Ltac ggU := repeat match goal with
    | |- context [generic_eq ?a ?b] => let e := eval cbv in (generic_eq a b) in change (generic_eq a b) with e
    | |- context [generic_neq ?a ?b] => let e := eval cbv in (generic_neq a b) in change (generic_neq a b) with e end; cbv beta iota.
Ltac rr2U := unfold or_boolM, and_boolM; rrU; ggU; rrU.

Lemma no_irq_U_mie0 (st: sstate) (v: Arch.reg_type minstret_increment) :
  st cur_privilege = User -> st mie = zeros' 32 ->
  run (dispatchInterrupt (st cur_privilege)) (supd st minstret_increment v) = Some (None, supd st minstret_increment v).
Proof.
  intros Hc Hmie. rewrite Hc.
  set (st1 := supd st minstret_increment v).
  assert (Hm1: st1 mie = zeros' 32) by (unfold st1; rewrite supd_other by discriminate; exact Hmie).
  unfold dispatchInterrupt, getPendingSet, read_mip, external_interrupts_pending, sig_external_interrupts_pending, supervisor_software_interrupt_pending, sig_supervisor_software_interrupt_pending, supported_interrupts_mask.
  rewrite ?ce_S_false, ?ce_Sscofpmf_false, ?ce_H_false.
  rrU. destruct plat_have_sig; rr2U; rr2U.
  all: rewrite ?Hm1; rewrite ?and_vec_zeros_r, ?and_vec_zeros_l, ?neq_vec_zeros; cbv beta iota delta [andb orb]; reflexivity.
Qed.
