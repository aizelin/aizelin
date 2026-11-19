(** * [pmpMatchAddr] pour une entrée TOR (A = 01) : le résultat est un terme pur

    [run_pmpMatchAddr_tor] : si le champ A de la configuration vaut [01], [pmpMatchAddr] ne lit aucun registre, ne fait
    aucune assertion et rend [pmp_tor_match] : [PMP_NoMatch] si l'adresse précédente (alignée sur le grain) est au moins
    égale à l'adresse de l'entrée, sinon [pmpRangeMatch] sur [4 * précédente .. 4 * entrée] octets.
    [pmp_tor_match_match] : l'accès entier dans cet intervalle donne [PMP_Match] ;
    [pmp_tor_match_no] : l'accès entièrement hors de l'intervalle donne [PMP_NoMatch].
    Le grain du modèle est [sys_pmp_grain] = 0.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailBits Aizelin.Sail.SailJump
  Aizelin.Sail.SailMemPmp.
Import Defs.
Local Open Scope Z_scope.

Definition pmp_tor_match (addr width: Z) (pa prev: mword 32) : pmpAddrMatch :=
  let pa' := pmpTORBound pa sys_pmp_grain in
  let prev' := pmpTORBound prev sys_pmp_grain in
  if zopz0zKzJ_u prev' pa' then PMP_NoMatch
  else pmpRangeMatch (uint prev' * 4) (uint pa' * 4) addr width.

Lemma run_pmpMatchAddr_tor a width ent pa prev st :
  subrange_vec_dec ent 4 3 = (('b"01") : mword 2) ->
  run (pmpMatchAddr (Physaddr a) width ent pa prev) st = Some (pmp_tor_match (uint a) (uint width) pa prev, st).
Proof.
  intros H. unfold pmpMatchAddr. cbv zeta. unfold _get_Pmpcfg_ent_A. rewrite H.
  assert (E: pmpAddrMatchType_encdec_backwards ('b"01" : mword 2) = TOR) by reflexivity. rewrite E. cbv iota.
  unfold pmp_tor_match. apply run_ret.
Qed.

Lemma pmp_tor_match_match addr width pa prev :
  uint (pmpTORBound prev sys_pmp_grain) < uint (pmpTORBound pa sys_pmp_grain) ->
  uint (pmpTORBound prev sys_pmp_grain) * 4 <= addr ->
  0 < width ->
  addr + width <= uint (pmpTORBound pa sys_pmp_grain) * 4 ->
  pmp_tor_match addr width pa prev = PMP_Match.
Proof.
  intros H1 H2 H3 H4. unfold pmp_tor_match, zopz0zKzJ_u, pmpRangeMatch.
  destruct (Z.geb_spec (uint (pmpTORBound prev sys_pmp_grain)) (uint (pmpTORBound pa sys_pmp_grain))); [lia|].
  destruct (Z.leb_spec (addr + width) (uint (pmpTORBound prev sys_pmp_grain) * 4)); [lia|].
  destruct (Z.leb_spec (uint (pmpTORBound pa sys_pmp_grain) * 4) addr); [lia|].
  cbn iota. destruct (Z.leb_spec (uint (pmpTORBound prev sys_pmp_grain) * 4) addr); [|lia].
  destruct (Z.leb_spec (addr + width) (uint (pmpTORBound pa sys_pmp_grain) * 4)); [reflexivity|lia].
Qed.

Lemma pmp_tor_match_no addr width pa prev :
  addr + width <= uint (pmpTORBound prev sys_pmp_grain) * 4 \/ uint (pmpTORBound pa sys_pmp_grain) * 4 <= addr ->
  pmp_tor_match addr width pa prev = PMP_NoMatch.
Proof.
  intros H. unfold pmp_tor_match, zopz0zKzJ_u, pmpRangeMatch.
  destruct (Z.geb_spec (uint (pmpTORBound prev sys_pmp_grain)) (uint (pmpTORBound pa sys_pmp_grain))); [reflexivity|].
  destruct H as [H|H].
  - destruct (Z.leb_spec (addr + width) (uint (pmpTORBound prev sys_pmp_grain) * 4)); [reflexivity|lia].
  - destruct (Z.leb_spec (addr + width) (uint (pmpTORBound prev sys_pmp_grain) * 4)); [reflexivity|].
    destruct (Z.leb_spec (uint (pmpTORBound pa sys_pmp_grain) * 4) addr); [reflexivity|lia].
Qed.
