(** * [pmpCheck] pour la configuration du système : entrées 1 et 3 en TOR, entrées 0 et 2 à OFF

    Un seul énoncé pour les deux régions de processus : [pmpCheck_tor13_allow] accepte un accès (rendu [None], état inchangé)
    dans l'un des deux cas
    - l'accès est dans l'intervalle de l'entrée 1 (et son bit R / W vaut 1) ;
    - l'accès est hors de l'intervalle de l'entrée 1 et dans celui de l'entrée 3 (et le bit R / W de l'entrée 3 vaut 1).
    Hypothèses : entrées 0 et 2 à A = OFF, entrées 1 et 3 à A = TOR ; les entrées 4 à 15 sont quelconques ; privilège quelconque
    (donc U).  Les « bits R / W » sont donnés par [run (pmpCheckRWX cfg access) st = Some (true, st)], que
    [SailMemPmpTorC.run_pmpCheckRWX_load / store] ramène à un bit de configuration.

    Portée : ses prémisses (entrées 0 et 2 à OFF) ne valent pas pour le consommateur (entrée 0 en TOR, voir [SailPmpSys2]) et
    aucun énoncé d'équivalence ne l'utilise : les équivalences en mode U passent par [SailPmpRel2.pmpCheck_user_of_pmp_ok].

    [pmpCheck_tor_skip] : une entrée TOR dont l'intervalle ne contient pas l'accès est sans effet ([pmp_body] rend [tt]).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailBits Aizelin.Sail.SailJump
  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPmpX Aizelin.Sail.SailMemPmpTor Aizelin.Sail.SailMemPmpTorM Aizelin.Sail.SailMemPmpTorC.
Import Defs.
Local Open Scope Z_scope.

Lemma pmpCheck_tor_skip a width access priv (st: sstate) i :
  subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"01") : mword 2) ->
  pmp_tor_match (uint a) (uint (to_bits 32 width)) (vec_access_dec (st pmpaddr_n) i) (pmp_prev st i) = PMP_NoMatch ->
  runX (pmp_body (Physaddr a) (to_bits 32 width) access priv i) st = Some (inr tt, st).
Proof.
  intros Htor Hm. apply runX_pmp_body_nomatch.
  rewrite (run_pmpMatchAddr_tor a (to_bits 32 width) _ _ _ st Htor), Hm. reflexivity.
Qed.

Lemma pmpCheck_tor13_allow a width access priv (st: sstate) f :
  subrange_vec_dec (vec_access_dec (st pmpcfg_n) 0) 4 3 = (('b"00") : mword 2) ->
  subrange_vec_dec (vec_access_dec (st pmpcfg_n) 1) 4 3 = (('b"01") : mword 2) ->
  subrange_vec_dec (vec_access_dec (st pmpcfg_n) 2) 4 3 = (('b"00") : mword 2) ->
  subrange_vec_dec (vec_access_dec (st pmpcfg_n) 3) 4 3 = (('b"01") : mword 2) ->
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  ( ( pmp_tor_match (uint a) (uint (to_bits 32 width)) (vec_access_dec (st pmpaddr_n) 1) (pmp_prev st 1) = PMP_Match /\
      run (pmpCheckRWX (vec_access_dec (st pmpcfg_n) 1) access) st = Some (true, st) )
  \/ ( pmp_tor_match (uint a) (uint (to_bits 32 width)) (vec_access_dec (st pmpaddr_n) 1) (pmp_prev st 1) = PMP_NoMatch /\
       pmp_tor_match (uint a) (uint (to_bits 32 width)) (vec_access_dec (st pmpaddr_n) 3) (pmp_prev st 3) = PMP_Match /\
       run (pmpCheckRWX (vec_access_dec (st pmpcfg_n) 3) access) st = Some (true, st) ) ) ->
  run (pmpCheck (Physaddr a) width access priv) st = Some (None, st).
Proof.
  intros H0 H1 H2 H3 Hf [[Hm Hr] | [Hn [Hm Hr]]].
  - apply (pmpCheck_tor_allow a width access priv st 1 f); [lia| | exact H1 | exact Hm | exact Hr | exact Hf].
    intros i Hi. assert (i = 0) by lia. subst. exact H0.
  - apply (pmpCheck_first (Physaddr a) width access priv st 3 None); [lia| |].
    + intros i Hi. assert (i = 0 \/ i = 1 \/ i = 2) as [E|[E|E]] by lia; subst i.
      * apply runX_pmp_body_nomatch. apply run_pmpMatchAddr_off. exact H0.
      * apply pmpCheck_tor_skip; assumption.
      * apply runX_pmp_body_nomatch. apply run_pmpMatchAddr_off. exact H2.
    + pose proof (runX_pmp_body_match (Physaddr a) (to_bits 32 width) access priv 3 st f true
        (eq_trans (run_pmpMatchAddr_tor a (to_bits 32 width) _ _ _ st H3) (f_equal (fun m => Some (m, st)) Hm)) Hr Hf) as E.
      cbn [orb] in E. exact E.
Qed.
