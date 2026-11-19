(** * [pmpCheck] accepte l'accès quand la première entrée appariée est une entrée TOR qui l'autorise

    [pmpCheck_tor_allow] : pour tout privilège [priv] (donc aussi U), si les entrées d'indice < k ont A = OFF, si l'entrée k
    a A = TOR, si l'intervalle de l'entrée k contient l'accès ([pmp_tor_match = PMP_Match], voir [SailMemPmpTorM.v]) et si son
    bit R (chargement) ou W (rangement) est à 1 ([pmpCheckRWX] rend [true]), alors [pmpCheck] rend [None] (accès permis) sans
    changer l'état.  Les entrées d'indice > k ne sont pas lues : elles sont quelconques.
    [run_pmpCheckRWX_load] / [run_pmpCheckRWX_store] : [pmpCheckRWX] sur [Load Data] / [Store Data] lit le bit R / W.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailBits Aizelin.Sail.SailJump
  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPmpX Aizelin.Sail.SailMemPmpTor Aizelin.Sail.SailMemPmpTorM.
Import Defs.
Local Open Scope Z_scope.

Lemma run_pmpCheckRWX_load ent st :
  run (pmpCheckRWX ent (Load Data)) st = Some (eq_vec (_get_Pmpcfg_ent_R ent) (('b"1") : mword 1), st).
Proof. reflexivity. Qed.

Lemma run_pmpCheckRWX_store ent st :
  run (pmpCheckRWX ent (Store Data)) st = Some (eq_vec (_get_Pmpcfg_ent_W ent) (('b"1") : mword 1), st).
Proof. reflexivity. Qed.

Lemma pmpCheck_tor_allow a width access priv (st: sstate) k f :
  0 <= k < 16 ->
  (forall i, 0 <= i < k -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  subrange_vec_dec (vec_access_dec (st pmpcfg_n) k) 4 3 = (('b"01") : mword 2) ->
  pmp_tor_match (uint a) (uint (to_bits 32 width)) (vec_access_dec (st pmpaddr_n) k) (pmp_prev st k) = PMP_Match ->
  run (pmpCheckRWX (vec_access_dec (st pmpcfg_n) k) access) st = Some (true, st) ->
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  run (pmpCheck (Physaddr a) width access priv) st = Some (None, st).
Proof.
  intros Hk Hoff Htor Hm Hr Hf.
  apply (pmpCheck_first (Physaddr a) width access priv st k None Hk).
  - intros i Hi. apply runX_pmp_body_nomatch. apply run_pmpMatchAddr_off. apply Hoff. exact Hi.
  - pose proof (runX_pmp_body_match (Physaddr a) (to_bits 32 width) access priv k st f true
      (eq_trans (run_pmpMatchAddr_tor a (to_bits 32 width) _ _ _ st Htor) (f_equal (fun m => Some (m, st)) Hm)) Hr Hf) as E.
    cbn [orb] in E. exact E.
Qed.
