(** * Chargements et rangements, premier lemme : [pmpCheck] en mode machine, entrées PMP désactivées

    Pour tout état dont les seize entrées de [pmpcfg_n] ont leur champ [A] à [OFF] (aucune entrée PMP active),
    [pmpCheck] en mode machine rend [None] (accès autorisé) et ne change pas l'état.  La boucle de seize tours de
    Sail est traitée par un lemme général : un corps de boucle qui rend la même valeur sans changer l'état ne change
    rien.  Reste, pour [LW]/[SW], la traduction d'adresse, la vérification PMA, l'accès à la RAM et le lien avec la
    mémoire de la spécification.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailBits Aizelin.Sail.SailJump.
Import Defs.
Local Open Scope Z_scope.

(** Une boucle dont chaque tour ne change pas l'état et rend la même valeur ne change rien. *)
Lemma runG_foreach_pure {E Vars} (body: Z -> Vars -> monad E Vars) (vars: Vars) (st: sstate) (to step: Z) :
  0 < step ->
  forall (n: nat) from, (forall i, from <= i <= to -> runG (body i vars) st = Some (vars, st)) ->
  runG (@foreach_ZM_up' E Vars from to step n vars body) st = Some (vars, st).
Proof.
  intros Hs n. induction n as [|n IH]; intros from Hb; cbn [foreach_ZM_up'].
  - destruct (Z.leb_spec from to); apply runG_ret.
  - destruct (Z.leb_spec from to) as [Hft|Hft]; [|apply runG_ret].
    rewrite runG_bind. rewrite (Hb from) by lia. cbv beta iota. apply IH. intros i Hi. apply Hb. lia.
Qed.

Lemma run_pmpMatchAddr_off addr width ent pa prev st :
  subrange_vec_dec ent 4 3 = (('b"00") : mword 2) ->
  run (pmpMatchAddr addr width ent pa prev) st = Some (PMP_NoMatch, st).
Proof.
  intros H. unfold pmpMatchAddr. destruct addr as [a]. cbv zeta. unfold _get_Pmpcfg_ent_A. rewrite H.
  assert (E: pmpAddrMatchType_encdec_backwards ('b"00" : mword 2) = OFF) by reflexivity. rewrite E. cbv iota. apply run_ret.
Qed.

Lemma run_pmpReadAddrReg n st : run (pmpReadAddrReg n) st = Some (vec_access_dec (st pmpaddr_n) n, st).
Proof. reflexivity. Qed.

Lemma runG_liftR_run {R A} (m: monad exception A) (st: sstate) a st' :
  run m st = Some (a, st') -> runG (liftR m : monadR R exception A) st = Some (a, st').
Proof. intros H. apply runG_liftR. rewrite <- run_runG. exact H. Qed.

Lemma run_pmpCheck_off addr width access (st: sstate) :
  (forall i, 0 <= i < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) i) 4 3 = (('b"00") : mword 2)) ->
  run (pmpCheck addr width access Machine) st = Some (None, st).
Proof.
  intros H. rewrite run_runG. unfold pmpCheck, catch_early_return. apply runG_try_catch.
  cbv zeta. change (sys_pmp_count =? 0) with false. cbv iota. unfold foreach_ZM_up, bind0.
  rewrite runG_bind.
  match goal with |- context [runG (@foreach_ZM_up' ?E ?V ?f ?t ?s ?n ?v ?b) ?st0] =>
    assert (L: runG (@foreach_ZM_up' E V f t s n v b) st0 = Some (v, st0)) end.
  { apply runG_foreach_pure; [lia|]. intros i Hi. unfold sys_pmp_count in Hi.
    assert (Hi2: 0 <= i < 16) by lia.
    rewrite runG_bind. destruct (i >? 0); cbv iota beta.
    - rewrite (@runG_liftR_run (option ExceptionType) _ (pmpReadAddrReg (i - 1)) st _ st (run_pmpReadAddrReg (i - 1) st)). cbv beta iota.
      rewrite runG_bind. rewrite (@runG_liftR_run (option ExceptionType) _ (read_reg pmpcfg_n) st (st pmpcfg_n) st eq_refl). cbv beta iota.
      rewrite runG_bind. rewrite (@runG_liftR_run (option ExceptionType) _ (pmpReadAddrReg i) st _ st (run_pmpReadAddrReg i st)). cbv beta iota.
      rewrite runG_bind. match goal with |- context [runG (liftR ?m) st] => rewrite (@runG_liftR_run (option ExceptionType) _ m st PMP_NoMatch st (run_pmpMatchAddr_off _ _ _ _ _ st (H i Hi2))) end. cbv beta iota.
      apply runG_retR.
    - rewrite runG_retR. cbv beta iota.
      rewrite runG_bind. rewrite (@runG_liftR_run (option ExceptionType) _ (read_reg pmpcfg_n) st (st pmpcfg_n) st eq_refl). cbv beta iota.
      rewrite runG_bind. rewrite (@runG_liftR_run (option ExceptionType) _ (pmpReadAddrReg i) st _ st (run_pmpReadAddrReg i st)). cbv beta iota.
      rewrite runG_bind. match goal with |- context [runG (liftR ?m) st] => rewrite (@runG_liftR_run (option ExceptionType) _ m st PMP_NoMatch st (run_pmpMatchAddr_off _ _ _ _ _ st (H i Hi2))) end. cbv beta iota.
      apply runG_retR. }
  rewrite L. cbv beta iota.
  assert (G: generic_eq Machine Machine = true) by reflexivity. rewrite G. cbv iota.
  apply runG_retR.
Qed.
