(** * La PMP de la spécification refuse un accès en mode U ⇒ [pmpCheck] de Sail le refuse

    Réciproque de [SailPmpRel2.pmpCheck_user_of_pmp_ok].  En plus de [pmp_csr_rel] (entrées 0 à 3), le refus par défaut (aucune
    entrée n'apparie) exige que les entrées 4 à 15 de Sail soient éteintes : [pmp_hi_off] (champ A à 00).  Le modèle ignore les
    écritures dans ces entrées ([sys_pmp_usable_count] = 4), donc elles gardent la valeur de reset.

    [pmpCheck_user_deny] : si [PmpSpec.pmp_ok ... User at_ (uint a) sz = false] pour un chargement ou un rangement de [sz] octets
    (0 < sz < 2^32), [pmpCheck (Physaddr a) sz access User] rend [Some f] sans changer l'état ([f] = la faute d'accès de
    [accessFaultFromAccessType access], donnée par hypothèse).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailBits Aizelin.Sail.SailJump
  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPmpX Aizelin.Sail.SailMemPmpTor Aizelin.Sail.SailMemPmpTorM Aizelin.Sail.SailMemPmpTorC Aizelin.Sail.SailMemPmpSys
  Aizelin.Sail.SailPmpRel Aizelin.Sail.SailPmpRel2.
Require riscv.Spec.Machine processor.PmpSpec.
Import Defs.
Local Open Scope Z_scope.

Definition pmp_hi_off (st: sstate) : Prop :=
  forall n, 4 <= n < 16 -> subrange_vec_dec (vec_access_dec (st pmpcfg_n) n) 4 3 = (('b"00") : mword 2).

Lemma pmp_tor_match_partial addr width pa prev :
  uint (pmpTORBound prev sys_pmp_grain) < uint (pmpTORBound pa sys_pmp_grain) ->
  uint (pmpTORBound prev sys_pmp_grain) * 4 < addr + width ->
  addr < uint (pmpTORBound pa sys_pmp_grain) * 4 ->
  ~ (uint (pmpTORBound prev sys_pmp_grain) * 4 <= addr /\ addr + width <= uint (pmpTORBound pa sys_pmp_grain) * 4) ->
  pmp_tor_match addr width pa prev = PMP_PartialMatch.
Proof.
  intros H1 H2 H3 H4. unfold pmp_tor_match, zopz0zKzJ_u, pmpRangeMatch.
  destruct (Z.geb_spec (uint (pmpTORBound prev sys_pmp_grain)) (uint (pmpTORBound pa sys_pmp_grain))); [lia|].
  destruct (Z.leb_spec (addr + width) (uint (pmpTORBound prev sys_pmp_grain) * 4)); [lia|].
  destruct (Z.leb_spec (uint (pmpTORBound pa sys_pmp_grain) * 4) addr); [lia|].
  cbn iota. destruct (Z.leb_spec (uint (pmpTORBound prev sys_pmp_grain) * 4) addr).
  - destruct (Z.leb_spec (addr + width) (uint (pmpTORBound pa sys_pmp_grain) * 4)); [exfalso; apply H4; split; assumption | reflexivity].
  - reflexivity.
Qed.

Lemma rwx_no access at_ (cb: mword 8) c st :
  acc_ok access at_ -> uint cb = c -> PmpSpec.perm c at_ = false ->
  run (pmpCheckRWX cb access) st = Some (false, st).
Proof.
  intros [[-> ->]|[-> ->]] Hc Hp.
  - rewrite run_pmpCheckRWX_load, cfgR, Hc. unfold PmpSpec.perm, PmpSpec.cfg_r in Hp. rewrite Hp. reflexivity.
  - rewrite run_pmpCheckRWX_store, cfgW, Hc. unfold PmpSpec.perm, PmpSpec.cfg_w in Hp. rewrite Hp. reflexivity.
Qed.

(** L'entrée qui touche l'accès sans le permettre : Sail sort de la boucle par [Some f]. *)
Lemma entry_deny_sail st cfg0 a0 a1 a2 a3 n (a: mword 34) sz access at_ f :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> (n < 4)%nat -> 0 < sz < 2 ^ 32 -> acc_ok access at_ ->
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  PmpSpec.entry_match cfg0 a0 a1 a2 a3 n (uint a / 4) ((uint a + sz - 1) / 4) = true ->
  PmpSpec.entry_ok cfg0 a0 a1 a2 a3 riscv.Spec.Machine.User at_ n (uint a / 4) ((uint a + sz - 1) / 4) = false ->
  runX (pmp_body (Physaddr a) (to_bits 32 sz) access User (Z.of_nat n)) st = Some (inl (inl (Some f)), st).
Proof.
  intros R Hn Hsz Hacc Hf Hm Hok. destruct (R n Hn) as (Hc & H4 & Ha).
  pose proof (prev_rel st cfg0 a0 a1 a2 a3 n R Hn) as Hp.
  set (cb := vec_access_dec (st pmpcfg_n) (Z.of_nat n)) in *.
  assert (H4': Z.testbit (uint cb) 4 = false) by (rewrite Hc; exact H4).
  unfold PmpSpec.entry_match, PmpSpec.region in Hm. unfold PmpSpec.entry_ok, PmpSpec.region in Hok.
  destruct (Z.testbit (PmpSpec.pmp_cfg cfg0 n) 3) eqn:E3; [|discriminate].
  assert (E3': Z.testbit (uint cb) 3 = true) by (rewrite Hc; exact E3).
  cbv iota in Hm, Hok. unfold PmpSpec.overlaps in Hm.
  rewrite !Bool.andb_true_iff, !Z.ltb_lt, !Z.leb_le in Hm.
  match type of Hok with (PmpSpec.contains ?lo ?hi ?w0 ?w1 && _)%bool = false => rename Hok into Hok0; destruct (PmpSpec.contains lo hi w0 w1) eqn:Ec end.
  - (* contenu : c'est le droit qui manque *)
    cbn [andb] in Hok0. cbn [PmpSpec.perm] in Hok0.
    assert (Hperm : PmpSpec.perm (PmpSpec.pmp_cfg cfg0 n) at_ = false) by exact Hok0.
    unfold PmpSpec.contains in Ec. rewrite Bool.andb_true_iff, Z.leb_le, Z.ltb_lt in Ec.
    assert (HT: pmp_tor_match (uint a) (uint (to_bits 32 sz)) (vec_access_dec (st pmpaddr_n) (Z.of_nat n)) (pmp_prev st (Z.of_nat n)) = PMP_Match).
    { rewrite (uint_to_bits32 sz ltac:(lia)). apply pmp_tor_match_match.
      - change sys_pmp_grain with 0. rewrite !pmpTORBound_0. rewrite Hp, Ha. lia.
      - change sys_pmp_grain with 0. rewrite !pmpTORBound_0. rewrite Hp. lia.
      - lia.
      - change sys_pmp_grain with 0. rewrite !pmpTORBound_0. rewrite Ha. lia. }
    pose proof (runX_pmp_body_match (Physaddr a) (to_bits 32 sz) access User (Z.of_nat n) st f false
      (eq_trans (run_pmpMatchAddr_tor a (to_bits 32 sz) _ _ _ st (cfgA_tor cb H4' E3')) (f_equal (fun m => Some (m, st)) HT))
      (rwx_no access at_ cb _ st Hacc Hc Hperm) Hf) as E.
    cbn [orb andb] in E. exact E.
  - (* partiel *)
    unfold PmpSpec.contains in Ec.
    assert (HT: pmp_tor_match (uint a) (uint (to_bits 32 sz)) (vec_access_dec (st pmpaddr_n) (Z.of_nat n)) (pmp_prev st (Z.of_nat n)) = PMP_PartialMatch).
    { rewrite (uint_to_bits32 sz ltac:(lia)). apply pmp_tor_match_partial.
      - change sys_pmp_grain with 0. rewrite !pmpTORBound_0. rewrite Hp, Ha. lia.
      - change sys_pmp_grain with 0. rewrite !pmpTORBound_0. rewrite Hp. lia.
      - change sys_pmp_grain with 0. rewrite !pmpTORBound_0. rewrite Ha. lia.
      - change sys_pmp_grain with 0. rewrite !pmpTORBound_0. rewrite Hp, Ha. intros [H5 H6].
        apply andb_false_iff in Ec. destruct Ec as [Ec|Ec]; [apply Z.leb_gt in Ec | apply Z.ltb_ge in Ec]; lia. }
    exact (runX_pmp_body_partial (Physaddr a) (to_bits 32 sz) access User (Z.of_nat n) st f
      (eq_trans (run_pmpMatchAddr_tor a (to_bits 32 sz) _ _ _ st (cfgA_tor cb H4' E3')) (f_equal (fun m => Some (m, st)) HT)) Hf).
Qed.

(** Boucle : tous les tours ne font rien. *)
Lemma runX_foreach_all {E Vars} (body: Z -> Vars -> monad E Vars) (vars: Vars) (st: sstate) (to: Z) :
  forall (n: nat) from, (forall i, from <= i <= to -> runX (body i vars) st = Some (inr vars, st)) ->
  runX (@foreach_ZM_up' E Vars from to 1 n vars body) st = Some (inr vars, st).
Proof.
  intros n. induction n as [|n IH]; intros from Hb; cbn [foreach_ZM_up'].
  - destruct (Z.leb_spec from to); apply runX_ret.
  - destruct (Z.leb_spec from to) as [Hft|Hft]; [|apply runX_ret].
    rewrite runX_bind. rewrite (Hb from) by lia. cbv beta iota. apply IH. intros i Hi. apply Hb. lia.
Qed.

(** Aucune entrée n'apparie : refus en mode U. *)
Lemma pmpCheck_none_user a width access st f :
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  (forall i, 0 <= i <= 15 -> runX (pmp_body (Physaddr a) (to_bits 32 width) access User i) st = Some (inr tt, st)) ->
  run (pmpCheck (Physaddr a) width access User) st = Some (Some f, st).
Proof.
  intros Hf Hb. rewrite pmpCheck_eq, run_runG. apply (runG_catch_early_return_normal _ st (Some f) st).
  change (sys_pmp_count =? 0) with false. cbv iota. cbv zeta. unfold bind0. rewrite runX_bind.
  unfold foreach_ZM_up. change (sys_pmp_count - 1) with 15. change (S (Z.abs_nat (0 - 15))) with 16%nat.
  rewrite (runX_foreach_all (fun i _ => pmp_body (Physaddr a) (to_bits 32 width) access User i) tt st 15 16%nat 0 Hb).
  cbv beta iota.
  assert (Hu: generic_eq User Machine = false) by reflexivity. rewrite Hu. cbv iota.
  cbv beta iota zeta.
  rewrite runX_bind, (runX_liftR_run _ st _ st Hf). cbv beta iota. apply runX_retR.
Qed.

Lemma entry_off_sail (st: sstate) n access (a: mword 34) width :
  subrange_vec_dec (vec_access_dec (st pmpcfg_n) n) 4 3 = (('b"00") : mword 2) ->
  runX (pmp_body (Physaddr a) width access User n) st = Some (inr tt, st).
Proof. intros H. apply runX_pmp_body_nomatch. apply run_pmpMatchAddr_off. exact H. Qed.

Lemma first_deny st cfg0 a0 a1 a2 a3 k (a: mword 34) sz access at_ f :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> (k < 4)%nat -> 0 < sz < 2 ^ 32 -> acc_ok access at_ ->
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  (forall n, (n < k)%nat -> PmpSpec.entry_match cfg0 a0 a1 a2 a3 n (uint a / 4) ((uint a + sz - 1) / 4) = false) ->
  PmpSpec.entry_match cfg0 a0 a1 a2 a3 k (uint a / 4) ((uint a + sz - 1) / 4) = true ->
  PmpSpec.entry_ok cfg0 a0 a1 a2 a3 riscv.Spec.Machine.User at_ k (uint a / 4) ((uint a + sz - 1) / 4) = false ->
  run (pmpCheck (Physaddr a) sz access User) st = Some (Some f, st).
Proof.
  intros R Hk Hsz Hacc Hf Hb Hm Hok.
  apply (pmpCheck_first (Physaddr a) sz access User st (Z.of_nat k) (Some f)); [lia| |].
  - intros i Hi. replace i with (Z.of_nat (Z.to_nat i)) by lia.
    apply (entry_nomatch_sail st cfg0 a0 a1 a2 a3 (Z.to_nat i) a sz access User R); [lia|exact Hsz|].
    apply Hb. lia.
  - exact (entry_deny_sail st cfg0 a0 a1 a2 a3 k a sz access at_ f R Hk Hsz Hacc Hf Hm Hok).
Qed.

Theorem pmpCheck_user_deny st cfg0 a0 a1 a2 a3 (a: mword 34) sz access at_ f :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> pmp_hi_off st -> 0 < sz < 2 ^ 32 -> acc_ok access at_ ->
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  PmpSpec.pmp_ok cfg0 a0 a1 a2 a3 riscv.Spec.Machine.User at_ (uint a) sz = false ->
  run (pmpCheck (Physaddr a) sz access User) st = Some (Some f, st).
Proof.
  intros R Hhi Hsz Hacc Hf H. unfold PmpSpec.pmp_ok in H.
  set (w0 := uint a / 4) in *. set (w1 := (uint a + sz - 1) / 4) in *.
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 0 w0 w1) eqn:M0.
  { exact (first_deny st cfg0 a0 a1 a2 a3 0 a sz access at_ f R ltac:(lia) Hsz Hacc Hf (fun n Hn => ltac:(lia)) M0 H). }
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 1 w0 w1) eqn:M1.
  { refine (first_deny st cfg0 a0 a1 a2 a3 1 a sz access at_ f R ltac:(lia) Hsz Hacc Hf _ M1 H).
    intros n Hn. assert (n = 0%nat) by lia. subst. exact M0. }
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 2 w0 w1) eqn:M2.
  { refine (first_deny st cfg0 a0 a1 a2 a3 2 a sz access at_ f R ltac:(lia) Hsz Hacc Hf _ M2 H).
    intros n Hn. assert (n = 0%nat \/ n = 1%nat) as [E|E] by lia; subst; assumption. }
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 3 w0 w1) eqn:M3.
  { refine (first_deny st cfg0 a0 a1 a2 a3 3 a sz access at_ f R ltac:(lia) Hsz Hacc Hf _ M3 H).
    intros n Hn. assert (n = 0%nat \/ n = 1%nat \/ n = 2%nat) as [E|[E|E]] by lia; subst; assumption. }
  apply (pmpCheck_none_user a sz access st f Hf). intros i Hi.
  destruct (Z_lt_dec i 4) as [L|L].
  - replace i with (Z.of_nat (Z.to_nat i)) by lia.
    apply (entry_nomatch_sail st cfg0 a0 a1 a2 a3 (Z.to_nat i) a sz access User R); [lia|exact Hsz|].
    assert (Hn: Z.to_nat i = 0%nat \/ Z.to_nat i = 1%nat \/ Z.to_nat i = 2%nat \/ Z.to_nat i = 3%nat) by lia.
    destruct Hn as [E|[E|[E|E]]]; rewrite E; assumption.
  - apply entry_off_sail. apply Hhi. lia.
Qed.
