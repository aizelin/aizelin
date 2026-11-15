(** * La PMP de la spécification accepte un accès en mode U ⇒ [pmpCheck] de Sail l'accepte

    [pmp_csr_rel st cfg0 a0 a1 a2 a3] : les entrées 0 à 3 de Sail ([pmpcfg_n], [pmpaddr_n]) ont les valeurs des registres de la
    spécification ([pmp_cfg cfg0 n], [pmp_addr a0 a1 a2 a3 n]) et le bit haut du champ A de chaque octet est nul (masque WARL de la
    spécification, décision P1 : seuls OFF et TOR existent).  Les entrées 4 à 15 de Sail sont quelconques.

    [pmpCheck_user_of_pmp_ok] : sous cette relation, si [PmpSpec.pmp_ok cfg0 a0 a1 a2 a3 User at_ addr sz] vaut vrai pour un
    chargement ([Load] / [Load Data]) ou un rangement ([Store] / [Store Data]) de [sz] octets (0 < sz < 2^32) à l'adresse [addr]
    (valeur de [a]), alors [pmpCheck (Physaddr a) sz access User] rend [None] sans changer l'état.  Les deux PMP prennent donc
    la même décision pour un accès permis ; le sens inverse (refus) n'est pas traité ici.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailBits Aizelin.Sail.SailJump
  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPmpX Aizelin.Sail.SailMemPmpTor Aizelin.Sail.SailMemPmpTorM Aizelin.Sail.SailMemPmpTorC Aizelin.Sail.SailMemPmpSys
  Aizelin.Sail.SailPmpRel.
Require riscv.Spec.Machine processor.PmpSpec.
Import Defs.
Local Open Scope Z_scope.

Definition pmp_csr_rel (st: sstate) (cfg0 a0 a1 a2 a3: Z) : Prop :=
  forall n, (n < 4)%nat ->
    uint (vec_access_dec (st pmpcfg_n) (Z.of_nat n)) = PmpSpec.pmp_cfg cfg0 n /\
    Z.testbit (PmpSpec.pmp_cfg cfg0 n) 4 = false /\
    uint (vec_access_dec (st pmpaddr_n) (Z.of_nat n)) = PmpSpec.pmp_addr a0 a1 a2 a3 n.

Lemma prev_rel st cfg0 a0 a1 a2 a3 n :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> (n < 4)%nat ->
  uint (pmp_prev st (Z.of_nat n)) = match n with O => 0 | S j => PmpSpec.pmp_addr a0 a1 a2 a3 j end.
Proof.
  intros R Hn. unfold pmp_prev. destruct n as [|j].
  - cbn. unfold zeros'. unfold uint. vm_compute. reflexivity.
  - assert (G: (Z.of_nat (S j) >? 0) = true) by (apply Z.gtb_lt; lia). rewrite G. cbv iota.
    replace (Z.of_nat (S j) - 1) with (Z.of_nat j) by lia.
    exact (proj2 (proj2 (R j ltac:(lia)))).
Qed.

Lemma uint_to_bits32 (z: Z) : 0 <= z < 2 ^ 32 -> uint (to_bits 32 z) = z.
Proof.
  intros H. change (to_bits 32 z) with (to_bits_truncate 32 z). rewrite uint_trunc32. apply Z.mod_small. lia.
Qed.

Lemma pmp_tor_match_no2 addr width pa prev :
  uint (pmpTORBound prev sys_pmp_grain) >= uint (pmpTORBound pa sys_pmp_grain)
  \/ addr + width <= uint (pmpTORBound prev sys_pmp_grain) * 4
  \/ uint (pmpTORBound pa sys_pmp_grain) * 4 <= addr ->
  pmp_tor_match addr width pa prev = PMP_NoMatch.
Proof.
  intros [H|[H|H]].
  - unfold pmp_tor_match, zopz0zKzJ_u. destruct (Z.geb_spec (uint (pmpTORBound prev sys_pmp_grain)) (uint (pmpTORBound pa sys_pmp_grain))); [reflexivity|lia].
  - apply pmp_tor_match_no. left. exact H.
  - apply pmp_tor_match_no. right. exact H.
Qed.

(** Une entrée dont la région ne touche pas l'accès est sans effet pour Sail. *)
Lemma entry_nomatch_sail st cfg0 a0 a1 a2 a3 n (a: mword 34) sz access priv :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> (n < 4)%nat -> 0 < sz < 2 ^ 32 ->
  PmpSpec.entry_match cfg0 a0 a1 a2 a3 n (uint a / 4) ((uint a + sz - 1) / 4) = false ->
  runX (pmp_body (Physaddr a) (to_bits 32 sz) access priv (Z.of_nat n)) st = Some (inr tt, st).
Proof.
  intros R Hn Hsz Hm. destruct (R n Hn) as (Hc & H4 & Ha).
  pose proof (prev_rel st cfg0 a0 a1 a2 a3 n R Hn) as Hp.
  set (cb := vec_access_dec (st pmpcfg_n) (Z.of_nat n)) in *.
  assert (H4': Z.testbit (uint cb) 4 = false) by (rewrite Hc; exact H4).
  unfold PmpSpec.entry_match, PmpSpec.region in Hm.
  destruct (Z.testbit (uint cb) 3) eqn:E3'.
  - assert (E3: Z.testbit (PmpSpec.pmp_cfg cfg0 n) 3 = true) by (rewrite <- Hc; exact E3').
    rewrite E3 in Hm. cbv iota in Hm.
    apply pmpCheck_tor_skip.
    + exact (cfgA_tor cb H4' E3').
    + rewrite (uint_to_bits32 sz ltac:(lia)). apply pmp_tor_match_no2.
      change sys_pmp_grain with 0. rewrite !pmpTORBound_0. rewrite Hp, Ha.
      unfold PmpSpec.overlaps in Hm.
      rewrite !Bool.andb_false_iff, !Z.ltb_nlt, !Z.leb_nle in Hm.
      destruct Hm as [[Hm|Hm]|Hm]; lia.
  - assert (E3: Z.testbit (PmpSpec.pmp_cfg cfg0 n) 3 = false) by (rewrite <- Hc; exact E3').
    rewrite E3 in Hm. cbv iota in Hm.
    apply runX_pmp_body_nomatch. apply run_pmpMatchAddr_off. exact (cfgA_off cb H4' E3').
Qed.

Definition acc_ok (access: MemoryAccessType mem_payload) (at_: riscv.Spec.Machine.AccessType) : Prop :=
  (access = Load Data /\ at_ = riscv.Spec.Machine.Load) \/ (access = Store Data /\ at_ = riscv.Spec.Machine.Store).

Lemma rwx_ok access at_ (cb: mword 8) c st :
  acc_ok access at_ -> uint cb = c -> PmpSpec.perm c at_ = true ->
  run (pmpCheckRWX cb access) st = Some (true, st).
Proof.
  intros [[-> ->]|[-> ->]] Hc Hp.
  - rewrite run_pmpCheckRWX_load, cfgR, Hc. unfold PmpSpec.perm, PmpSpec.cfg_r in Hp. rewrite Hp. reflexivity.
  - rewrite run_pmpCheckRWX_store, cfgW, Hc. unfold PmpSpec.perm, PmpSpec.cfg_w in Hp. rewrite Hp. reflexivity.
Qed.

(** L'entrée qui contient l'accès et le permet : Sail sort de la boucle par [None]. *)
Lemma entry_hit_sail st cfg0 a0 a1 a2 a3 n (a: mword 34) sz access at_ f :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> (n < 4)%nat -> 0 < sz < 2 ^ 32 -> acc_ok access at_ ->
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  PmpSpec.entry_match cfg0 a0 a1 a2 a3 n (uint a / 4) ((uint a + sz - 1) / 4) = true ->
  PmpSpec.entry_ok cfg0 a0 a1 a2 a3 riscv.Spec.Machine.User at_ n (uint a / 4) ((uint a + sz - 1) / 4) = true ->
  runX (pmp_body (Physaddr a) (to_bits 32 sz) access User (Z.of_nat n)) st = Some (inl (inl None), st).
Proof.
  intros R Hn Hsz Hacc Hf Hm Hok. destruct (R n Hn) as (Hc & H4 & Ha).
  pose proof (prev_rel st cfg0 a0 a1 a2 a3 n R Hn) as Hp.
  set (cb := vec_access_dec (st pmpcfg_n) (Z.of_nat n)) in *.
  assert (H4': Z.testbit (uint cb) 4 = false) by (rewrite Hc; exact H4).
  unfold PmpSpec.entry_match, PmpSpec.region in Hm. unfold PmpSpec.entry_ok, PmpSpec.region in Hok.
  destruct (Z.testbit (PmpSpec.pmp_cfg cfg0 n) 3) eqn:E3; [|discriminate].
  assert (E3': Z.testbit (uint cb) 3 = true) by (rewrite Hc; exact E3).
  cbv iota in Hm, Hok. unfold PmpSpec.overlaps in Hm. unfold PmpSpec.contains in Hok.
  rewrite !Bool.andb_true_iff, !Z.ltb_lt, !Z.leb_le in Hm. rewrite Bool.andb_true_iff, Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt in Hok.
  destruct Hok as [[Hc1 Hc2] Hperm]. cbn [PmpSpec.perm] in Hperm. fold (PmpSpec.perm (PmpSpec.pmp_cfg cfg0 n) at_) in Hperm.
  assert (HT: pmp_tor_match (uint a) (uint (to_bits 32 sz)) (vec_access_dec (st pmpaddr_n) (Z.of_nat n)) (pmp_prev st (Z.of_nat n)) = PMP_Match).
  { rewrite (uint_to_bits32 sz ltac:(lia)). apply pmp_tor_match_match.
    - change sys_pmp_grain with 0. rewrite !pmpTORBound_0. rewrite Hp, Ha. lia.
    - change sys_pmp_grain with 0. rewrite !pmpTORBound_0. rewrite Hp. lia.
    - lia.
    - change sys_pmp_grain with 0. rewrite !pmpTORBound_0. rewrite Ha. lia. }
  pose proof (runX_pmp_body_match (Physaddr a) (to_bits 32 sz) access User (Z.of_nat n) st f true
    (eq_trans (run_pmpMatchAddr_tor a (to_bits 32 sz) _ _ _ st (cfgA_tor cb H4' E3')) (f_equal (fun m => Some (m, st)) HT))
    (rwx_ok access at_ cb _ st Hacc Hc Hperm) Hf) as E.
  cbn [orb] in E. exact E.
Qed.

Lemma first_k st cfg0 a0 a1 a2 a3 k (a: mword 34) sz access at_ f :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> (k < 4)%nat -> 0 < sz < 2 ^ 32 -> acc_ok access at_ ->
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  (forall n, (n < k)%nat -> PmpSpec.entry_match cfg0 a0 a1 a2 a3 n (uint a / 4) ((uint a + sz - 1) / 4) = false) ->
  PmpSpec.entry_match cfg0 a0 a1 a2 a3 k (uint a / 4) ((uint a + sz - 1) / 4) = true ->
  PmpSpec.entry_ok cfg0 a0 a1 a2 a3 riscv.Spec.Machine.User at_ k (uint a / 4) ((uint a + sz - 1) / 4) = true ->
  run (pmpCheck (Physaddr a) sz access User) st = Some (None, st).
Proof.
  intros R Hk Hsz Hacc Hf Hb Hm Hok.
  apply (pmpCheck_first (Physaddr a) sz access User st (Z.of_nat k) None); [lia| |].
  - intros i Hi. replace i with (Z.of_nat (Z.to_nat i)) by lia.
    apply (entry_nomatch_sail st cfg0 a0 a1 a2 a3 (Z.to_nat i) a sz access User R); [lia|exact Hsz|].
    apply Hb. lia.
  - exact (entry_hit_sail st cfg0 a0 a1 a2 a3 k a sz access at_ f R Hk Hsz Hacc Hf Hm Hok).
Qed.

Theorem pmpCheck_user_of_pmp_ok st cfg0 a0 a1 a2 a3 (a: mword 34) sz access at_ f :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> 0 < sz < 2 ^ 32 -> acc_ok access at_ ->
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  PmpSpec.pmp_ok cfg0 a0 a1 a2 a3 riscv.Spec.Machine.User at_ (uint a) sz = true ->
  run (pmpCheck (Physaddr a) sz access User) st = Some (None, st).
Proof.
  intros R Hsz Hacc Hf H. unfold PmpSpec.pmp_ok in H.
  set (w0 := uint a / 4) in *. set (w1 := (uint a + sz - 1) / 4) in *.
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 0 w0 w1) eqn:M0.
  { exact (first_k st cfg0 a0 a1 a2 a3 0 a sz access at_ f R ltac:(lia) Hsz Hacc Hf (fun n Hn => ltac:(lia)) M0 H). }
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 1 w0 w1) eqn:M1.
  { refine (first_k st cfg0 a0 a1 a2 a3 1 a sz access at_ f R ltac:(lia) Hsz Hacc Hf _ M1 H).
    intros n Hn. assert (n = 0%nat) by lia. subst. exact M0. }
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 2 w0 w1) eqn:M2.
  { refine (first_k st cfg0 a0 a1 a2 a3 2 a sz access at_ f R ltac:(lia) Hsz Hacc Hf _ M2 H).
    intros n Hn. assert (n = 0%nat \/ n = 1%nat) as [E|E] by lia; subst; assumption. }
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 3 w0 w1) eqn:M3.
  { refine (first_k st cfg0 a0 a1 a2 a3 3 a sz access at_ f R ltac:(lia) Hsz Hacc Hf _ M3 H).
    intros n Hn. assert (n = 0%nat \/ n = 1%nat \/ n = 2%nat) as [E|[E|E]] by lia; subst; assumption. }
  cbv in H. discriminate.
Qed.
