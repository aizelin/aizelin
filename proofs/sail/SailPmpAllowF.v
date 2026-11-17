(** * La PMP de la spécification accepte un fetch en mode U ⇒ [pmpCheck] de Sail l'accepte

    Variante de [SailPmpRel2.pmpCheck_user_of_pmp_ok] pour l'accès [InstructionFetch] (bit X de l'entrée qui décide) : mêmes hypothèses
    ([pmp_csr_rel]), même preuve ; [acc_okF] ([SailPmpDenyF]) remplace [acc_ok].

    [pmpCheck_user_of_pmp_ok_F] : si [PmpSpec.pmp_ok ... User Instr (uint a) sz = true], [pmpCheck (Physaddr a) sz (InstructionFetch tt) User]
    rend [None] sans changer l'état.

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailBits Aizelin.Sail.SailJump
  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPmpX Aizelin.Sail.SailMemPmpTor Aizelin.Sail.SailMemPmpTorM Aizelin.Sail.SailMemPmpTorC Aizelin.Sail.SailMemPmpSys
  Aizelin.Sail.SailPmpRel Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailPmpDenyF.
Require riscv.Spec.Machine processor.PmpSpec.
Import Defs.
Local Open Scope Z_scope.

Lemma rwx_ok_F access at_ (cb: mword 8) c st :
  acc_okF access at_ -> uint cb = c -> PmpSpec.perm c at_ = true ->
  run (pmpCheckRWX cb access) st = Some (true, st).
Proof.
  intros [-> ->] Hc Hp.
  rewrite run_pmpCheckRWX_fetch, cfgX, Hc. unfold PmpSpec.perm, PmpSpec.cfg_x in Hp. rewrite Hp. reflexivity.
Qed.

Lemma entry_hit_sail_F st cfg0 a0 a1 a2 a3 n (a: mword 34) sz access at_ f :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> (n < 4)%nat -> 0 < sz < 2 ^ 32 -> acc_okF access at_ ->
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
    (rwx_ok_F access at_ cb _ st Hacc Hc Hperm) Hf) as E.
  cbn [orb] in E. exact E.
Qed.

Lemma first_k_F st cfg0 a0 a1 a2 a3 k (a: mword 34) sz access at_ f :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> (k < 4)%nat -> 0 < sz < 2 ^ 32 -> acc_okF access at_ ->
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
  - exact (entry_hit_sail_F st cfg0 a0 a1 a2 a3 k a sz access at_ f R Hk Hsz Hacc Hf Hm Hok).
Qed.

Theorem pmpCheck_user_of_pmp_ok_F st cfg0 a0 a1 a2 a3 (a: mword 34) sz access at_ f :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> 0 < sz < 2 ^ 32 -> acc_okF access at_ ->
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  PmpSpec.pmp_ok cfg0 a0 a1 a2 a3 riscv.Spec.Machine.User at_ (uint a) sz = true ->
  run (pmpCheck (Physaddr a) sz access User) st = Some (None, st).
Proof.
  intros R Hsz Hacc Hf H. unfold PmpSpec.pmp_ok in H.
  set (w0 := uint a / 4) in *. set (w1 := (uint a + sz - 1) / 4) in *.
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 0 w0 w1) eqn:M0.
  { exact (first_k_F st cfg0 a0 a1 a2 a3 0 a sz access at_ f R ltac:(lia) Hsz Hacc Hf (fun n Hn => ltac:(lia)) M0 H). }
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 1 w0 w1) eqn:M1.
  { refine (first_k_F st cfg0 a0 a1 a2 a3 1 a sz access at_ f R ltac:(lia) Hsz Hacc Hf _ M1 H).
    intros n Hn. assert (n = 0%nat) by lia. subst. exact M0. }
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 2 w0 w1) eqn:M2.
  { refine (first_k_F st cfg0 a0 a1 a2 a3 2 a sz access at_ f R ltac:(lia) Hsz Hacc Hf _ M2 H).
    intros n Hn. assert (n = 0%nat \/ n = 1%nat) as [E|E] by lia; subst; assumption. }
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 3 w0 w1) eqn:M3.
  { refine (first_k_F st cfg0 a0 a1 a2 a3 3 a sz access at_ f R ltac:(lia) Hsz Hacc Hf _ M3 H).
    intros n Hn. assert (n = 0%nat \/ n = 1%nat \/ n = 2%nat) as [E|[E|E]] by lia; subst; assumption. }
  cbv in H. discriminate.
Qed.
