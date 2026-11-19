(** * La PMP de la spécification accepte un accès en mode M ⇒ [pmpCheck] de Sail l'accepte

    En mode M la spécification ([PmpSpec.pmp_ok ... Machine]) ignore R, W, X ; Sail les ignore pour une entrée non verrouillée ([pmpCheck] :
    [pmpCheckRWX cfg access || (priv = Machine && ! pmpLocked cfg)]).  [pmpCheck_machine_of_pmp_ok] : sous [pmp_csr_rel], [unlocked4]
    (aucune des quatre entrées n'est verrouillée : conséquence de [Inv], voir [SailCsrInstCfg.unlocked4_of_rel]) et [pmp_hi_off],
    si [PmpSpec.pmp_ok cfg0 a0 a1 a2 a3 Machine at_ (uint a) sz = true], alors [pmpCheck (Physaddr a) sz access Machine] rend [None] sans changer
    l'état, pour [access] chargement, rangement ou fetch.  Un accès à cheval sur deux entrées est exclu par [pmp_ok] (entrée qui apparie sans contenir).

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailBits Aizelin.Sail.SailJump
  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPmpX Aizelin.Sail.SailMemPmpTor Aizelin.Sail.SailMemPmpTorM Aizelin.Sail.SailMemPmpTorC Aizelin.Sail.SailMemPmpSys
  Aizelin.Sail.SailPmpRel Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailPmpDenyF Aizelin.Sail.SailCsrPmpLock.
Require riscv.Spec.Machine processor.PmpSpec.
Import Defs.
Local Open Scope Z_scope.

Definition acc3 (access: MemoryAccessType mem_payload) : Prop :=
  access = Load Data \/ access = Store Data \/ access = InstructionFetch tt.

Lemma rwx_ex access (cb: mword 8) st : acc3 access -> exists b, run (pmpCheckRWX cb access) st = Some (b, st).
Proof. intros [ -> | [ -> | -> ] ]; eexists; reflexivity. Qed.

Lemma pmpCheck_none_machine a width access st :
  (forall i, 0 <= i <= 15 -> runX (pmp_body (Physaddr a) (to_bits 32 width) access Machine i) st = Some (inr tt, st)) ->
  run (pmpCheck (Physaddr a) width access Machine) st = Some (None, st).
Proof.
  intros Hb. rewrite pmpCheck_eq, run_runG. apply (runG_catch_early_return_normal _ st None st).
  change (sys_pmp_count =? 0) with false. cbv iota. cbv zeta. unfold bind0. rewrite runX_bind.
  unfold foreach_ZM_up. change (sys_pmp_count - 1) with 15. change (S (Z.abs_nat (0 - 15))) with 16%nat.
  rewrite (runX_foreach_all (fun i _ => pmp_body (Physaddr a) (to_bits 32 width) access Machine i) tt st 15 16%nat 0 Hb).
  cbv beta iota.
  assert (Hu: generic_eq Machine Machine = true) by reflexivity. rewrite Hu. cbv iota.
  cbv beta iota zeta. apply runX_retR.
Qed.

Lemma entry_hit_sail_M st cfg0 a0 a1 a2 a3 n (a: mword 34) sz access at_ f :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> (n < 4)%nat -> (forall i, 0 <= i < 4 -> pmpLocked (vec_access_dec (st pmpcfg_n) i) = false) ->
  0 < sz < 2 ^ 32 -> acc3 access ->
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  PmpSpec.entry_match cfg0 a0 a1 a2 a3 n (uint a / 4) ((uint a + sz - 1) / 4) = true ->
  PmpSpec.entry_ok cfg0 a0 a1 a2 a3 riscv.Spec.Machine.Machine at_ n (uint a / 4) ((uint a + sz - 1) / 4) = true ->
  runX (pmp_body (Physaddr a) (to_bits 32 sz) access Machine (Z.of_nat n)) st = Some (inl (inl None), st).
Proof.
  intros R Hn Hun Hsz Hacc Hf Hm Hok. destruct (R n Hn) as (Hc & H4 & Ha).
  pose proof (prev_rel st cfg0 a0 a1 a2 a3 n R Hn) as Hp.
  set (cb := vec_access_dec (st pmpcfg_n) (Z.of_nat n)) in *.
  assert (HL: pmpLocked cb = false) by (apply Hun; lia).
  assert (H4': Z.testbit (uint cb) 4 = false) by (rewrite Hc; exact H4).
  unfold PmpSpec.entry_match, PmpSpec.region in Hm. unfold PmpSpec.entry_ok, PmpSpec.region in Hok.
  destruct (Z.testbit (PmpSpec.pmp_cfg cfg0 n) 3) eqn:E3; [|discriminate].
  assert (E3': Z.testbit (uint cb) 3 = true) by (rewrite Hc; exact E3).
  cbv iota in Hm, Hok. unfold PmpSpec.overlaps in Hm. unfold PmpSpec.contains in Hok.
  rewrite Bool.andb_true_r in Hok.
  rewrite !Bool.andb_true_iff, !Z.ltb_lt, !Z.leb_le in Hm. rewrite Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt in Hok.
  destruct Hok as [Hc1 Hc2].
  assert (HT: pmp_tor_match (uint a) (uint (to_bits 32 sz)) (vec_access_dec (st pmpaddr_n) (Z.of_nat n)) (pmp_prev st (Z.of_nat n)) = PMP_Match).
  { rewrite (uint_to_bits32 sz ltac:(lia)). apply pmp_tor_match_match.
    - change sys_pmp_grain with 0. rewrite !pmpTORBound_0. rewrite Hp, Ha. lia.
    - change sys_pmp_grain with 0. rewrite !pmpTORBound_0. rewrite Hp. lia.
    - lia.
    - change sys_pmp_grain with 0. rewrite !pmpTORBound_0. rewrite Ha. lia. }
  destruct (rwx_ex access cb st Hacc) as [b Hb].
  pose proof (runX_pmp_body_match (Physaddr a) (to_bits 32 sz) access Machine (Z.of_nat n) st f b
    (eq_trans (run_pmpMatchAddr_tor a (to_bits 32 sz) _ _ _ st (cfgA_tor cb H4' E3')) (f_equal (fun m => Some (m, st)) HT))
    Hb Hf) as E.
  assert (HL': pmpLocked (vec_access_dec (st pmpcfg_n) (Z.of_nat n)) = false) by exact HL.
  assert (Hq: orb b (andb (generic_eq Machine Machine) (not (pmpLocked (vec_access_dec (st pmpcfg_n) (Z.of_nat n))))) = true) by (rewrite HL'; destruct b; reflexivity).
  rewrite Hq in E. exact E.
Qed.

Lemma first_k_M st cfg0 a0 a1 a2 a3 k (a: mword 34) sz access at_ f :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> (k < 4)%nat -> (forall i, 0 <= i < 4 -> pmpLocked (vec_access_dec (st pmpcfg_n) i) = false) ->
  0 < sz < 2 ^ 32 -> acc3 access ->
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  (forall n, (n < k)%nat -> PmpSpec.entry_match cfg0 a0 a1 a2 a3 n (uint a / 4) ((uint a + sz - 1) / 4) = false) ->
  PmpSpec.entry_match cfg0 a0 a1 a2 a3 k (uint a / 4) ((uint a + sz - 1) / 4) = true ->
  PmpSpec.entry_ok cfg0 a0 a1 a2 a3 riscv.Spec.Machine.Machine at_ k (uint a / 4) ((uint a + sz - 1) / 4) = true ->
  run (pmpCheck (Physaddr a) sz access Machine) st = Some (None, st).
Proof.
  intros R Hk Hun Hsz Hacc Hf Hb Hm Hok.
  apply (pmpCheck_first (Physaddr a) sz access Machine st (Z.of_nat k) None); [lia| |].
  - intros i Hi. replace i with (Z.of_nat (Z.to_nat i)) by lia.
    apply (entry_nomatch_sail st cfg0 a0 a1 a2 a3 (Z.to_nat i) a sz access Machine R); [lia|exact Hsz|].
    apply Hb. lia.
  - exact (entry_hit_sail_M st cfg0 a0 a1 a2 a3 k a sz access at_ f R Hk Hun Hsz Hacc Hf Hm Hok).
Qed.

Lemma entry_off_sail_Mm (st: sstate) n access (a: mword 34) width :
  subrange_vec_dec (vec_access_dec (st pmpcfg_n) n) 4 3 = (('b"00") : mword 2) ->
  runX (pmp_body (Physaddr a) width access Machine n) st = Some (inr tt, st).
Proof. intros H. apply runX_pmp_body_nomatch. apply run_pmpMatchAddr_off. exact H. Qed.

Theorem pmpCheck_machine_of_pmp_ok st cfg0 a0 a1 a2 a3 (a: mword 34) sz access at_ f :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> (forall i, 0 <= i < 4 -> pmpLocked (vec_access_dec (st pmpcfg_n) i) = false) -> pmp_hi_off st ->
  0 < sz < 2 ^ 32 -> acc3 access ->
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  PmpSpec.pmp_ok cfg0 a0 a1 a2 a3 riscv.Spec.Machine.Machine at_ (uint a) sz = true ->
  run (pmpCheck (Physaddr a) sz access Machine) st = Some (None, st).
Proof.
  intros R Hun Hhi Hsz Hacc Hf H. unfold PmpSpec.pmp_ok in H.
  set (w0 := uint a / 4) in *. set (w1 := (uint a + sz - 1) / 4) in *.
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 0 w0 w1) eqn:M0.
  { exact (first_k_M st cfg0 a0 a1 a2 a3 0 a sz access at_ f R ltac:(lia) Hun Hsz Hacc Hf (fun n Hn => ltac:(lia)) M0 H). }
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 1 w0 w1) eqn:M1.
  { refine (first_k_M st cfg0 a0 a1 a2 a3 1 a sz access at_ f R ltac:(lia) Hun Hsz Hacc Hf _ M1 H).
    intros n Hn. assert (n = 0%nat) by lia. subst. exact M0. }
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 2 w0 w1) eqn:M2.
  { refine (first_k_M st cfg0 a0 a1 a2 a3 2 a sz access at_ f R ltac:(lia) Hun Hsz Hacc Hf _ M2 H).
    intros n Hn. assert (n = 0%nat \/ n = 1%nat) as [E|E] by lia; subst; assumption. }
  destruct (PmpSpec.entry_match cfg0 a0 a1 a2 a3 3 w0 w1) eqn:M3.
  { refine (first_k_M st cfg0 a0 a1 a2 a3 3 a sz access at_ f R ltac:(lia) Hun Hsz Hacc Hf _ M3 H).
    intros n Hn. assert (n = 0%nat \/ n = 1%nat \/ n = 2%nat) as [E|[E|E]] by lia; subst; assumption. }
  apply (pmpCheck_none_machine a sz access st). intros i Hi.
  destruct (Z_lt_dec i 4) as [L|L].
  - replace i with (Z.of_nat (Z.to_nat i)) by lia.
    apply (entry_nomatch_sail st cfg0 a0 a1 a2 a3 (Z.to_nat i) a sz access Machine R); [lia|exact Hsz|].
    assert (Hn: Z.to_nat i = 0%nat \/ Z.to_nat i = 1%nat \/ Z.to_nat i = 2%nat \/ Z.to_nat i = 3%nat) by lia.
    destruct Hn as [E|[E|[E|E]]]; rewrite E; assumption.
  - apply entry_off_sail_Mm. apply Hhi. lia.
Qed.

(** Un accès aligné de 1, 2 ou 4 octets en mode M n'est jamais refusé par la PMP (aucune entrée verrouillée) : [PmpSpec.pmp_ok_machine]. *)
Theorem pmpCheck_machine_aligned st cfg0 a0 a1 a2 a3 (a: mword 34) sz access (at_: riscv.Spec.Machine.AccessType) f :
  pmp_csr_rel st cfg0 a0 a1 a2 a3 -> (forall i, 0 <= i < 4 -> pmpLocked (vec_access_dec (st pmpcfg_n) i) = false) -> pmp_hi_off st ->
  (sz = 1 \/ sz = 2 \/ sz = 4) -> uint a mod sz = 0 -> acc3 access ->
  run (accessFaultFromAccessType access) st = Some (f, st) ->
  run (pmpCheck (Physaddr a) sz access Machine) st = Some (None, st).
Proof.
  intros R Hun Hhi Hs Hm Hacc Hf.
  pose proof (uint_range a ltac:(lia)) as Ra. change (2 ^ 34) with 17179869184 in Ra.
  refine (pmpCheck_machine_of_pmp_ok st cfg0 a0 a1 a2 a3 a sz access at_ f R Hun Hhi _ Hacc Hf _).
  - destruct Hs as [ -> | [ -> | -> ] ]; lia.
  - exact (PmpSpec.pmp_ok_machine cfg0 a0 a1 a2 a3 at_ (uint a) sz ltac:(lia) Hs Hm).
Qed.
