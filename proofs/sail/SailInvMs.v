(** * Invariant étendu à [mstatus] : [mstatus] propre et [TW]

    [InvM st cs] : [Inv st cs], plus [mclean] (les bits de [mstatus] hors 3, 7, 11, 12, 17, 21 sont nuls) et le bit 21
    ([TW]) face à [r_tw].  [invM_tblM] : [InvM] donne [csr_rel csr_tblM] (la relation des six Zicsr sur [mstatus]) ;
    [ms_bits_of_tblM] : réciproquement, [csr_rel csr_tblM] avec [mstatus] propre et les champs de la spécification dans
    leurs bornes donne [mst_rel] et le bit [TW]. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List Bool.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute
  riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailBitsZ Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec
  Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailMret Aizelin.Sail.SailMretBits Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrap
  Aizelin.Sail.SailTrapEq Aizelin.Sail.SailFrame Aizelin.Sail.SailInv
  Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailCsrMstatusSpec Aizelin.Sail.SailCsrMstatusInst.
Import Defs.
Local Open Scope Z_scope.

Definition InvM (st: sstate) (cs: PrivRegs) : Prop :=
  Inv st cs /\ mclean (st mstatus) /\ b2z (tb (st mstatus) 21) = r_tw cs.

Definition ms_ranges (cs: PrivRegs) : Prop :=
  0 <= r_mie cs < 2 /\ 0 <= r_mpie cs < 2 /\ 0 <= r_mpp cs < 4 /\ 0 <= r_mprv cs < 2 /\ 0 <= r_tw cs < 2.

Definition S6 (j: Z) : Prop := j = 3 \/ j = 7 \/ j = 11 \/ j = 12 \/ j = 17 \/ j = 21.

(** Fenêtre d'un champ de [n] bits décalé de [k] : le bit [j] de [x << k]. *)
Definition win (x k n j: Z) : bool := if (Z.leb k j && Z.ltb j (k + n))%bool then Z.testbit x (j - k) else false.

Lemma tb_win (x k n j: Z) : 0 <= k -> 0 <= n -> 0 <= x < 2 ^ n -> Z.testbit (Z.shiftl x k) j = win x k n j.
Proof.
  intros Hk Hn Hx. unfold win. rewrite tb_shl by lia.
  destruct (Z.leb k j && Z.ltb j (k + n))%bool eqn:E.
  - reflexivity.
  - apply andb_false_iff in E. destruct (Z_lt_dec (j - k) 0) as [A|A].
    + apply Z.testbit_neg_r. lia.
    + apply (tb_hi' x n (j - k)); [lia | lia |]. destruct E as [E|E].
      * apply Z.leb_gt in E. lia.
      * apply Z.ltb_ge in E. lia.
Qed.

Lemma win_hit (x k n j: Z) : k <= j < k + n -> win x k n j = Z.testbit x (j - k).
Proof. intros H. unfold win. assert (Z.leb k j && Z.ltb j (k + n) = true)%bool as ->. { apply andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt]; lia. } reflexivity. Qed.

Lemma win_miss (x k n j: Z) : (j < k \/ k + n <= j) -> win x k n j = false.
Proof. intros H. unfold win. assert (Z.leb k j && Z.ltb j (k + n) = false)%bool as ->. { apply andb_false_iff. destruct H as [H|H]; [left; apply Z.leb_gt; lia | right; apply Z.ltb_ge; lia]. } reflexivity. Qed.

Ltac evalwin := repeat (first [ rewrite win_hit by lia | rewrite win_miss by lia ]); rewrite ?Bool.orb_false_r.

Lemma gms_win (cs: PrivRegs) (j: Z) : ms_ranges cs -> 0 <= j < 32 ->
  Z.testbit (g_ms cs mod 2 ^ 32) j =
  (win (r_tw cs) 21 1 j || win (r_mprv cs) 17 1 j || win (r_mpp cs) 11 2 j || win (r_mpie cs) 7 1 j || win (r_mie cs) 3 1 j)%bool.
Proof.
  intros (R1 & R2 & R3 & R4 & R5) Hj. rewrite Z.mod_pow2_bits_low by lia. unfold g_ms.
  rewrite !Z.lor_spec.
  rewrite (tb_win (r_tw cs) 21 1 j) by (try lia; change (2 ^ 1) with 2; lia).
  rewrite (tb_win (r_mprv cs) 17 1 j) by (try lia; change (2 ^ 1) with 2; lia).
  rewrite (tb_win (r_mpp cs) 11 2 j) by (try lia; change (2 ^ 2) with 4; lia).
  rewrite (tb_win (r_mpie cs) 7 1 j) by (try lia; change (2 ^ 1) with 2; lia).
  rewrite (tb_win (r_mie cs) 3 1 j) by (try lia; change (2 ^ 1) with 2; lia).
  rewrite tb_shl by lia. rewrite (Z.testbit_neg_r 1 (j - 34)) by lia. rewrite Bool.orb_false_r. reflexivity.
Qed.

Lemma gms_other (cs: PrivRegs) (j: Z) : ms_ranges cs -> 0 <= j < 32 -> ~ S6 j -> Z.testbit (g_ms cs mod 2 ^ 32) j = false.
Proof.
  intros R Hj HS. rewrite (gms_win cs j R Hj). unfold S6 in HS. unfold win.
  assert (A: forall k n, (k = 3 \/ k = 7 \/ k = 11 \/ k = 17 \/ k = 21) -> (n = 1 \/ n = 2) -> (k = 11 -> n = 2) -> (k <> 11 -> n = 1) ->
    (Z.leb k j && Z.ltb j (k + n))%bool = true -> False).
  { intros k n Hk Hn H1 H2 E. apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia. }
  repeat match goal with |- context [if ?c then _ else _] =>
    let Hq := fresh "Hq" in destruct c eqn:Hq; [ exfalso; apply andb_prop in Hq as [P1 P2]; apply Z.leb_le in P1; apply Z.ltb_lt in P2; lia | ] end.
  reflexivity.
Qed.

(** Côté Sail : la lecture de [mstatus] (bit 24 remis à 0), bit par bit. *)
Lemma rd_bit (w: mword 64) (j: Z) : 0 <= j < 32 ->
  Z.testbit (uint (subrange_vec_dec (_update_Mstatus_SDT w ('b"0")) 31 0 : mword 32)) j
  = (if Z.eqb j 24 then false else tb w j).
Proof.
  intros Hj. rewrite uint_sub32. rewrite Z.shiftr_0_r. rewrite Z.mod_pow2_bits_low by lia.
  unfold _update_Mstatus_SDT. rewrite tb_upd_g by lia.
  destruct (Z.eq_dec j 24) as [->|N].
  - cbn [Z.leb Z.eqb].
    change (Z.leb 24 24 && Z.leb 24 24)%bool with true. cbv iota.
    transitivity (Z.testbit 0 (24 - 24)); [f_equal | reflexivity].
  - assert (Hf: (Z.leb 24 j && Z.leb j 24)%bool = false).
    { destruct (Z.leb 24 j) eqn:A; [|reflexivity]. destruct (Z.leb j 24) eqn:B; [|reflexivity].
      apply Z.leb_le in A, B. lia. }
    rewrite Hf. cbv iota. destruct (Z.eqb_spec j 24); [lia|]. reflexivity.
Qed.

Lemma rdms_S6 (st: sstate) (j: Z) : 0 <= j < 32 -> S6 j -> Z.testbit (uint (rdms st)) j = tb (st mstatus) j.
Proof.
  intros Hj HS. unfold rdms. rewrite rd_bit by lia. destruct (Z.eqb_spec j 24); [unfold S6 in HS; lia | reflexivity].
Qed.

Lemma rdms_off (st: sstate) (j: Z) : mclean (st mstatus) -> 0 <= j < 32 -> ~ S6 j -> Z.testbit (uint (rdms st)) j = false.
Proof.
  intros Hc Hj HS. unfold rdms. rewrite rd_bit by lia. destruct (Z.eqb_spec j 24); [reflexivity|].
  unfold S6 in HS. apply Hc; lia.
Qed.

Lemma b2z_tbit (b: bool) (x: Z) : b2z b = x -> Z.testbit x 0 = b.
Proof. intros H. destruct b; subst; reflexivity. Qed.

Lemma b2z_tbit2 (b0 b1: bool) (x: Z) : b2z b0 + 2 * b2z b1 = x -> Z.testbit x 0 = b0 /\ Z.testbit x 1 = b1.
Proof. intros H. destruct b0, b1; cbn [b2z] in H; subst; split; reflexivity. Qed.

Lemma tbit_b2z (b: bool) (x: Z) : 0 <= x < 2 -> Z.testbit x 0 = b -> b2z b = x.
Proof.
  intros R H. assert (Hx: x = 0 \/ x = 1) by lia. destruct Hx as [Hx|Hx]; subst x; destruct b; cbn [b2z]; try reflexivity; discriminate.
Qed.

Lemma tbit2_b2z (b0 b1: bool) (x: Z) : 0 <= x < 4 -> Z.testbit x 0 = b0 -> Z.testbit x 1 = b1 -> b2z b0 + 2 * b2z b1 = x.
Proof.
  intros R H0 H1. assert (Hx: x = 0 \/ x = 1 \/ x = 2 \/ x = 3) by lia. destruct Hx as [Hx|[Hx|[Hx|Hx]]]; subst x;
    destruct b0, b1; cbn [b2z]; try reflexivity; discriminate.
Qed.

Lemma S6_dec (j: Z) : S6 j \/ ~ S6 j. Proof. unfold S6. lia. Qed.

Lemma tblM_of_bits (st: sstate) (cs: PrivRegs) : mclean (st mstatus) -> ms_ranges cs -> mst_rel st cs ->
  b2z (tb (st mstatus) 21) = r_tw cs -> csr_rel csr_tblM st cs.
Proof.
  intros Hc R (M3 & M7 & Mp & M17) Mtw e [<-|[]]. unfold e_ms. cbn [fst snd].
  apply Z.bits_inj'. intros j Hj.
  destruct (Z_lt_dec j 32) as [L|L].
  - destruct (Z_le_dec 0 j) as [_|]; [|lia].
    destruct (S6_dec j) as [HS|HS].
    + rewrite (rdms_S6 st j ltac:(lia) HS). rewrite (gms_win cs j R ltac:(lia)).
      destruct HS as [Hs|[Hs|[Hs|[Hs|[Hs|Hs]]]]]; subst j;
        [ evalwin; symmetry; exact (b2z_tbit _ _ M3)
        | evalwin; symmetry; exact (b2z_tbit _ _ M7)
        | evalwin; symmetry; exact (proj1 (b2z_tbit2 _ _ _ Mp))
        | evalwin; symmetry; exact (proj2 (b2z_tbit2 _ _ _ Mp))
        | evalwin; symmetry; exact (b2z_tbit _ _ M17)
        | evalwin; symmetry; exact (b2z_tbit _ _ Mtw) ].
    + rewrite (rdms_off st j Hc ltac:(lia) HS). symmetry. exact (gms_other cs j R ltac:(lia) HS).
  - pose proof (uint_range32 (rdms st)) as Ru. rewrite (tb_hi' _ 32 j) by lia.
    rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma bits_of_tblM (st: sstate) (cs: PrivRegs) : mclean (st mstatus) -> ms_ranges cs -> csr_rel csr_tblM st cs ->
  mst_rel st cs /\ b2z (tb (st mstatus) 21) = r_tw cs.
Proof.
  intros Hc R H. pose proof (H e_ms (or_introl eq_refl)) as E. unfold e_ms in E. cbn [fst snd] in E.
  pose proof R as (R1 & R2 & R3 & R4 & R5).
  assert (Hb: forall j, 0 <= j < 32 -> S6 j -> tb (st mstatus) j = Z.testbit (g_ms cs mod 2 ^ 32) j).
  { intros j Hj HS. rewrite <- (rdms_S6 st j Hj HS), E. reflexivity. }
  assert (H3: tb (st mstatus) 3 = Z.testbit (r_mie cs) 0) by (rewrite (Hb 3 ltac:(lia) ltac:(unfold S6; lia)), (gms_win cs 3 R ltac:(lia)); evalwin; reflexivity).
  assert (H7: tb (st mstatus) 7 = Z.testbit (r_mpie cs) 0) by (rewrite (Hb 7 ltac:(lia) ltac:(unfold S6; lia)), (gms_win cs 7 R ltac:(lia)); evalwin; reflexivity).
  assert (H11: tb (st mstatus) 11 = Z.testbit (r_mpp cs) 0) by (rewrite (Hb 11 ltac:(lia) ltac:(unfold S6; lia)), (gms_win cs 11 R ltac:(lia)); evalwin; reflexivity).
  assert (H12: tb (st mstatus) 12 = Z.testbit (r_mpp cs) 1) by (rewrite (Hb 12 ltac:(lia) ltac:(unfold S6; lia)), (gms_win cs 12 R ltac:(lia)); evalwin; reflexivity).
  assert (H17: tb (st mstatus) 17 = Z.testbit (r_mprv cs) 0) by (rewrite (Hb 17 ltac:(lia) ltac:(unfold S6; lia)), (gms_win cs 17 R ltac:(lia)); evalwin; reflexivity).
  assert (H21: tb (st mstatus) 21 = Z.testbit (r_tw cs) 0) by (rewrite (Hb 21 ltac:(lia) ltac:(unfold S6; lia)), (gms_win cs 21 R ltac:(lia)); evalwin; reflexivity).
  split.
  - refine (conj _ (conj _ (conj _ _))).
    + apply tbit_b2z; [lia | symmetry; exact H3].
    + apply tbit_b2z; [lia | symmetry; exact H7].
    + apply tbit2_b2z; [lia | symmetry; exact H11 | symmetry; exact H12].
    + apply tbit_b2z; [lia | symmetry; exact H17].
  - apply tbit_b2z; [lia | symmetry; exact H21].
Qed.

Lemma b2z_range (b: bool) : 0 <= b2z b <= 1. Proof. destruct b; cbn [b2z]; lia. Qed.

Lemma ms_ranges_of_invM (st: sstate) (cs: PrivRegs) : InvM st cs -> ms_ranges cs.
Proof.
  intros ((H1 & (M3 & M7 & Mp & M17) & H3 & H4 & H5 & H6) & Hc & Mtw).
  pose proof (b2z_range (tb (st mstatus) 3)) as B3. pose proof (b2z_range (tb (st mstatus) 7)) as B7.
  pose proof (b2z_range (tb (st mstatus) 11)) as B11. pose proof (b2z_range (tb (st mstatus) 12)) as B12.
  pose proof (b2z_range (tb (st mstatus) 17)) as B17. pose proof (b2z_range (tb (st mstatus) 21)) as B21.
  unfold ms_ranges. lia.
Qed.

Lemma invM_tblM (st: sstate) (cs: PrivRegs) : InvM st cs -> csr_rel csr_tblM st cs.
Proof.
  intros H. pose proof (ms_ranges_of_invM st cs H) as R. destruct H as ((H1 & H2 & H3 & H4 & H5 & H6) & Hc & Mtw).
  exact (tblM_of_bits st cs Hc R H2 Mtw).
Qed.
