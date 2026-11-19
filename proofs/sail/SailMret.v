(** * MRET : Sail contre spécification (briques)

    Briques de l'équivalence de [MRET] : effets de [execute_MRET] côté Sail, calculs de bits de [mstatus] (64 bits). *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List Bool.
From Stdlib Require Import btauto.Btauto.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailDecode.
Import Defs.
Local Open Scope Z_scope.

Lemma tb_hi' (v K j: Z) : 0 <= K -> 0 <= v < 2 ^ K -> K <= j -> Z.testbit v j = false.
Proof.
  intros HK Hv Hj. rewrite <- (Z.mod_small v (2 ^ K)) by lia. apply Z.mod_pow2_bits_high. lia.
Qed.

(** Bits d'un mot de 64 bits après [update_subrange_vec_dec]. *)
Lemma tb_upd (w: mword 64) (m o: Z) (b: mword (m - (o - 1))) (j: Z) : 0 <= o -> o <= m -> m < 64 -> 0 <= j ->
  Z.testbit (uint (update_subrange_vec_dec w m o b)) j
  = if (Z.leb o j && Z.leb j m)%bool then Z.testbit (uint b) (j - o) else Z.testbit (uint w) j.
Proof.
  intros Ho Hm Hn Hj. rewrite uint_update_sub by lia.
  pose proof (uint_range b) as Rb. specialize (Rb ltac:(lia)).
  rewrite Z.lor_spec, Z.land_spec, tb_lnot by lia. rewrite tb_shl by lia. rewrite tb_shl by lia. rewrite tb_ones_t by lia.
  destruct (Z_lt_dec j o) as [A|A].
  - simp_cmp. rewrite (Z.testbit_neg_r (uint b) (j - o)) by lia. cbn. btauto.
  - destruct (Z_le_dec j m) as [B|B].
    + simp_cmp. cbn. btauto.
    + simp_cmp. rewrite (tb_hi' (uint b) (m - (o - 1)) (j - o)) by lia. cbn. btauto.
Qed.

Lemma ce_U (st: sstate) : st misa = misa_coeur -> run (currentlyEnabled Ext_U) st = Some (true, st).
Proof. intros H. unfold misa_coeur in H. cbv. rewrite H. vm_compute. reflexivity. Qed.

Lemma ce_Smdbltrp : currentlyEnabled Ext_Smdbltrp = returnM false.
Proof. reflexivity. Qed.
Lemma hs_Zicfilp : hartSupports Ext_Zicfilp = returnM false.
Proof. reflexivity. Qed.
Lemma hs_Sdtrig : hartSupports Ext_Sdtrig = returnM false.
Proof. reflexivity. Qed.
Lemma ce_H : currentlyEnabled Ext_H = returnM false.
Proof. reflexivity. Qed.

Lemma run_long_cb w st : run (long_csr_write_callback "mstatus" "mstatush" w) st = Some (tt, st).
Proof. reflexivity. Qed.
Lemma run_xret_mod (a b: Privilege) st : run (xret_modifies_vsstatus a b) st = Some (false, st).
Proof. unfold xret_modifies_vsstatus. rewrite ce_H. reflexivity. Qed.
Lemma run_xret_clear (a b: Privilege) st : run (xret_clear_dbltrp a b) st = Some (tt, st).
Proof. unfold xret_clear_dbltrp. rewrite ce_Smdbltrp. reflexivity. Qed.

(** Tranche hors de la zone mise à jour : inchangée. *)
Lemma sub_upd_out (w: mword 64) (m o: Z) (b: mword (m - (o - 1))) (hi lo: Z) :
  0 <= o -> o <= m -> m < 64 -> 0 <= lo -> lo <= hi -> hi < 64 -> (hi < o \/ m < lo) ->
  uint (subrange_vec_dec (update_subrange_vec_dec w m o b) hi lo) = uint (subrange_vec_dec w hi lo).
Proof.
  intros Ho Hm Hn Hlo Hh Hh64 Hout. rewrite !uint_subrange by lia.
  apply Z.bits_inj'. intros j Hj. rewrite !tb_wrap by lia. rewrite !tb_shr_t by lia.
  destruct (Z.leb 0 j && Z.ltb j (hi - lo + 1))%bool eqn:E; [|reflexivity].
  apply andb_prop in E as [E1 E2]. rewrite Z.ltb_lt in E2. rewrite Z.leb_le in E1.
  rewrite tb_upd by lia.
  destruct (Z.leb o (j + lo) && Z.leb (j + lo) m)%bool eqn:E3; [|reflexivity].
  apply andb_prop in E3 as [E4 E5]. rewrite Z.leb_le in E4, E5. lia.
Qed.

Lemma eq_vec_uint {n} (x y: mword n) : eq_vec x y = Z.eqb (uint x) (uint y).
Proof.
  destruct (eq_vec x y) eqn:E.
  - apply eq_vec_true_iff in E. subst y. symmetry. apply Z.eqb_refl.
  - symmetry. apply Z.eqb_neq. intros H. apply eq_vec_false_iff in E. apply E. apply mw_ext_gen. exact H.
Qed.

Lemma run_read_mstatus_bind {A} (f: mword 64 -> monad exception A) (st: sstate) : run (read_reg mstatus >>= f) st = run (f (st mstatus)) st.
Proof. rewrite run_bind. reflexivity. Qed.

Lemma run_write_mstatus_bind0 {A} (v: mword 64) (n: monad exception A) (st: sstate) :
  run (write_reg mstatus v >> n) st = run n (supd st mstatus v).
Proof. apply (run_write_reg_bind0 mstatus v n st). Qed.

Lemma run_assoc_read_mstatus {A B} (g: mword 64 -> monad exception A) (f: A -> monad exception B) (st: sstate) :
  run ((read_reg mstatus >>= g) >>= f) st = run (g (st mstatus) >>= f) st.
Proof. rewrite run_bind, run_read_mstatus_bind, run_bind. reflexivity. Qed.

Lemma run_assoc_write {A B} (r: register) (v: Arch.reg_type r) (m: monad exception A) (f: A -> monad exception B) (st: sstate) :
  run ((write_reg r v >> m) >>= f) st = run (m >>= f) (supd st r v).
Proof. rewrite run_bind, run_bind0, run_bind. reflexivity. Qed.

Ltac sstep := first [ rewrite run_assoc_write | rewrite run_read_reg_bind | rewrite run_read_mstatus_bind | rewrite run_write_mstatus_bind0 | rewrite run_write_reg_bind0 ];
  repeat (first [ rewrite supd_same | rewrite supd_other by discriminate ]).

(** [MPP] et [MPV] après les deux premières mises à jour (bits 3 et 7). *)
Lemma mpp_chain (w: mword 64) a b :
  uint (_get_Mstatus_MPP (update_subrange_vec_dec (update_subrange_vec_dec w 3 3 a) 7 7 b)) = uint (_get_Mstatus_MPP w).
Proof.
  unfold _get_Mstatus_MPP. rewrite (sub_upd_out _ 7 7 _ 12 11) by lia. rewrite (sub_upd_out _ 3 3 _ 12 11) by lia. reflexivity.
Qed.

Lemma mpv_chain (w: mword 64) a b :
  uint (_get_Mstatus_MPV (update_subrange_vec_dec (update_subrange_vec_dec w 3 3 a) 7 7 b)) = uint (_get_Mstatus_MPV w).
Proof.
  unfold _get_Mstatus_MPV. rewrite (sub_upd_out _ 7 7 _ 39 39) by lia. rewrite (sub_upd_out _ 3 3 _ 39 39) by lia. reflexivity.
Qed.

Lemma pbf_user (x: mword 2) (y: mword 1) st : uint x = 0 -> uint y = 0 ->
  run (privLevel_bits_forwards (x, y)) st = Some (User, st).
Proof.
  intros Hx Hy. assert (X: x = (('b"00") : mword 2)) by (apply mw_ext_gen; rewrite Hx; vm_compute; reflexivity).
  assert (Y: y = (('b"0") : mword 1)) by (apply mw_ext_gen; rewrite Hy; vm_compute; reflexivity).
  subst. vm_compute. reflexivity.
Qed.

Lemma ce_Ssdbltrp : currentlyEnabled Ext_Ssdbltrp = returnM false.
Proof. reflexivity. Qed.


Lemma run_set_next_pc (pc: mword 32) {A} (n: monad exception A) (st: sstate) :
  run (set_next_pc pc >> n) st = run n (supd st nextPC pc).
Proof. unfold set_next_pc. cbv zeta. rewrite run_bind0. cbn. reflexivity. Qed.

Lemma run_ret_bind {A B} (a: A) (f: A -> monad exception B) st : run (returnM a >>= f) st = run (f a) st.
Proof. rewrite run_bind, run_ret. reflexivity. Qed.

Lemma run_rd (r: register) (st: sstate) : run (read_reg r) st = Some (st r, st).
Proof. reflexivity. Qed.
Lemma run_rd64 (st: sstate) : run (read_reg mstatus : monad exception (mword 64)) st = Some (st mstatus, st).
Proof. reflexivity. Qed.
Lemma run_wr (r: register) (v: Arch.reg_type r) (st: sstate) : run (write_reg r v) st = Some (tt, supd st r v).
Proof. reflexivity. Qed.

Ltac supsimp := repeat (first [ rewrite supd_same | rewrite supd_other by discriminate ]).
Ltac go := repeat (first [ rewrite run_bind | rewrite run_bind0 | rewrite run_rd | rewrite run_rd64 | rewrite run_wr | rewrite run_ret
                         | rewrite run_xret_clear | rewrite run_xret_mod | rewrite run_long_cb | rewrite hs_Zicfilp | rewrite hs_Sdtrig ];
                    cbv beta iota; supsimp).

Lemma gn_user : generic_neq User Machine = true.
Proof. reflexivity. Qed.
Lemma gcpe : get_config_print_exception tt = false.
Proof. reflexivity. Qed.

Lemma run_read_mstatus_fn (st: sstate) : run (read_mstatus tt) st = Some (_update_Mstatus_SDT (st mstatus) (('b"0") : mword 1), st).
Proof.
  unfold read_mstatus. rewrite run_bind, run_rd64, ce_Ssdbltrp, run_bind, run_ret. cbv iota. reflexivity.
Qed.

Lemma run_prepare_xret (st: sstate) : run (prepare_xret_target Machine) st = Some (apc (st mepc), st).
Proof. unfold prepare_xret_target. exact (run_get_xepc st). Qed.

Lemma run_snp (pc: mword 32) st : run (set_next_pc pc) st = Some (tt, supd st nextPC pc).
Proof. unfold set_next_pc. cbv zeta. rewrite run_bind0. cbn. reflexivity. Qed.

Lemma pbf_mach (x: mword 2) (y: mword 1) st : uint x = 3 -> uint y = 0 ->
  run (privLevel_bits_forwards (x, y)) st = Some (Machine, st).
Proof.
  intros Hx Hy. assert (X: x = (('b"11") : mword 2)) by (apply mw_ext_gen; rewrite Hx; vm_compute; reflexivity).
  assert (Y: y = (('b"0") : mword 1)) by (apply mw_ext_gen; rewrite Hy; vm_compute; reflexivity).
  subst. vm_compute. reflexivity.
Qed.

Lemma gn_mach : generic_neq Machine Machine = false.
Proof. reflexivity. Qed.

Definition mret_ms_U (w: mword 64) : mword 64 :=
  update_subrange_vec_dec
    (update_subrange_vec_dec
       (update_subrange_vec_dec
          (update_subrange_vec_dec (update_subrange_vec_dec w 3 3 (_get_Mstatus_MPIE w)) 7 7 (('b"1") : mword 1))
          12 11 (privLevel_to_bits User))
       39 39 (('b"0") : mword 1))
    17 17 (('b"0") : mword 1).

Lemma run_MRET_U (st: sstate) : st cur_privilege = Machine -> st misa = misa_coeur ->
  uint (_get_Mstatus_MPP (st mstatus)) = 0 -> uint (_get_Mstatus_MPV (st mstatus)) = 0 ->
  exists st', run (execute_MRET tt) st = Some (RETIRE_SUCCESS, st')
    /\ st' mstatus = mret_ms_U (st mstatus) /\ st' cur_privilege = User /\ st' nextPC = apc (st mepc)
    /\ forall r : register, r <> mstatus -> r <> cur_privilege -> r <> nextPC -> st' r = st r.
Proof.
  intros Hp Hm H0 Hv. eexists. split.
  - unfold execute_MRET.
    go. rewrite Hp.
    assert (E1: generic_neq Machine Machine = false) by reflexivity. rewrite E1.
    assert (E2: ext_check_xret_priv Machine = true) by reflexivity. rewrite E2.
    assert (E3: not true = false) by reflexivity. rewrite E3. cbv iota.
    go.
    match goal with |- context [eq_vec ?a ?b] =>
      assert (Ec: eq_vec a b = false) by (rewrite eq_vec_uint, mpp_chain, H0; reflexivity); rewrite Ec end.
    cbv iota. go.
    rewrite pbf_user by (try rewrite mpp_chain; try rewrite mpv_chain; assumption). cbv iota. go.
    rewrite ce_U by (supsimp; exact Hm). cbv iota. go.
    rewrite gn_user. cbv iota. go.
    rewrite run_read_mstatus_fn. cbv iota. go.
    rewrite gcpe. cbv iota. go.
    rewrite run_prepare_xret. cbv iota. go.
    rewrite run_snp. cbv iota. go.
    reflexivity.
  - repeat split.
    + supsimp. reflexivity.
    + supsimp. reflexivity.
    + supsimp. reflexivity.
    + intros r Hr1 Hr2 Hr3. repeat (first [ rewrite supd_other by (apply not_eq_sym; assumption) ]). reflexivity.
Qed.

Definition mret_ms_M (w: mword 64) : mword 64 :=
  update_subrange_vec_dec
    (update_subrange_vec_dec
       (update_subrange_vec_dec (update_subrange_vec_dec w 3 3 (_get_Mstatus_MPIE w)) 7 7 (('b"1") : mword 1))
       12 11 (privLevel_to_bits User))
    39 39 (('b"0") : mword 1).

Lemma run_MRET_M (st: sstate) : st cur_privilege = Machine -> st misa = misa_coeur ->
  uint (_get_Mstatus_MPP (st mstatus)) = 3 ->
  exists st', run (execute_MRET tt) st = Some (RETIRE_SUCCESS, st')
    /\ st' mstatus = mret_ms_M (st mstatus) /\ st' cur_privilege = Machine /\ st' nextPC = apc (st mepc)
    /\ forall r : register, r <> mstatus -> r <> cur_privilege -> r <> nextPC -> st' r = st r.
Proof.
  intros Hp Hm H3. eexists. split.
  - unfold execute_MRET.
    go. rewrite Hp.
    assert (E1: generic_neq Machine Machine = false) by reflexivity. rewrite E1.
    assert (E2: ext_check_xret_priv Machine = true) by reflexivity. rewrite E2.
    assert (E3: not true = false) by reflexivity. rewrite E3. cbv iota.
    go.
    match goal with |- context [eq_vec ?a ?b] =>
      assert (Ec: eq_vec a b = true) by (rewrite eq_vec_uint, mpp_chain, H3; reflexivity); rewrite Ec end.
    cbv iota. go.
    rewrite pbf_mach by (try rewrite mpp_chain; try (vm_compute; reflexivity); assumption). cbv iota. go.
    rewrite ce_U by (supsimp; exact Hm). cbv iota. go.
    rewrite gn_mach. cbv iota. go.
    rewrite run_read_mstatus_fn. cbv iota. go.
    rewrite gcpe. cbv iota. go.
    rewrite run_prepare_xret. cbv iota. go.
    rewrite run_snp. cbv iota. go.
    reflexivity.
  - repeat split.
    + supsimp. reflexivity.
    + supsimp. reflexivity.
    + supsimp. reflexivity.
    + intros r Hr1 Hr2 Hr3. repeat (first [ rewrite supd_other by (apply not_eq_sym; assumption) ]). reflexivity.
Qed.
