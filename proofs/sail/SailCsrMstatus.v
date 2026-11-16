Set Default Timeout 600.
From Stdlib Require Import ZArith Lia List Bool.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute
  riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import processor.PrivPlatform.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailDecode Aizelin.Sail.SailMret Aizelin.Sail.SailReset Aizelin.Sail.SailIllegalSail
  Aizelin.Sail.SailTrap Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailMretBits Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrapEq.
Import Defs.
Local Open Scope Z_scope.

Lemma ce_Ssdbltrp' : currentlyEnabled Ext_Ssdbltrp = returnM false. Proof. reflexivity. Qed.
Lemma ce_S' : currentlyEnabled Ext_S = returnM false. Proof. reflexivity. Qed.
Lemma ce_H' : currentlyEnabled Ext_H = returnM false. Proof. reflexivity. Qed.
Lemma vms : virtual_memory_supported tt = returnM false. Proof. reflexivity. Qed.
Lemma hs_zicfilp' : hartSupports Ext_Zicfilp = returnM false. Proof. reflexivity. Qed.

Lemma run_hnp (st: sstate) (m: mword 2) : st misa = misa_coeur ->
  run (have_nominal_privLevel m) st = Some ((Z.eqb (uint m) 0 || Z.eqb (uint m) 3)%bool, st).
Proof.
  intros Hm. unfold have_nominal_privLevel. cbv zeta.
  assert (u0: uint (('b"00") : mword 2) = 0) by (vm_compute; reflexivity).
  assert (u1: uint (('b"01") : mword 2) = 1) by (vm_compute; reflexivity).
  assert (u2: uint (('b"10") : mword 2) = 2) by (vm_compute; reflexivity).
  rewrite !SailMret.eq_vec_uint, u0, u1, u2.
  pose proof (uint_range m) as R. specialize (R ltac:(lia)). change (2 ^ 2) with 4 in R.
  assert (H4: uint m = 0 \/ uint m = 1 \/ uint m = 2 \/ uint m = 3) by lia.
  destruct H4 as [H|[H|[H|H]]]; rewrite H; cbn [Z.eqb]; cbv iota.
  - exact (ce_U st Hm).
  - rewrite ce_S'. reflexivity.
  - reflexivity.
  - reflexivity.
Qed.

Lemma run_lowest (st: sstate) : st misa = misa_coeur -> run (lowest_supported_privLevel tt) st = Some (User, st).
Proof. intros Hm. unfold lowest_supported_privLevel. rewrite run_bind, (ce_U st Hm). cbv iota. rewrite run_ret. reflexivity. Qed.

(* Résultat pur de legalize_mstatus : extensions S, H, Smdbltrp, Ssdbltrp, Zicfilp absentes, U présente. *)
Definition legal_o1 (o v : mword 64) (m : mword 2) : mword 64 :=
  let v := Mk_Mstatus v in
     _update_Mstatus_SIE
       ((_update_Mstatus_MIE
           ((_update_Mstatus_SPIE
               ((_update_Mstatus_MPIE
                   ((_update_Mstatus_SPP
                       ((_update_Mstatus_MPP
                           ((_update_Mstatus_VS
                               ((_update_Mstatus_FS
                                   ((_update_Mstatus_XS
                                       ((_update_Mstatus_MPRV
                                           ((_update_Mstatus_SUM
                                               ((_update_Mstatus_MXR
                                                   ((_update_Mstatus_TVM
                                                       ((_update_Mstatus_TW
                                                           ((_update_Mstatus_TSR
                                                               ((_update_Mstatus_SPELP
                                                                   ((_update_Mstatus_SDT
                                                                       ((_update_Mstatus_GVA
                                                                           ((_update_Mstatus_MPV
                                                                               ((_update_Mstatus_MPELP
                                                                                   ((_update_Mstatus_MDT
                                                                                       (o) ('b"0")))
                                                                                   ('b"0"))) ('b"0")))
                                                                           ('b"0"))) ('b"0"))) ('b"0")))
                                                               ('b"0"))) (_get_Mstatus_TW v))) ('b"0"))) ('b"0")))
                                               ('b"0"))) (_get_Mstatus_MPRV v))) ((extStatus_map_forwards (Off)))))
                                   ((legalize_extStatus (plat_mstatus_legal_fs)
                                       ((_get_Mstatus_FS (v)))))))
                               ((legalize_extStatus (plat_mstatus_legal_vs) ((_get_Mstatus_VS (v)))))))
                           (m))) ('b"0"))) ((_get_Mstatus_MPIE (v))))) ('b"0"))) (_get_Mstatus_MIE v)))
       ('b"0").

Definition dirtyf (o : mword 64) : bool :=
     orb ((generic_eq ((extStatus_map_backwards ((_get_Mstatus_FS (o))))) (Dirty)))
       ((orb ((generic_eq ((extStatus_map_backwards ((_get_Mstatus_XS (o))))) (Dirty)))
           ((generic_eq ((extStatus_map_backwards ((_get_Mstatus_VS (o))))) (Dirty))))).

Definition legal_pure (o v : mword 64) (m : mword 2) : mword 64 :=
  let o1 := legal_o1 o v m in _update_Mstatus_SD o1 (bool_to_bit (dirtyf o1)).

Lemma run_leg (st: sstate) (o v: mword 64) : st misa = misa_coeur ->
  run (legalize_mstatus o v) st =
  Some (legal_pure o v (if (Z.eqb (uint (_get_Mstatus_MPP v)) 0 || Z.eqb (uint (_get_Mstatus_MPP v)) 3)%bool
                        then _get_Mstatus_MPP v else privLevel_to_bits User), st).
Proof.
  intros Hm. unfold legalize_mstatus. cbv [Mk_Mstatus].
  repeat (first [ rewrite run_bind | rewrite run_ret | rewrite ce_Smdbltrp | rewrite hs_zicfilp' | rewrite ce_H' | rewrite ce_Ssdbltrp'
                | rewrite ce_S' | rewrite vms | rewrite and_ff' | rewrite (ce_U st Hm) | rewrite (run_hnp st _ Hm) ]; cbv beta iota).
  destruct ((Z.eqb (uint (_get_Mstatus_MPP v)) 0 || Z.eqb (uint (_get_Mstatus_MPP v)) 3)%bool) eqn:Hc.
  - cbv iota. rewrite run_ret. cbv beta iota.
    repeat (first [ rewrite run_bind | rewrite run_ret | rewrite ce_Smdbltrp | rewrite hs_zicfilp' | rewrite ce_H' | rewrite ce_Ssdbltrp'
                | rewrite ce_S' | rewrite vms | rewrite and_ff' | rewrite (ce_U st Hm) ]; cbv beta iota).
    reflexivity.
  - cbv iota. rewrite run_bind, (run_lowest st Hm). cbv beta iota. rewrite run_ret. cbv beta iota.
    repeat (first [ rewrite run_bind | rewrite run_ret | rewrite ce_Smdbltrp | rewrite hs_zicfilp' | rewrite ce_H' | rewrite ce_Ssdbltrp'
                | rewrite ce_S' | rewrite vms | rewrite and_ff' | rewrite (ce_U st Hm) ]; cbv beta iota).
    reflexivity.
Qed.

(** ** Bits du résultat *)

Lemma tb_unf (w: mword 64) (j: Z) : tb w j = Z.testbit (uint w) j. Proof. reflexivity. Qed.

Lemma b0_tb (w: mword 64) (k: Z) : 0 <= k -> k < 64 -> Z.testbit (uint (subrange_vec_dec w k k)) 0 = tb w k.
Proof. exact (tb_sub1 w k). Qed.

Lemma z1_0 : Z.testbit (uint (('b"0") : mword 1)) 0 = false. Proof. vm_compute. reflexivity. Qed.

Ltac leg_unfold := unfold legal_pure, legal_o1, dirtyf, Mk_Mstatus; cbv zeta;
  cbv [_update_Mstatus_SD _update_Mstatus_SIE _update_Mstatus_MIE _update_Mstatus_SPIE _update_Mstatus_MPIE _update_Mstatus_SPP
       _update_Mstatus_MPP _update_Mstatus_VS _update_Mstatus_FS _update_Mstatus_XS _update_Mstatus_MPRV _update_Mstatus_SUM
       _update_Mstatus_MXR _update_Mstatus_TVM _update_Mstatus_TW _update_Mstatus_TSR _update_Mstatus_SPELP _update_Mstatus_SDT
       _update_Mstatus_GVA _update_Mstatus_MPV _update_Mstatus_MPELP _update_Mstatus_MDT].

Ltac simp_ifs := repeat (match goal with |- context [if ?c then _ else _] =>
    let r := eval vm_compute in c in
    match r with true => idtac | false => idtac end; change c with r; cbv iota end).

Ltac leg_bit := leg_unfold; unfold tb; repeat (rewrite tb_upd_g by lia); simp_ifs.

Lemma leg_b3 (o v: mword 64) (m: mword 2) : tb (legal_pure o v m) 3 = tb v 3.
Proof. leg_bit. exact (tb_sub1 v 3 ltac:(lia) ltac:(lia)). Qed.
Lemma leg_b7 (o v: mword 64) (m: mword 2) : tb (legal_pure o v m) 7 = tb v 7.
Proof. leg_bit. exact (tb_sub1 v 7 ltac:(lia) ltac:(lia)). Qed.
Lemma leg_b17 (o v: mword 64) (m: mword 2) : tb (legal_pure o v m) 17 = tb v 17.
Proof. leg_bit. exact (tb_sub1 v 17 ltac:(lia) ltac:(lia)). Qed.
Lemma leg_b21 (o v: mword 64) (m: mword 2) : tb (legal_pure o v m) 21 = tb v 21.
Proof. leg_bit. exact (tb_sub1 v 21 ltac:(lia) ltac:(lia)). Qed.
Lemma leg_b11 (o v: mword 64) (m: mword 2) : tb (legal_pure o v m) 11 = Z.testbit (uint m) 0.
Proof. leg_bit. reflexivity. Qed.
Lemma leg_b12 (o v: mword 64) (m: mword 2) : tb (legal_pure o v m) 12 = Z.testbit (uint m) 1.
Proof. leg_bit. reflexivity. Qed.

(** ** Écart nommé : [mstatus.MPP] écrit à 1 ou 2

    Le modèle Sail légalise [MPP] par [have_nominal_privLevel] : une valeur qui n'est pas un mode supporté (ici 0 = U ou
    3 = M) devient le mode le plus bas supporté, User (00).  La spécification ([set_mpp], PrivPlatform.v) et le matériel
    (patch Kami 0007, [rv32NwMppm]) gardent l'ancienne valeur.  L'ISA (WARL) permet les deux. *)

Lemma legalize_mpp_to_user (st: sstate) (o v: mword 64) : st misa = misa_coeur ->
  (uint (_get_Mstatus_MPP v) = 1 \/ uint (_get_Mstatus_MPP v) = 2) ->
  exists w, run (legalize_mstatus o v) st = Some (w, st) /\ tb w 11 = false /\ tb w 12 = false.
Proof.
  intros Hm Hv. rewrite (run_leg st o v Hm).
  assert (Hc: (Z.eqb (uint (_get_Mstatus_MPP v)) 0 || Z.eqb (uint (_get_Mstatus_MPP v)) 3)%bool = false)
    by (destruct Hv as [H|H]; rewrite H; reflexivity).
  rewrite Hc. eexists. split; [reflexivity|]. rewrite leg_b11, leg_b12.
  assert (Hu: uint (privLevel_to_bits User) = 0) by (vm_compute; reflexivity).
  rewrite Hu. split; apply Z.bits_0.
Qed.

Lemma spec_set_mpp_keeps (cs: PrivRegs) (x: Z) : x <> 0 -> x <> 3 -> set_mpp cs x = cs.
Proof.
  intros H0 H3. unfold set_mpp. destruct (Z.eqb_spec x 0); [lia|]. destruct (Z.eqb_spec x 3); [lia|]. reflexivity.
Qed.

(** Exemple : [MPP] vaut 3 et on écrit 1 : Sail range 00, la spécification garde 3. *)
Lemma mpp_discrepancy (st: sstate) (o v: mword 64) (cs: PrivRegs) : st misa = misa_coeur ->
  uint (_get_Mstatus_MPP v) = 1 -> r_mpp cs = 3 ->
  (exists w, run (legalize_mstatus o v) st = Some (w, st) /\ tb w 11 = false /\ tb w 12 = false)
  /\ r_mpp (set_mpp cs 1) = 3.
Proof.
  intros Hm Hv Hc. split.
  - apply legalize_mpp_to_user; [exact Hm | left; exact Hv].
  - rewrite (spec_set_mpp_keeps cs 1) by lia. exact Hc.
Qed.

(** ** Propreté de [mstatus] : seuls les bits MIE (3), MPIE (7), MPP (11, 12), MPRV (17) et TW (21) peuvent être non nuls *)

Definition mclean (w: mword 64) : Prop :=
  forall j, 0 <= j < 64 -> j <> 3 -> j <> 7 -> j <> 11 -> j <> 12 -> j <> 17 -> j <> 21 -> tb w j = false.

Lemma z1_zero_bit (k: Z) : Z.testbit (uint (('b"0") : mword 1)) k = false.
Proof. assert (U: uint (('b"0") : mword 1) = 0) by (vm_compute; reflexivity). rewrite U. apply Z.bits_0. Qed.

Ltac true_leaf :=
  match goal with
  | E : (_ && _)%bool = true |- _ =>
      apply andb_prop in E; destruct E as [F1 F2]; rewrite Z.leb_le in F1, F2;
      first [ exfalso; lia
            | match goal with |- Z.testbit ?a ?k = false =>
                transitivity (Z.testbit 0 k); [ f_equal; vm_compute; reflexivity | apply Z.bits_0 ] end ]
  end.

Lemma leg_o1_clean (o v: mword 64) (m: mword 2) : mclean o ->
  forall j, 0 <= j < 64 -> j <> 3 -> j <> 7 -> j <> 11 -> j <> 12 -> j <> 17 -> j <> 21 -> tb (legal_o1 o v m) j = false.
Proof.
  intros Ho j Hj H3 H7 H11 H12 H17 H21.
  unfold legal_o1, Mk_Mstatus; cbv zeta.
  cbv [_update_Mstatus_SIE _update_Mstatus_MIE _update_Mstatus_SPIE _update_Mstatus_MPIE _update_Mstatus_SPP
       _update_Mstatus_MPP _update_Mstatus_VS _update_Mstatus_FS _update_Mstatus_XS _update_Mstatus_MPRV _update_Mstatus_SUM
       _update_Mstatus_MXR _update_Mstatus_TVM _update_Mstatus_TW _update_Mstatus_TSR _update_Mstatus_SPELP _update_Mstatus_SDT
       _update_Mstatus_GVA _update_Mstatus_MPV _update_Mstatus_MPELP _update_Mstatus_MDT].
  unfold tb. repeat (rewrite tb_upd_g by lia).
  repeat (match goal with |- context [if ?c then _ else _] => let E := fresh "E" in destruct c eqn:E; [ true_leaf | ] end).
  exact (Ho j ltac:(lia) H3 H7 H11 H12 H17 H21).
Qed.

Lemma uint_sub_zero (w: mword 64) (hi lo: Z) : 0 <= lo -> lo <= hi -> hi < 64 ->
  (forall j, lo <= j <= hi -> tb w j = false) -> uint (subrange_vec_dec w hi lo) = 0.
Proof.
  intros Hl Hlh Hh Hz. rewrite uint_subrange by lia. apply Z.bits_inj'. intros j Hj.
  rewrite Z.bits_0.
  destruct (Z.ltb j (hi - lo + 1)) eqn:E.
  - apply Z.ltb_lt in E. rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftr_spec by lia. exact (Hz (j + lo) ltac:(lia)).
  - apply Z.ltb_ge in E. apply Z.mod_pow2_bits_high; lia.
Qed.

Lemma ext_back_off (x: mword 2) : uint x = 0 -> extStatus_map_backwards x = Off.
Proof.
  intros H. unfold extStatus_map_backwards. cbv zeta.
  assert (u0: uint (('b"00") : mword 2) = 0) by (vm_compute; reflexivity).
  rewrite SailMret.eq_vec_uint, H, u0. reflexivity.
Qed.

Lemma dirty_false (o1: mword 64) :
  (forall j, 9 <= j <= 10 \/ 13 <= j <= 16 -> tb o1 j = false) -> dirtyf o1 = false.
Proof.
  intros H. unfold dirtyf, _get_Mstatus_FS, _get_Mstatus_XS, _get_Mstatus_VS.
  rewrite (ext_back_off (subrange_vec_dec o1 14 13)) by (apply (uint_sub_zero o1 14 13); [lia|lia|lia|intros j Hj; apply H; lia]).
  rewrite (ext_back_off (subrange_vec_dec o1 16 15)) by (apply (uint_sub_zero o1 16 15); [lia|lia|lia|intros j Hj; apply H; lia]).
  rewrite (ext_back_off (subrange_vec_dec o1 10 9)) by (apply (uint_sub_zero o1 10 9); [lia|lia|lia|intros j Hj; apply H; lia]).
  reflexivity.
Qed.

Lemma leg_clean (o v: mword 64) (m: mword 2) : mclean o -> mclean (legal_pure o v m).
Proof.
  intros Ho j Hj H3 H7 H11 H12 H17 H21.
  pose proof (leg_o1_clean o v m Ho) as C.
  assert (Hd: dirtyf (legal_o1 o v m) = false).
  { apply dirty_false. intros k Hk. apply C; lia. }
  unfold legal_pure. rewrite Hd. cbv zeta. unfold _update_Mstatus_SD, tb. rewrite tb_upd_g by lia.
  destruct (Z.leb (32 - 1) j && Z.leb j (32 - 1))%bool eqn:E.
  - apply andb_prop in E as [E1 E2]. apply Z.leb_le in E1, E2.
    transitivity (Z.testbit 0 (j - (32 - 1))); [|apply Z.bits_0].
    f_equal.
  - exact (C j Hj H3 H7 H11 H12 H17 H21).
Qed.

(** ** Lecture et écriture du CSR 0x300 côté Sail *)

Definition mpp_leg (V: mword 64) : mword 2 :=
  if (Z.eqb (uint (_get_Mstatus_MPP V)) 0 || Z.eqb (uint (_get_Mstatus_MPP V)) 3)%bool
  then _get_Mstatus_MPP V else privLevel_to_bits User.

(** Valeur lue : [mstatus] dont le bit SDT (24) est remis à 0 (Ssdbltrp absente), 32 bits bas. *)
Definition rdms (st: sstate) : mword 32 := subrange_vec_dec (_update_Mstatus_SDT (st mstatus) ('b"0")) 31 0.

Definition wsrc (st: sstate) (v: mword 32) : mword 64 := concat_vec (subrange_vec_dec (st mstatus) 63 32) v.

Definition wst_ms (st: sstate) (v: mword 32) : sstate :=
  supd st mstatus (legal_pure (st mstatus) (wsrc st v) (mpp_leg (wsrc st v))).

Lemma run_read_mstatus (st: sstate) : run (read_mstatus tt) st = Some (_update_Mstatus_SDT (st mstatus) ('b"0"), st).
Proof.
  unfold read_mstatus.
  repeat (first [ rewrite run_bind | rewrite run_rd64 | rewrite run_ret | rewrite ce_Ssdbltrp' ]; cbv beta iota).
  reflexivity.
Qed.

Lemma m300_read : read_CSR (Ox"300") = (read_mstatus tt >>= fun w => returnM (subrange_vec_dec w (32 - 1) 0)).
Proof. unfold read_CSR. sel. reflexivity. Qed.

Lemma m300_write (v: mword 32) : write_CSR (Ox"300") v =
  (read_reg mstatus >>= fun w6 => read_reg mstatus >>= fun w7 =>
   legalize_mstatus w6 (concat_vec (subrange_vec_dec w7 63 32) v) >>= fun w8 =>
   write_reg mstatus w8 >> (read_mstatus tt >>= fun w9 => returnM (Ok (subrange_vec_dec w9 31 0)))).
Proof. unfold write_CSR. sel. reflexivity. Qed.

Lemma m300_hRead (st: sstate) : run (read_CSR (Ox"300")) st = Some (rdms st, st).
Proof.
  rewrite m300_read. rewrite run_bind, run_read_mstatus. cbv iota. rewrite run_ret. reflexivity.
Qed.

Lemma m300_hWrite (st: sstate) (v: mword 32) : st misa = misa_coeur ->
  run (write_CSR (Ox"300") v) st = Some (Ok (rdms (wst_ms st v)), wst_ms st v).
Proof.
  intros Hm. rewrite m300_write.
  rewrite run_bind, run_rd64. cbv iota. rewrite run_bind, run_rd64. cbv iota.
  rewrite run_bind, (run_leg st _ _ Hm). cbv iota.
  rewrite run_bind0, run_wr. cbv iota.
  rewrite run_bind, run_read_mstatus. cbv iota. rewrite run_ret.
  unfold rdms, wst_ms, wsrc, mpp_leg. rewrite supd_same. reflexivity.
Qed.

Lemma m300_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"300") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m300_ext (acc: CSRAccessType) : ext_check_CSR (Ox"300") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m300_lookup : Spec.CSR.lookupCSR 768 = Spec.CSR.MStatus.
Proof. vm_compute. reflexivity. Qed.
Lemma m300_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 768 8 10)))
    (andb (Z.eqb (bitSlice 768 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 768)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m300_n344 : eq_vec (Ox"300" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m300_n144 : eq_vec (Ox"300" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m300_wcb (st: sstate) v : run (csr_id_write_callback (Ox"300") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m300_rcb (st: sstate) v : run (csr_id_read_callback (Ox"300") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
