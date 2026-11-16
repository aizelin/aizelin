Set Default Timeout 600.
From Stdlib Require Import ZArith Lia List Bool.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Spec.Machine.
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
Definition legal_pure (o v : mword 64) (m : mword 2) : mword 64 :=
  let v := Mk_Mstatus v in
  let o :=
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
       ('b"0") in
   let dirty :=
     orb ((generic_eq ((extStatus_map_backwards ((_get_Mstatus_FS (o))))) (Dirty)))
       ((orb ((generic_eq ((extStatus_map_backwards ((_get_Mstatus_XS (o))))) (Dirty)))
           ((generic_eq ((extStatus_map_backwards ((_get_Mstatus_VS (o))))) (Dirty))))) in
   _update_Mstatus_SD (o) ((bool_to_bit (dirty))).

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

Ltac leg_unfold := unfold legal_pure, Mk_Mstatus; cbv zeta;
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
