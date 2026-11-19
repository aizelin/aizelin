(** * CSR [mstatus] (0x300), côté spécification : lecture et écriture de riscv-coq sur [PrivRegs]

    Lecture : [(TW << 21) | (MPRV << 17) | (MPP << 11) | (MPIE << 7) | (MIE << 3)], plus [MXL << 34] (hors des 32 bits
    bas) ; les autres champs ([TSR], [TVM], [MXR], [SUM], [SPP], [SPIE], [SIE]) sont figés à 0.
    Écriture : [TW], [MPRV], [MPP] (filtre WARL de [set_mpp]), [MPIE], [MIE] ; les champs figés sont ignorés. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute
  riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBytes Aizelin.Sail.SailBitsZ Aizelin.Sail.SailMret Aizelin.Sail.SailSpec Aizelin.Sail.SailCsrSpec.
From Stdlib Require Import Bool.
From Stdlib Require Import btauto.Btauto.
Local Open Scope Z_scope.

Definition g_ms (cs: PrivRegs) : Z :=
  Z.lor (Z.lor (Z.lor (Z.lor (Z.lor (Z.shiftl (r_tw cs) 21) (Z.shiftl (r_mprv cs) 17)) (Z.shiftl (r_mpp cs) 11))
    (Z.shiftl (r_mpie cs) 7)) (Z.shiftl (r_mie cs) 3)) (Z.shiftl 1 34).

Definition wr_ms (cs: PrivRegs) (v: Z) : PrivRegs :=
  set_mie (set_mpie (set_mpp (set_mprv (set_tw cs (bitSlice v 21 22)) (bitSlice v 17 18)) (bitSlice v 11 13)) (bitSlice v 7 8)) (bitSlice v 3 4).

Section Inst.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Registers: map.map Register (bits 32)}.
  Context {Regs_ok: map.ok Registers}.

  Ltac fld s := destruct s as [b cs md]; destruct b as [m mt]; vm_compute; reflexivity.

  Lemma ef_g_TSR (s: MPrivMachine) : exec_free (getCSRField TSR) s = ONormal 0 s. Proof. fld s. Qed.
  Lemma ef_g_TVM (s: MPrivMachine) : exec_free (getCSRField TVM) s = ONormal 0 s. Proof. fld s. Qed.
  Lemma ef_g_MXR (s: MPrivMachine) : exec_free (getCSRField MXR) s = ONormal 0 s. Proof. fld s. Qed.
  Lemma ef_g_SUM (s: MPrivMachine) : exec_free (getCSRField SUM) s = ONormal 0 s. Proof. fld s. Qed.
  Lemma ef_g_SPP (s: MPrivMachine) : exec_free (getCSRField SPP) s = ONormal 0 s. Proof. fld s. Qed.
  Lemma ef_g_SPIE (s: MPrivMachine) : exec_free (getCSRField SPIE) s = ONormal 0 s. Proof. fld s. Qed.
  Lemma ef_g_SIE (s: MPrivMachine) : exec_free (getCSRField SIE) s = ONormal 0 s. Proof. fld s. Qed.
  Lemma ef_g_MXL (s: MPrivMachine) : exec_free (getCSRField MXL) s = ONormal 1 s. Proof. fld s. Qed.
  Lemma ef_g_TW (s: MPrivMachine) : exec_free (getCSRField TW) s = ONormal (r_tw s.(mpcsrs)) s. Proof. fld s. Qed.
  Lemma ef_g_MPRV (s: MPrivMachine) : exec_free (getCSRField MPRV) s = ONormal (r_mprv s.(mpcsrs)) s. Proof. fld s. Qed.
  Lemma ef_g_MPP (s: MPrivMachine) : exec_free (getCSRField MPP) s = ONormal (r_mpp s.(mpcsrs)) s. Proof. fld s. Qed.
  Lemma ef_g_MPIE (s: MPrivMachine) : exec_free (getCSRField MPIE) s = ONormal (r_mpie s.(mpcsrs)) s. Proof. fld s. Qed.
  Lemma ef_g_MIE (s: MPrivMachine) : exec_free (getCSRField MIE) s = ONormal (r_mie s.(mpcsrs)) s. Proof. fld s. Qed.
  Lemma ef_ret {A} (x: A) (s: MPrivMachine) : exec_free (Monads.Return x) s = ONormal x s. Proof. reflexivity. Qed.
  Lemma ef_getXLEN (s: MPrivMachine) : exec_free Spec.Machine.getXLEN s = ONormal 32 s. Proof. fld s. Qed.

  Lemma ms_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MStatus) s = ONormal (g_ms s.(mpcsrs)) s.
  Proof.
    unfold CSRGetSet.getCSR. cbv iota beta. unfold getCSR_SStatus.
    repeat (first [ rewrite exec_free_bind | rewrite ef_g_TSR | rewrite ef_g_TVM | rewrite ef_g_MXR | rewrite ef_g_SUM
                  | rewrite ef_g_SPP | rewrite ef_g_SPIE | rewrite ef_g_SIE | rewrite ef_g_MXL | rewrite ef_g_TW
                  | rewrite ef_g_MPRV | rewrite ef_g_MPP | rewrite ef_g_MPIE | rewrite ef_g_MIE | rewrite ef_getXLEN ];
            cbv beta iota).
    change (32 >? 32) with false. cbv iota.
    rewrite ef_ret. cbv beta iota. rewrite ef_ret. f_equal. unfold g_ms.
    rewrite !Z.shiftl_0_l, !Z.lor_0_l, !Z.lor_0_r. reflexivity.
  Qed.
  Lemma ef_sSS (f: CSRField) (v: Z) (s: MPrivMachine) : frozen_field f = true -> exec_free (setCSRField f v) s = ONormal tt s.
  Proof. intros H. destruct s as [b cs md]. destruct b as [m mt]. destruct f; try discriminate; vm_compute; reflexivity. Qed.
  Lemma ef_s_TW (v: Z) (s: MPrivMachine) : exec_free (setCSRField TW v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_tw s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_s_MPRV (v: Z) (s: MPrivMachine) : exec_free (setCSRField MPRV v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mprv s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_s_MPP (v: Z) (s: MPrivMachine) : exec_free (setCSRField MPP v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mpp s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_s_MPIE (v: Z) (s: MPrivMachine) : exec_free (setCSRField MPIE v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mpie s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_s_MIE (v: Z) (s: MPrivMachine) : exec_free (setCSRField MIE v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mie s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma ms_ss_get (s: MPrivMachine) : exec_free getCSR_SStatus s = ONormal (Z.lor (Z.lor (Z.lor (Z.lor (Z.shiftl 0 19) (Z.shiftl 0 18)) (Z.shiftl 0 8)) (Z.shiftl 0 5)) (Z.shiftl 0 1)) s.
  Proof.
    unfold getCSR_SStatus.
    repeat (first [ rewrite exec_free_bind | rewrite ef_g_MXR | rewrite ef_g_SUM | rewrite ef_g_SPP | rewrite ef_g_SPIE | rewrite ef_g_SIE
                  | rewrite ef_getXLEN ]; cbv beta iota).
    change (32 >? 32) with false. cbv iota. rewrite ef_ret. reflexivity.
  Qed.

  Lemma ms_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MStatus v) s = ONormal tt (mkMPrivMachine s.(mpbase) (wr_ms s.(mpcsrs) v) s.(mpmode)).
  Proof.
    unfold CSRGetSet.setCSR. cbv iota beta. unfold setCSR_SStatus.
    repeat (first [ rewrite exec_free_bind | rewrite (ef_sSS MXR) by reflexivity | rewrite (ef_sSS SUM) by reflexivity
                  | rewrite (ef_sSS SPP) by reflexivity | rewrite (ef_sSS SPIE) by reflexivity | rewrite (ef_sSS SIE) by reflexivity
                  | rewrite (ef_sSS TSR) by reflexivity | rewrite (ef_sSS TVM) by reflexivity | rewrite ms_ss_get | rewrite ef_ret
                  | rewrite ef_s_TW | rewrite ef_s_MPRV | rewrite ef_s_MPP | rewrite ef_s_MPIE | rewrite ef_s_MIE ];
            cbv beta iota; cbn [mpbase mpcsrs mpmode]).
    reflexivity.
  Qed.
End Inst.

(** ** Arithmétique : l'écriture, vue par les bits

    Quand le [MPP] écrit est 0 ou 3, la relecture du [mstatus] de la spécification vaut la valeur écrite masquée par
    [msk] = 0x221888 (bits 3, 7, 11, 12, 17, 21), modulo 2^32. *)

Definition msk : Z := 0x221888.

Lemma tb_slice_shl (u a b j: Z) : 0 <= a -> a <= b ->
  Z.testbit (Z.shiftl (bitSlice u a b) a) j = (Z.leb a j && Z.ltb j b && Z.testbit u j)%bool.
Proof.
  intros Ha Hab. rewrite tb_shl by lia.
  destruct (Z_lt_dec j a) as [A|A].
  - rewrite Z.testbit_neg_r by lia. assert (Z.leb a j = false) by (apply Z.leb_gt; lia). rewrite H. reflexivity.
  - destruct (Z_lt_dec j b) as [B|B].
    + rewrite (slicez_bit u a b j) by lia. assert (Z.leb a j = true) by (apply Z.leb_le; lia).
      assert (Z.ltb j b = true) by (apply Z.ltb_lt; lia). rewrite H, H0. reflexivity.
    + rewrite bitSlice_high by lia. assert (Z.ltb j b = false) by (apply Z.ltb_ge; lia). rewrite H. destruct (Z.leb a j); reflexivity.
Qed.

Definition mskb (j: Z) : bool :=
  ((Z.leb 3 j && Z.ltb j 4) || (Z.leb 7 j && Z.ltb j 8) || (Z.leb 11 j && Z.ltb j 13)
   || (Z.leb 17 j && Z.ltb j 18) || (Z.leb 21 j && Z.ltb j 22))%bool.

Lemma mask_tb (j: Z) : 0 <= j < 32 -> Z.testbit msk j = mskb j.
Proof.
  intros H.
  assert (Hall: forallb (fun j => Bool.eqb (Z.testbit msk j) (mskb j)) (map Z.of_nat (seq 0 32)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in Hall. apply Bool.eqb_true_iff. apply Hall.
  apply in_map_iff. exists (Z.to_nat j). split; [apply Z2Nat.id; lia | apply in_seq; lia].
Qed.

Lemma mask_hi (j: Z) : 32 <= j -> Z.testbit msk j = false.
Proof. intros H. apply (K_high msk 22); [unfold msk; split; [lia | change (2 ^ 22) with 4194304; lia] | lia]. Qed.

Lemma spec_ws (cs: PrivRegs) (u: Z) : 0 <= u ->
  (bitSlice u 11 13 = 0 \/ bitSlice u 11 13 = 3) ->
  g_ms (wr_ms cs u) mod 2 ^ 32 = Z.land u msk.
Proof.
  intros Hu Hm. apply Z.bits_inj'. intros j Hj.
  assert (Hall: r_tw (wr_ms cs u) = bitSlice u 21 22 /\ r_mprv (wr_ms cs u) = bitSlice u 17 18 /\ r_mpie (wr_ms cs u) = bitSlice u 7 8
    /\ r_mie (wr_ms cs u) = bitSlice u 3 4 /\ r_mpp (wr_ms cs u) = bitSlice u 11 13).
  { unfold wr_ms. destruct Hm as [H|H]; rewrite H; repeat split; reflexivity. }
  destruct Hall as (Htw & Hpr & Hpi & Hmi & Hmpp).
  destruct (Z_lt_dec j 32) as [L|L].
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.land_spec, (mask_tb j) by lia.
    unfold g_ms, mskb. rewrite !Z.lor_spec. rewrite Hmpp.
    rewrite Htw, Hpr, Hpi, Hmi.
    rewrite (tb_slice_shl u 21 22 j), (tb_slice_shl u 17 18 j), (tb_slice_shl u 11 13 j), (tb_slice_shl u 7 8 j),
      (tb_slice_shl u 3 4 j) by lia.
    rewrite tb_shl by lia. rewrite (Z.testbit_neg_r 1 (j - 34)) by lia.
    destruct (Z.testbit u j); btauto.
  - rewrite Z.mod_pow2_bits_high by lia. rewrite Z.land_spec, (mask_hi j) by lia. symmetry. apply Bool.andb_false_r.
Qed.
