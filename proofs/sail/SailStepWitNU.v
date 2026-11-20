(** * Témoins des pas LB, LH, LBU, LHU, SB, SH en mode Utilisateur (engendré par scripts/sail-gen-wit-narrow.py U)

    À l'état de [SailStepWitU] ([st_pu], pc = 0x2000, x1 = 0x4000) : le mot est à 0x2000 (fenêtre de code), l'accès à 0x4000 (fenêtre de données, octets nuls).

    Même méthode que [SailStepWitU3] ; toutes les hypothèses des théorèmes sont vraies ensemble ; le mot de l'instruction est celui du nom du témoin.

    Axiomes : ceux des pas correspondants et de [SailDecExecWitM] ou [SailStepWitU]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Map.OfListWord coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Utility.Monads riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging riscv.Platform.Memory.
Require Import riscv.Platform.Run coqutil.Map.Properties coqutil.Datatypes.List.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode
  Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailReset Aizelin.Sail.SailResetWit
  Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailDecExecA Aizelin.Sail.SailDecExecWit2 Aizelin.Sail.SailDecExecWitM Aizelin.Sail.SailStepA Aizelin.Sail.SailStepRunB Aizelin.Sail.SailStepLW Aizelin.Sail.SailStepSW Aizelin.Sail.SailStepLWU Aizelin.Sail.SailStepULW Aizelin.Sail.SailStepUSW Aizelin.Sail.SailStepWitU.

Require Import Aizelin.Sail.SailStepULB Aizelin.Sail.SailStepULH Aizelin.Sail.SailStepULBU Aizelin.Sail.SailStepULHU Aizelin.Sail.SailStepUSB Aizelin.Sail.SailStepUSH Aizelin.Sail.SailStepLB Aizelin.Sail.SailStepLH Aizelin.Sail.SailStepLBU Aizelin.Sail.SailStepLHU Aizelin.Sail.SailStepSB Aizelin.Sail.SailStepSH Aizelin.Sail.SailStepWitU3.
Import Defs.
Local Open Scope Z_scope.

Lemma nth_big (xs: list Init.Byte.byte) (n: Z) : Z.of_nat (length xs) <= n -> nth_error xs (Z.to_nat n) = None.
Proof. intros H. apply nth_error_None. lia. Qed.

Definition memLB : pmem := fun a => if Z.eqb a 8192 then 3 else if Z.eqb a 8193 then 129 else 0.
Definition codeLB : list Init.Byte.byte := Byte.x03 :: Byte.x81 :: Byte.x00 :: Byte.x00 :: nil.


Section WitLB.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_LB : Mem := map.putmany (map.of_list_word_at (ZToReg 16384 : W) (List.repeat Byte.x00 4)) (map.of_list_word_at (ZToReg 8192 : W) codeLB).
  Definition s_LB : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 8192) (ZToReg 8196) m_LB (ZToReg 8192 :: ZToReg 8193 :: ZToReg 8194 :: ZToReg 8195 :: nil) nil None) EmptyMetricLog)
      cs_u Spec.Machine.User.

  Definition getF_LB (k: W) : option Init.Byte.byte :=
    match nth_error codeLB (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 8192 : W)))) with
    | Some v => Some v
    | None => nth_error (List.repeat Byte.x00 4) (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 16384 : W))))
    end.

  Lemma get_LB (k: W) : map.get m_LB k = getF_LB k.
  Proof.
    unfold m_LB, getF_LB. rewrite map.get_putmany_dec. rewrite !(map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity.
  Qed.

  Lemma mrel_LB : @mrel Mem memLB m_LB.
  Proof.
    intros a b Ha H. rewrite get_LB in H. unfold getF_LB in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hu1: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 8192 : W)) = (a - 8192) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z. change (Zmod.unsigned (ZToReg 8192 : W)) with 8192. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    assert (Hu2: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 16384 : W)) = (a - 16384) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z. change (Zmod.unsigned (ZToReg 16384 : W)) with 16384. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    change (bits.of_Z 32 a) with (Zmod.of_Z (2 ^ 32) a) in H.
    rewrite Hu1, Hu2 in H.
    destruct (Z_lt_ge_dec a 8192) as [L1|G1].
    - assert (E1: (a - 8192) mod 2 ^ 32 = a - 8192 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
      assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
      rewrite E1, E2 in H.
      rewrite (nth_big codeLB (a - 8192 + 2 ^ 32)) in H by (cbn; lia).
      rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
    - assert (E1: (a - 8192) mod 2 ^ 32 = a - 8192) by (apply Z.mod_small; lia). rewrite E1 in H.
      destruct (Z_lt_ge_dec a 8196) as [L2|G2].
      + assert (Hc: a = 8192 \/ a = 8193 \/ a = 8194 \/ a = 8195) by lia.
        destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memLB; cbn; injection H as <-; reflexivity.
      + rewrite (nth_big codeLB (a - 8192)) in H by (cbn; lia).
        destruct (Z_lt_ge_dec a 16384) as [L3|G3].
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
          rewrite E2 in H. rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384) by (apply Z.mod_small; lia). rewrite E2 in H.
          destruct (Z_lt_ge_dec a 16388) as [L4|G4].
          -- assert (Hc: a = 16384 \/ a = 16385 \/ a = 16386 \/ a = 16387) by lia.
             destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memLB; cbn; injection H as <-; reflexivity.
          -- rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384)) in H by (rewrite List.repeat_length; lia). discriminate H.
  Qed.

  Lemma load_code_LB : @coqutil.Map.Memory.load_Z 32 _ m_LB (ZToReg 8192 : W) 4 = Some 33027.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LB) getF_LB get_LB).
    vm_compute. reflexivity.
  Qed.

  Lemma load_data_LB : @coqutil.Map.Memory.load_Z 32 _ m_LB (ZToReg 16384 : W) 1 = Some 0.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LB) getF_LB get_LB).
    vm_compute. reflexivity.
  Qed.

  Lemma store_ex_LB (v: ZmodDef.bits (8 * Z.of_nat 4)) : exists m2, Memory.store_bytes 4 m_LB (ZToReg 16384 : W) v = Some m2.
  Proof.
    unfold Memory.store_bytes. unfold coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes.
    rewrite LittleEndianList.length_le_split.
    unfold coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LB) getF_LB get_LB).
    assert (Hl: List.option_all (List.map getF_LB (coqutil.Map.Memory.footprint (ZToReg 16384 : W) 4)) = Some (List.repeat Byte.x00 4)) by (vm_compute; reflexivity).
    rewrite Hl. eexists. reflexivity.
  Qed.

  Lemma sgetr_LB1 : sgetr s_LB 1 = ZToReg 16384.
  Proof. change (sgetr (s_mem 4) 1 = ZToReg 16384). exact (sgetr_1 4). Qed.

  Lemma rel_LB : rel st_pu s_LB.
  Proof.
    pose proof (rel_wit 4) as (H1 & _). split.
    - intros i Hi. unfold st_pu. rewrite (supd_other st_x PC _ (R_bitvector_32 (xreg i)) (not_eq_sym (xreg_ne_PC i Hi))). exact (H1 i Hi).
    - rewrite st_pu_PC. reflexivity.
  Qed.


  Lemma va_eq_LB : add_vec (sget st_pu (ridx (Regidx (subrange_vec_dec (Ox"00008103" : mword 32) 19 15)))) (sign_extend' 32 (subrange_vec_dec (Ox"00008103" : mword 32) 31 20)) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00008103" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_pu. rewrite supd_other by discriminate. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma addr_eq_LB : Zmod.add (sgetr s_LB (ridx (Regidx (subrange_vec_dec (Ox"00008103" : mword 32) 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"00008103" : mword 32) 31 20))) = (ZToReg 16384 : W).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00008103" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (subrange_vec_dec (Ox"00008103" : mword 32) 31 20) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_LB1. vm_compute. reflexivity.
  Qed.

  Theorem step_wit_lb_U :
    exists st'' s'', runm sail_step (st_pu, memLB) = Some (tt, (st'', memLB))
      /\ exec_free (run1 RV32IM) s_LB = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s_LB.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    refine (sail_step_lb_U st_pu memLB s_LB ram_region ram_region ram_region 33027 0 st_pu_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact rel_LB.
    - exact mrel_LB.
    - exact st_pu_priv.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - exact st_pu_htif.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact load_code_LB.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"00008103" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold lb_hyp. cbv zeta.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      + vm_compute. reflexivity.
      + rewrite (st_pu_other mstatus ltac:(discriminate) ltac:(discriminate)). rewrite !st_u_other by discriminate. vm_compute. reflexivity.
      + rewrite va_eq_LB. vm_compute. reflexivity.
      + rewrite va_eq_LB. rewrite st_pu_regions. vm_compute. reflexivity.
      + reflexivity.
      + rewrite va_eq_LB. vm_compute. reflexivity.
      + rewrite addr_eq_LB. change (mpcsrs s_LB) with cs_u. change (mpmode s_LB) with Spec.Machine.User. vm_compute. reflexivity.
      + rewrite addr_eq_LB. exact load_data_LB.
    - rewrite (st_pu_other elp ltac:(discriminate) ltac:(discriminate)), (st_u_other elp ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). to_st0. vm_compute. reflexivity.
  Qed.
End WitLB.

Definition memLH : pmem := fun a => if Z.eqb a 8192 then 3 else if Z.eqb a 8193 then 145 else 0.
Definition codeLH : list Init.Byte.byte := Byte.x03 :: Byte.x91 :: Byte.x00 :: Byte.x00 :: nil.


Section WitLH.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_LH : Mem := map.putmany (map.of_list_word_at (ZToReg 16384 : W) (List.repeat Byte.x00 4)) (map.of_list_word_at (ZToReg 8192 : W) codeLH).
  Definition s_LH : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 8192) (ZToReg 8196) m_LH (ZToReg 8192 :: ZToReg 8193 :: ZToReg 8194 :: ZToReg 8195 :: nil) nil None) EmptyMetricLog)
      cs_u Spec.Machine.User.

  Definition getF_LH (k: W) : option Init.Byte.byte :=
    match nth_error codeLH (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 8192 : W)))) with
    | Some v => Some v
    | None => nth_error (List.repeat Byte.x00 4) (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 16384 : W))))
    end.

  Lemma get_LH (k: W) : map.get m_LH k = getF_LH k.
  Proof.
    unfold m_LH, getF_LH. rewrite map.get_putmany_dec. rewrite !(map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity.
  Qed.

  Lemma mrel_LH : @mrel Mem memLH m_LH.
  Proof.
    intros a b Ha H. rewrite get_LH in H. unfold getF_LH in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hu1: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 8192 : W)) = (a - 8192) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z. change (Zmod.unsigned (ZToReg 8192 : W)) with 8192. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    assert (Hu2: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 16384 : W)) = (a - 16384) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z. change (Zmod.unsigned (ZToReg 16384 : W)) with 16384. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    change (bits.of_Z 32 a) with (Zmod.of_Z (2 ^ 32) a) in H.
    rewrite Hu1, Hu2 in H.
    destruct (Z_lt_ge_dec a 8192) as [L1|G1].
    - assert (E1: (a - 8192) mod 2 ^ 32 = a - 8192 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
      assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
      rewrite E1, E2 in H.
      rewrite (nth_big codeLH (a - 8192 + 2 ^ 32)) in H by (cbn; lia).
      rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
    - assert (E1: (a - 8192) mod 2 ^ 32 = a - 8192) by (apply Z.mod_small; lia). rewrite E1 in H.
      destruct (Z_lt_ge_dec a 8196) as [L2|G2].
      + assert (Hc: a = 8192 \/ a = 8193 \/ a = 8194 \/ a = 8195) by lia.
        destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memLH; cbn; injection H as <-; reflexivity.
      + rewrite (nth_big codeLH (a - 8192)) in H by (cbn; lia).
        destruct (Z_lt_ge_dec a 16384) as [L3|G3].
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
          rewrite E2 in H. rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384) by (apply Z.mod_small; lia). rewrite E2 in H.
          destruct (Z_lt_ge_dec a 16388) as [L4|G4].
          -- assert (Hc: a = 16384 \/ a = 16385 \/ a = 16386 \/ a = 16387) by lia.
             destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memLH; cbn; injection H as <-; reflexivity.
          -- rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384)) in H by (rewrite List.repeat_length; lia). discriminate H.
  Qed.

  Lemma load_code_LH : @coqutil.Map.Memory.load_Z 32 _ m_LH (ZToReg 8192 : W) 4 = Some 37123.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LH) getF_LH get_LH).
    vm_compute. reflexivity.
  Qed.

  Lemma load_data_LH : @coqutil.Map.Memory.load_Z 32 _ m_LH (ZToReg 16384 : W) 2 = Some 0.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LH) getF_LH get_LH).
    vm_compute. reflexivity.
  Qed.

  Lemma store_ex_LH (v: ZmodDef.bits (8 * Z.of_nat 4)) : exists m2, Memory.store_bytes 4 m_LH (ZToReg 16384 : W) v = Some m2.
  Proof.
    unfold Memory.store_bytes. unfold coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes.
    rewrite LittleEndianList.length_le_split.
    unfold coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LH) getF_LH get_LH).
    assert (Hl: List.option_all (List.map getF_LH (coqutil.Map.Memory.footprint (ZToReg 16384 : W) 4)) = Some (List.repeat Byte.x00 4)) by (vm_compute; reflexivity).
    rewrite Hl. eexists. reflexivity.
  Qed.

  Lemma sgetr_LH1 : sgetr s_LH 1 = ZToReg 16384.
  Proof. change (sgetr (s_mem 4) 1 = ZToReg 16384). exact (sgetr_1 4). Qed.

  Lemma rel_LH : rel st_pu s_LH.
  Proof.
    pose proof (rel_wit 4) as (H1 & _). split.
    - intros i Hi. unfold st_pu. rewrite (supd_other st_x PC _ (R_bitvector_32 (xreg i)) (not_eq_sym (xreg_ne_PC i Hi))). exact (H1 i Hi).
    - rewrite st_pu_PC. reflexivity.
  Qed.


  Lemma va_eq_LH : add_vec (sget st_pu (ridx (Regidx (subrange_vec_dec (Ox"00009103" : mword 32) 19 15)))) (sign_extend' 32 (subrange_vec_dec (Ox"00009103" : mword 32) 31 20)) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00009103" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_pu. rewrite supd_other by discriminate. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma addr_eq_LH : Zmod.add (sgetr s_LH (ridx (Regidx (subrange_vec_dec (Ox"00009103" : mword 32) 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"00009103" : mword 32) 31 20))) = (ZToReg 16384 : W).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00009103" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (subrange_vec_dec (Ox"00009103" : mword 32) 31 20) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_LH1. vm_compute. reflexivity.
  Qed.

  Theorem step_wit_lh_U :
    exists st'' s'', runm sail_step (st_pu, memLH) = Some (tt, (st'', memLH))
      /\ exec_free (run1 RV32IM) s_LH = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s_LH.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    refine (sail_step_lh_U st_pu memLH s_LH ram_region ram_region ram_region 37123 0 st_pu_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact rel_LH.
    - exact mrel_LH.
    - exact st_pu_priv.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - exact st_pu_htif.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact load_code_LH.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"00009103" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold lh_hyp. cbv zeta.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      + vm_compute. reflexivity.
      + rewrite (st_pu_other mstatus ltac:(discriminate) ltac:(discriminate)). rewrite !st_u_other by discriminate. vm_compute. reflexivity.
      + rewrite va_eq_LH. vm_compute. reflexivity.
      + rewrite va_eq_LH. rewrite st_pu_regions. vm_compute. reflexivity.
      + reflexivity.
      + rewrite va_eq_LH. vm_compute. reflexivity.
      + rewrite addr_eq_LH. change (mpcsrs s_LH) with cs_u. change (mpmode s_LH) with Spec.Machine.User. vm_compute. reflexivity.
      + rewrite addr_eq_LH. exact load_data_LH.
    - rewrite (st_pu_other elp ltac:(discriminate) ltac:(discriminate)), (st_u_other elp ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). to_st0. vm_compute. reflexivity.
  Qed.
End WitLH.

Definition memLBU : pmem := fun a => if Z.eqb a 8192 then 3 else if Z.eqb a 8193 then 193 else 0.
Definition codeLBU : list Init.Byte.byte := Byte.x03 :: Byte.xc1 :: Byte.x00 :: Byte.x00 :: nil.


Section WitLBU.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_LBU : Mem := map.putmany (map.of_list_word_at (ZToReg 16384 : W) (List.repeat Byte.x00 4)) (map.of_list_word_at (ZToReg 8192 : W) codeLBU).
  Definition s_LBU : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 8192) (ZToReg 8196) m_LBU (ZToReg 8192 :: ZToReg 8193 :: ZToReg 8194 :: ZToReg 8195 :: nil) nil None) EmptyMetricLog)
      cs_u Spec.Machine.User.

  Definition getF_LBU (k: W) : option Init.Byte.byte :=
    match nth_error codeLBU (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 8192 : W)))) with
    | Some v => Some v
    | None => nth_error (List.repeat Byte.x00 4) (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 16384 : W))))
    end.

  Lemma get_LBU (k: W) : map.get m_LBU k = getF_LBU k.
  Proof.
    unfold m_LBU, getF_LBU. rewrite map.get_putmany_dec. rewrite !(map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity.
  Qed.

  Lemma mrel_LBU : @mrel Mem memLBU m_LBU.
  Proof.
    intros a b Ha H. rewrite get_LBU in H. unfold getF_LBU in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hu1: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 8192 : W)) = (a - 8192) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z. change (Zmod.unsigned (ZToReg 8192 : W)) with 8192. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    assert (Hu2: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 16384 : W)) = (a - 16384) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z. change (Zmod.unsigned (ZToReg 16384 : W)) with 16384. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    change (bits.of_Z 32 a) with (Zmod.of_Z (2 ^ 32) a) in H.
    rewrite Hu1, Hu2 in H.
    destruct (Z_lt_ge_dec a 8192) as [L1|G1].
    - assert (E1: (a - 8192) mod 2 ^ 32 = a - 8192 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
      assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
      rewrite E1, E2 in H.
      rewrite (nth_big codeLBU (a - 8192 + 2 ^ 32)) in H by (cbn; lia).
      rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
    - assert (E1: (a - 8192) mod 2 ^ 32 = a - 8192) by (apply Z.mod_small; lia). rewrite E1 in H.
      destruct (Z_lt_ge_dec a 8196) as [L2|G2].
      + assert (Hc: a = 8192 \/ a = 8193 \/ a = 8194 \/ a = 8195) by lia.
        destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memLBU; cbn; injection H as <-; reflexivity.
      + rewrite (nth_big codeLBU (a - 8192)) in H by (cbn; lia).
        destruct (Z_lt_ge_dec a 16384) as [L3|G3].
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
          rewrite E2 in H. rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384) by (apply Z.mod_small; lia). rewrite E2 in H.
          destruct (Z_lt_ge_dec a 16388) as [L4|G4].
          -- assert (Hc: a = 16384 \/ a = 16385 \/ a = 16386 \/ a = 16387) by lia.
             destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memLBU; cbn; injection H as <-; reflexivity.
          -- rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384)) in H by (rewrite List.repeat_length; lia). discriminate H.
  Qed.

  Lemma load_code_LBU : @coqutil.Map.Memory.load_Z 32 _ m_LBU (ZToReg 8192 : W) 4 = Some 49411.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LBU) getF_LBU get_LBU).
    vm_compute. reflexivity.
  Qed.

  Lemma load_data_LBU : @coqutil.Map.Memory.load_Z 32 _ m_LBU (ZToReg 16384 : W) 1 = Some 0.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LBU) getF_LBU get_LBU).
    vm_compute. reflexivity.
  Qed.

  Lemma store_ex_LBU (v: ZmodDef.bits (8 * Z.of_nat 4)) : exists m2, Memory.store_bytes 4 m_LBU (ZToReg 16384 : W) v = Some m2.
  Proof.
    unfold Memory.store_bytes. unfold coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes.
    rewrite LittleEndianList.length_le_split.
    unfold coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LBU) getF_LBU get_LBU).
    assert (Hl: List.option_all (List.map getF_LBU (coqutil.Map.Memory.footprint (ZToReg 16384 : W) 4)) = Some (List.repeat Byte.x00 4)) by (vm_compute; reflexivity).
    rewrite Hl. eexists. reflexivity.
  Qed.

  Lemma sgetr_LBU1 : sgetr s_LBU 1 = ZToReg 16384.
  Proof. change (sgetr (s_mem 4) 1 = ZToReg 16384). exact (sgetr_1 4). Qed.

  Lemma rel_LBU : rel st_pu s_LBU.
  Proof.
    pose proof (rel_wit 4) as (H1 & _). split.
    - intros i Hi. unfold st_pu. rewrite (supd_other st_x PC _ (R_bitvector_32 (xreg i)) (not_eq_sym (xreg_ne_PC i Hi))). exact (H1 i Hi).
    - rewrite st_pu_PC. reflexivity.
  Qed.


  Lemma va_eq_LBU : add_vec (sget st_pu (ridx (Regidx (subrange_vec_dec (Ox"0000C103" : mword 32) 19 15)))) (sign_extend' 32 (subrange_vec_dec (Ox"0000C103" : mword 32) 31 20)) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000C103" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_pu. rewrite supd_other by discriminate. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma addr_eq_LBU : Zmod.add (sgetr s_LBU (ridx (Regidx (subrange_vec_dec (Ox"0000C103" : mword 32) 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"0000C103" : mword 32) 31 20))) = (ZToReg 16384 : W).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000C103" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (subrange_vec_dec (Ox"0000C103" : mword 32) 31 20) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_LBU1. vm_compute. reflexivity.
  Qed.

  Theorem step_wit_lbu_U :
    exists st'' s'', runm sail_step (st_pu, memLBU) = Some (tt, (st'', memLBU))
      /\ exec_free (run1 RV32IM) s_LBU = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s_LBU.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    refine (sail_step_lbu_U st_pu memLBU s_LBU ram_region ram_region ram_region 49411 0 st_pu_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact rel_LBU.
    - exact mrel_LBU.
    - exact st_pu_priv.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - exact st_pu_htif.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact load_code_LBU.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"0000C103" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold lbu_hyp. cbv zeta.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      + vm_compute. reflexivity.
      + rewrite (st_pu_other mstatus ltac:(discriminate) ltac:(discriminate)). rewrite !st_u_other by discriminate. vm_compute. reflexivity.
      + rewrite va_eq_LBU. vm_compute. reflexivity.
      + rewrite va_eq_LBU. rewrite st_pu_regions. vm_compute. reflexivity.
      + reflexivity.
      + rewrite va_eq_LBU. vm_compute. reflexivity.
      + rewrite addr_eq_LBU. change (mpcsrs s_LBU) with cs_u. change (mpmode s_LBU) with Spec.Machine.User. vm_compute. reflexivity.
      + rewrite addr_eq_LBU. exact load_data_LBU.
    - rewrite (st_pu_other elp ltac:(discriminate) ltac:(discriminate)), (st_u_other elp ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). to_st0. vm_compute. reflexivity.
  Qed.
End WitLBU.

Definition memLHU : pmem := fun a => if Z.eqb a 8192 then 3 else if Z.eqb a 8193 then 209 else 0.
Definition codeLHU : list Init.Byte.byte := Byte.x03 :: Byte.xd1 :: Byte.x00 :: Byte.x00 :: nil.


Section WitLHU.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_LHU : Mem := map.putmany (map.of_list_word_at (ZToReg 16384 : W) (List.repeat Byte.x00 4)) (map.of_list_word_at (ZToReg 8192 : W) codeLHU).
  Definition s_LHU : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 8192) (ZToReg 8196) m_LHU (ZToReg 8192 :: ZToReg 8193 :: ZToReg 8194 :: ZToReg 8195 :: nil) nil None) EmptyMetricLog)
      cs_u Spec.Machine.User.

  Definition getF_LHU (k: W) : option Init.Byte.byte :=
    match nth_error codeLHU (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 8192 : W)))) with
    | Some v => Some v
    | None => nth_error (List.repeat Byte.x00 4) (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 16384 : W))))
    end.

  Lemma get_LHU (k: W) : map.get m_LHU k = getF_LHU k.
  Proof.
    unfold m_LHU, getF_LHU. rewrite map.get_putmany_dec. rewrite !(map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity.
  Qed.

  Lemma mrel_LHU : @mrel Mem memLHU m_LHU.
  Proof.
    intros a b Ha H. rewrite get_LHU in H. unfold getF_LHU in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hu1: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 8192 : W)) = (a - 8192) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z. change (Zmod.unsigned (ZToReg 8192 : W)) with 8192. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    assert (Hu2: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 16384 : W)) = (a - 16384) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z. change (Zmod.unsigned (ZToReg 16384 : W)) with 16384. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    change (bits.of_Z 32 a) with (Zmod.of_Z (2 ^ 32) a) in H.
    rewrite Hu1, Hu2 in H.
    destruct (Z_lt_ge_dec a 8192) as [L1|G1].
    - assert (E1: (a - 8192) mod 2 ^ 32 = a - 8192 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
      assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
      rewrite E1, E2 in H.
      rewrite (nth_big codeLHU (a - 8192 + 2 ^ 32)) in H by (cbn; lia).
      rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
    - assert (E1: (a - 8192) mod 2 ^ 32 = a - 8192) by (apply Z.mod_small; lia). rewrite E1 in H.
      destruct (Z_lt_ge_dec a 8196) as [L2|G2].
      + assert (Hc: a = 8192 \/ a = 8193 \/ a = 8194 \/ a = 8195) by lia.
        destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memLHU; cbn; injection H as <-; reflexivity.
      + rewrite (nth_big codeLHU (a - 8192)) in H by (cbn; lia).
        destruct (Z_lt_ge_dec a 16384) as [L3|G3].
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
          rewrite E2 in H. rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384) by (apply Z.mod_small; lia). rewrite E2 in H.
          destruct (Z_lt_ge_dec a 16388) as [L4|G4].
          -- assert (Hc: a = 16384 \/ a = 16385 \/ a = 16386 \/ a = 16387) by lia.
             destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memLHU; cbn; injection H as <-; reflexivity.
          -- rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384)) in H by (rewrite List.repeat_length; lia). discriminate H.
  Qed.

  Lemma load_code_LHU : @coqutil.Map.Memory.load_Z 32 _ m_LHU (ZToReg 8192 : W) 4 = Some 53507.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LHU) getF_LHU get_LHU).
    vm_compute. reflexivity.
  Qed.

  Lemma load_data_LHU : @coqutil.Map.Memory.load_Z 32 _ m_LHU (ZToReg 16384 : W) 2 = Some 0.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LHU) getF_LHU get_LHU).
    vm_compute. reflexivity.
  Qed.

  Lemma store_ex_LHU (v: ZmodDef.bits (8 * Z.of_nat 4)) : exists m2, Memory.store_bytes 4 m_LHU (ZToReg 16384 : W) v = Some m2.
  Proof.
    unfold Memory.store_bytes. unfold coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes.
    rewrite LittleEndianList.length_le_split.
    unfold coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LHU) getF_LHU get_LHU).
    assert (Hl: List.option_all (List.map getF_LHU (coqutil.Map.Memory.footprint (ZToReg 16384 : W) 4)) = Some (List.repeat Byte.x00 4)) by (vm_compute; reflexivity).
    rewrite Hl. eexists. reflexivity.
  Qed.

  Lemma sgetr_LHU1 : sgetr s_LHU 1 = ZToReg 16384.
  Proof. change (sgetr (s_mem 4) 1 = ZToReg 16384). exact (sgetr_1 4). Qed.

  Lemma rel_LHU : rel st_pu s_LHU.
  Proof.
    pose proof (rel_wit 4) as (H1 & _). split.
    - intros i Hi. unfold st_pu. rewrite (supd_other st_x PC _ (R_bitvector_32 (xreg i)) (not_eq_sym (xreg_ne_PC i Hi))). exact (H1 i Hi).
    - rewrite st_pu_PC. reflexivity.
  Qed.


  Lemma va_eq_LHU : add_vec (sget st_pu (ridx (Regidx (subrange_vec_dec (Ox"0000D103" : mword 32) 19 15)))) (sign_extend' 32 (subrange_vec_dec (Ox"0000D103" : mword 32) 31 20)) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000D103" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_pu. rewrite supd_other by discriminate. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma addr_eq_LHU : Zmod.add (sgetr s_LHU (ridx (Regidx (subrange_vec_dec (Ox"0000D103" : mword 32) 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"0000D103" : mword 32) 31 20))) = (ZToReg 16384 : W).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000D103" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (subrange_vec_dec (Ox"0000D103" : mword 32) 31 20) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_LHU1. vm_compute. reflexivity.
  Qed.

  Theorem step_wit_lhu_U :
    exists st'' s'', runm sail_step (st_pu, memLHU) = Some (tt, (st'', memLHU))
      /\ exec_free (run1 RV32IM) s_LHU = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s_LHU.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    refine (sail_step_lhu_U st_pu memLHU s_LHU ram_region ram_region ram_region 53507 0 st_pu_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact rel_LHU.
    - exact mrel_LHU.
    - exact st_pu_priv.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - exact st_pu_htif.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact load_code_LHU.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"0000D103" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold lhu_hyp. cbv zeta.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      + vm_compute. reflexivity.
      + rewrite (st_pu_other mstatus ltac:(discriminate) ltac:(discriminate)). rewrite !st_u_other by discriminate. vm_compute. reflexivity.
      + rewrite va_eq_LHU. vm_compute. reflexivity.
      + rewrite va_eq_LHU. rewrite st_pu_regions. vm_compute. reflexivity.
      + reflexivity.
      + rewrite va_eq_LHU. vm_compute. reflexivity.
      + rewrite addr_eq_LHU. change (mpcsrs s_LHU) with cs_u. change (mpmode s_LHU) with Spec.Machine.User. vm_compute. reflexivity.
      + rewrite addr_eq_LHU. exact load_data_LHU.
    - rewrite (st_pu_other elp ltac:(discriminate) ltac:(discriminate)), (st_u_other elp ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). to_st0. vm_compute. reflexivity.
  Qed.
End WitLHU.

Definition memSB : pmem := fun a => if Z.eqb a 8192 then 35 else if Z.eqb a 8193 then 128 else 0.
Definition codeSB : list Init.Byte.byte := Byte.x23 :: Byte.x80 :: Byte.x00 :: Byte.x00 :: nil.


Section WitSB.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_SB : Mem := map.putmany (map.of_list_word_at (ZToReg 16384 : W) (List.repeat Byte.x00 4)) (map.of_list_word_at (ZToReg 8192 : W) codeSB).
  Definition s_SB : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 8192) (ZToReg 8196) m_SB (ZToReg 8192 :: ZToReg 8193 :: ZToReg 8194 :: ZToReg 8195 :: nil) nil None) EmptyMetricLog)
      cs_u Spec.Machine.User.

  Definition getF_SB (k: W) : option Init.Byte.byte :=
    match nth_error codeSB (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 8192 : W)))) with
    | Some v => Some v
    | None => nth_error (List.repeat Byte.x00 4) (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 16384 : W))))
    end.

  Lemma get_SB (k: W) : map.get m_SB k = getF_SB k.
  Proof.
    unfold m_SB, getF_SB. rewrite map.get_putmany_dec. rewrite !(map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity.
  Qed.

  Lemma mrel_SB : @mrel Mem memSB m_SB.
  Proof.
    intros a b Ha H. rewrite get_SB in H. unfold getF_SB in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hu1: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 8192 : W)) = (a - 8192) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z. change (Zmod.unsigned (ZToReg 8192 : W)) with 8192. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    assert (Hu2: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 16384 : W)) = (a - 16384) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z. change (Zmod.unsigned (ZToReg 16384 : W)) with 16384. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    change (bits.of_Z 32 a) with (Zmod.of_Z (2 ^ 32) a) in H.
    rewrite Hu1, Hu2 in H.
    destruct (Z_lt_ge_dec a 8192) as [L1|G1].
    - assert (E1: (a - 8192) mod 2 ^ 32 = a - 8192 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
      assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
      rewrite E1, E2 in H.
      rewrite (nth_big codeSB (a - 8192 + 2 ^ 32)) in H by (cbn; lia).
      rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
    - assert (E1: (a - 8192) mod 2 ^ 32 = a - 8192) by (apply Z.mod_small; lia). rewrite E1 in H.
      destruct (Z_lt_ge_dec a 8196) as [L2|G2].
      + assert (Hc: a = 8192 \/ a = 8193 \/ a = 8194 \/ a = 8195) by lia.
        destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memSB; cbn; injection H as <-; reflexivity.
      + rewrite (nth_big codeSB (a - 8192)) in H by (cbn; lia).
        destruct (Z_lt_ge_dec a 16384) as [L3|G3].
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
          rewrite E2 in H. rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384) by (apply Z.mod_small; lia). rewrite E2 in H.
          destruct (Z_lt_ge_dec a 16388) as [L4|G4].
          -- assert (Hc: a = 16384 \/ a = 16385 \/ a = 16386 \/ a = 16387) by lia.
             destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memSB; cbn; injection H as <-; reflexivity.
          -- rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384)) in H by (rewrite List.repeat_length; lia). discriminate H.
  Qed.

  Lemma load_code_SB : @coqutil.Map.Memory.load_Z 32 _ m_SB (ZToReg 8192 : W) 4 = Some 32803.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_SB) getF_SB get_SB).
    vm_compute. reflexivity.
  Qed.

  Lemma load_data_SB : @coqutil.Map.Memory.load_Z 32 _ m_SB (ZToReg 16384 : W) 4 = Some 0.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_SB) getF_SB get_SB).
    vm_compute. reflexivity.
  Qed.

  Lemma store_ex_SB (v: ZmodDef.bits (8 * Z.of_nat 1)) : exists m2, Memory.store_bytes 1 m_SB (ZToReg 16384 : W) v = Some m2.
  Proof.
    unfold Memory.store_bytes. unfold coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes.
    rewrite LittleEndianList.length_le_split.
    unfold coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_SB) getF_SB get_SB).
    assert (Hl: List.option_all (List.map getF_SB (coqutil.Map.Memory.footprint (ZToReg 16384 : W) 1)) = Some (List.repeat Byte.x00 1)) by (vm_compute; reflexivity).
    rewrite Hl. eexists. reflexivity.
  Qed.

  Lemma sgetr_SB1 : sgetr s_SB 1 = ZToReg 16384.
  Proof. change (sgetr (s_mem 4) 1 = ZToReg 16384). exact (sgetr_1 4). Qed.

  Lemma rel_SB : rel st_pu s_SB.
  Proof.
    pose proof (rel_wit 4) as (H1 & _). split.
    - intros i Hi. unfold st_pu. rewrite (supd_other st_x PC _ (R_bitvector_32 (xreg i)) (not_eq_sym (xreg_ne_PC i Hi))). exact (H1 i Hi).
    - rewrite st_pu_PC. reflexivity.
  Qed.


  Lemma va_eq_SB : add_vec (sget st_pu (ridx (Regidx (subrange_vec_dec (Ox"00008023" : mword 32) 19 15)))) (sign_extend' 32 (concat_vec (subrange_vec_dec (Ox"00008023" : mword 32) 31 25) (subrange_vec_dec (Ox"00008023" : mword 32) 11 7))) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00008023" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_pu. rewrite supd_other by discriminate. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma addr_eq_SB : Zmod.add (sgetr s_SB (ridx (Regidx (subrange_vec_dec (Ox"00008023" : mword 32) 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (concat_vec (subrange_vec_dec (Ox"00008023" : mword 32) 31 25) (subrange_vec_dec (Ox"00008023" : mword 32) 11 7)))) = (ZToReg 16384 : W).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00008023" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (concat_vec (subrange_vec_dec (Ox"00008023" : mword 32) 31 25) (subrange_vec_dec (Ox"00008023" : mword 32) 11 7)) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_SB1. vm_compute. reflexivity.
  Qed.

  Theorem step_wit_sb_U :
    exists st'' s'' mem'', runm sail_step (st_pu, memSB) = Some (tt, (st'', mem''))
      /\ exec_free (run1 RV32IM) s_SB = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ @mrel Mem mem'' (getMem s''.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    destruct (store_ex_SB (regToInt8 (sgetr s_SB (ridx (Regidx (subrange_vec_dec (Ox"00008023" : mword 32) 24 20)))))) as [m2 Hm2].
    refine (sail_step_sb_U st_pu memSB s_SB ram_region ram_region ram_region 32803 m2 st_pu_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact rel_SB.
    - exact mrel_SB.
    - exact st_pu_priv.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - exact st_pu_htif.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact load_code_SB.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"00008023" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold sb_hyp. cbv zeta.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      + vm_compute. reflexivity.
      + rewrite (st_pu_other mstatus ltac:(discriminate) ltac:(discriminate)). rewrite !st_u_other by discriminate. vm_compute. reflexivity.
      + rewrite va_eq_SB. vm_compute. reflexivity.
      + rewrite va_eq_SB. rewrite st_pu_regions. vm_compute. reflexivity.
      + reflexivity.
      + rewrite va_eq_SB. vm_compute. reflexivity.
      + rewrite addr_eq_SB. change (mpcsrs s_SB) with cs_u. change (mpmode s_SB) with Spec.Machine.User. vm_compute. reflexivity.
      + rewrite addr_eq_SB. exact Hm2.
    - rewrite (st_pu_other elp ltac:(discriminate) ltac:(discriminate)), (st_u_other elp ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). to_st0. vm_compute. reflexivity.
  Qed.
End WitSB.

Definition memSH : pmem := fun a => if Z.eqb a 8192 then 35 else if Z.eqb a 8193 then 144 else 0.
Definition codeSH : list Init.Byte.byte := Byte.x23 :: Byte.x90 :: Byte.x00 :: Byte.x00 :: nil.


Section WitSH.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_SH : Mem := map.putmany (map.of_list_word_at (ZToReg 16384 : W) (List.repeat Byte.x00 4)) (map.of_list_word_at (ZToReg 8192 : W) codeSH).
  Definition s_SH : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 8192) (ZToReg 8196) m_SH (ZToReg 8192 :: ZToReg 8193 :: ZToReg 8194 :: ZToReg 8195 :: nil) nil None) EmptyMetricLog)
      cs_u Spec.Machine.User.

  Definition getF_SH (k: W) : option Init.Byte.byte :=
    match nth_error codeSH (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 8192 : W)))) with
    | Some v => Some v
    | None => nth_error (List.repeat Byte.x00 4) (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 16384 : W))))
    end.

  Lemma get_SH (k: W) : map.get m_SH k = getF_SH k.
  Proof.
    unfold m_SH, getF_SH. rewrite map.get_putmany_dec. rewrite !(map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity.
  Qed.

  Lemma mrel_SH : @mrel Mem memSH m_SH.
  Proof.
    intros a b Ha H. rewrite get_SH in H. unfold getF_SH in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hu1: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 8192 : W)) = (a - 8192) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z. change (Zmod.unsigned (ZToReg 8192 : W)) with 8192. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    assert (Hu2: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 16384 : W)) = (a - 16384) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z. change (Zmod.unsigned (ZToReg 16384 : W)) with 16384. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    change (bits.of_Z 32 a) with (Zmod.of_Z (2 ^ 32) a) in H.
    rewrite Hu1, Hu2 in H.
    destruct (Z_lt_ge_dec a 8192) as [L1|G1].
    - assert (E1: (a - 8192) mod 2 ^ 32 = a - 8192 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
      assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
      rewrite E1, E2 in H.
      rewrite (nth_big codeSH (a - 8192 + 2 ^ 32)) in H by (cbn; lia).
      rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
    - assert (E1: (a - 8192) mod 2 ^ 32 = a - 8192) by (apply Z.mod_small; lia). rewrite E1 in H.
      destruct (Z_lt_ge_dec a 8196) as [L2|G2].
      + assert (Hc: a = 8192 \/ a = 8193 \/ a = 8194 \/ a = 8195) by lia.
        destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memSH; cbn; injection H as <-; reflexivity.
      + rewrite (nth_big codeSH (a - 8192)) in H by (cbn; lia).
        destruct (Z_lt_ge_dec a 16384) as [L3|G3].
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
          rewrite E2 in H. rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384) by (apply Z.mod_small; lia). rewrite E2 in H.
          destruct (Z_lt_ge_dec a 16388) as [L4|G4].
          -- assert (Hc: a = 16384 \/ a = 16385 \/ a = 16386 \/ a = 16387) by lia.
             destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memSH; cbn; injection H as <-; reflexivity.
          -- rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384)) in H by (rewrite List.repeat_length; lia). discriminate H.
  Qed.

  Lemma load_code_SH : @coqutil.Map.Memory.load_Z 32 _ m_SH (ZToReg 8192 : W) 4 = Some 36899.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_SH) getF_SH get_SH).
    vm_compute. reflexivity.
  Qed.

  Lemma load_data_SH : @coqutil.Map.Memory.load_Z 32 _ m_SH (ZToReg 16384 : W) 4 = Some 0.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_SH) getF_SH get_SH).
    vm_compute. reflexivity.
  Qed.

  Lemma store_ex_SH (v: ZmodDef.bits (8 * Z.of_nat 2)) : exists m2, Memory.store_bytes 2 m_SH (ZToReg 16384 : W) v = Some m2.
  Proof.
    unfold Memory.store_bytes. unfold coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes.
    rewrite LittleEndianList.length_le_split.
    unfold coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_SH) getF_SH get_SH).
    assert (Hl: List.option_all (List.map getF_SH (coqutil.Map.Memory.footprint (ZToReg 16384 : W) 2)) = Some (List.repeat Byte.x00 2)) by (vm_compute; reflexivity).
    rewrite Hl. eexists. reflexivity.
  Qed.

  Lemma sgetr_SH1 : sgetr s_SH 1 = ZToReg 16384.
  Proof. change (sgetr (s_mem 4) 1 = ZToReg 16384). exact (sgetr_1 4). Qed.

  Lemma rel_SH : rel st_pu s_SH.
  Proof.
    pose proof (rel_wit 4) as (H1 & _). split.
    - intros i Hi. unfold st_pu. rewrite (supd_other st_x PC _ (R_bitvector_32 (xreg i)) (not_eq_sym (xreg_ne_PC i Hi))). exact (H1 i Hi).
    - rewrite st_pu_PC. reflexivity.
  Qed.


  Lemma va_eq_SH : add_vec (sget st_pu (ridx (Regidx (subrange_vec_dec (Ox"00009023" : mword 32) 19 15)))) (sign_extend' 32 (concat_vec (subrange_vec_dec (Ox"00009023" : mword 32) 31 25) (subrange_vec_dec (Ox"00009023" : mword 32) 11 7))) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00009023" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_pu. rewrite supd_other by discriminate. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma addr_eq_SH : Zmod.add (sgetr s_SH (ridx (Regidx (subrange_vec_dec (Ox"00009023" : mword 32) 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (concat_vec (subrange_vec_dec (Ox"00009023" : mword 32) 31 25) (subrange_vec_dec (Ox"00009023" : mword 32) 11 7)))) = (ZToReg 16384 : W).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"00009023" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (concat_vec (subrange_vec_dec (Ox"00009023" : mword 32) 31 25) (subrange_vec_dec (Ox"00009023" : mword 32) 11 7)) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_SH1. vm_compute. reflexivity.
  Qed.

  Theorem step_wit_sh_U :
    exists st'' s'' mem'', runm sail_step (st_pu, memSH) = Some (tt, (st'', mem''))
      /\ exec_free (run1 RV32IM) s_SH = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ @mrel Mem mem'' (getMem s''.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    destruct (store_ex_SH (regToInt16 (sgetr s_SH (ridx (Regidx (subrange_vec_dec (Ox"00009023" : mword 32) 24 20)))))) as [m2 Hm2].
    refine (sail_step_sh_U st_pu memSH s_SH ram_region ram_region ram_region 36899 m2 st_pu_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact rel_SH.
    - exact mrel_SH.
    - exact st_pu_priv.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - exact st_pu_htif.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact load_code_SH.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"00009023" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold sh_hyp. cbv zeta.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      + vm_compute. reflexivity.
      + rewrite (st_pu_other mstatus ltac:(discriminate) ltac:(discriminate)). rewrite !st_u_other by discriminate. vm_compute. reflexivity.
      + rewrite va_eq_SH. vm_compute. reflexivity.
      + rewrite va_eq_SH. rewrite st_pu_regions. vm_compute. reflexivity.
      + reflexivity.
      + rewrite va_eq_SH. vm_compute. reflexivity.
      + rewrite addr_eq_SH. change (mpcsrs s_SH) with cs_u. change (mpmode s_SH) with Spec.Machine.User. vm_compute. reflexivity.
      + rewrite addr_eq_SH. exact Hm2.
    - rewrite (st_pu_other elp ltac:(discriminate) ltac:(discriminate)), (st_u_other elp ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). to_st0. vm_compute. reflexivity.
  Qed.
End WitSH.
