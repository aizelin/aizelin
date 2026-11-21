(** * Témoins des pas LW et SW en mode Utilisateur : code à 0x2000, donnée à 0x4000

    [step_wit_lw_U] (mot 0x0000A103, [lw x2, 0(x1)]) et [step_wit_sw_U] (mot 0x0000A023, [sw x0, 0(x1)]) instancient [SailStepULW.sail_step_lw_U] et [SailStepUSW.sail_step_sw_U] à l'état de
    [SailStepWitU] ([st_pu] : privilège User, PMP du processus 0, pc = 0x2000, [x1] = 0x4000).  La mémoire de la spécification a deux segments : les quatre octets du mot à 0x2000 (fenêtre de code,
    lecture et exécution) et quatre octets nuls à 0x4000 (fenêtre de données, lecture et écriture, [pmp_gate] acceptante) ; celle de Sail est la fonction qui rend les octets du mot à 0x2000 et 0 ailleurs.
    Toutes les hypothèses des théorèmes sont vraies ensemble : chargement et rangement réussissent à 0x4000.

    Axiomes : ceux de [SailStepULW], [SailStepUSW] et [SailResetWit]. *)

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
Import Defs.
Local Open Scope Z_scope.


Definition memL : pmem := fun a => if Z.eqb a 8192 then 3 else if Z.eqb a 8193 then 161 else 0.
Definition codeL : list Init.Byte.byte := Byte.x03 :: Byte.xa1 :: Byte.x00 :: Byte.x00 :: nil.

Lemma nth_big (xs: list Init.Byte.byte) (n: Z) : Z.of_nat (length xs) <= n -> nth_error xs (Z.to_nat n) = None.
Proof. intros H. apply nth_error_None. lia. Qed.

Section WitL.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_L : Mem := map.putmany (map.of_list_word_at (ZToReg 16384 : W) (List.repeat Byte.x00 4)) (map.of_list_word_at (ZToReg 8192 : W) codeL).
  Definition s_L : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 8192) (ZToReg 8196) m_L (ZToReg 8192 :: ZToReg 8193 :: ZToReg 8194 :: ZToReg 8195 :: nil) nil None) EmptyMetricLog)
      cs_u Spec.Machine.User.

  Definition getF_L (k: W) : option Init.Byte.byte :=
    match nth_error codeL (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 8192 : W)))) with
    | Some v => Some v
    | None => nth_error (List.repeat Byte.x00 4) (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 16384 : W))))
    end.

  Lemma get_L (k: W) : map.get m_L k = getF_L k.
  Proof.
    unfold m_L, getF_L. rewrite map.get_putmany_dec. rewrite !(map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity.
  Qed.

  Lemma mrel_L : @mrel Mem memL m_L.
  Proof.
    intros a b Ha H. rewrite get_L in H. unfold getF_L in H.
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
      rewrite (nth_big codeL (a - 8192 + 2 ^ 32)) in H by (cbn; lia).
      rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
    - assert (E1: (a - 8192) mod 2 ^ 32 = a - 8192) by (apply Z.mod_small; lia). rewrite E1 in H.
      destruct (Z_lt_ge_dec a 8196) as [L2|G2].
      + assert (Hc: a = 8192 \/ a = 8193 \/ a = 8194 \/ a = 8195) by lia.
        destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memL; cbn; injection H as <-; reflexivity.
      + rewrite (nth_big codeL (a - 8192)) in H by (cbn; lia).
        destruct (Z_lt_ge_dec a 16384) as [L3|G3].
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
          rewrite E2 in H. rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384) by (apply Z.mod_small; lia). rewrite E2 in H.
          destruct (Z_lt_ge_dec a 16388) as [L4|G4].
          -- assert (Hc: a = 16384 \/ a = 16385 \/ a = 16386 \/ a = 16387) by lia.
             destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memL; cbn; injection H as <-; reflexivity.
          -- rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384)) in H by (rewrite List.repeat_length; lia). discriminate H.
  Qed.

  Lemma load_code_L : @coqutil.Map.Memory.load_Z 32 _ m_L (ZToReg 8192 : W) 4 = Some 41219.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_L) getF_L get_L).
    vm_compute. reflexivity.
  Qed.

  Lemma load_data_L : @coqutil.Map.Memory.load_Z 32 _ m_L (ZToReg 16384 : W) 4 = Some 0.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_L) getF_L get_L).
    vm_compute. reflexivity.
  Qed.

  Lemma store_ex_L (v: ZmodDef.bits (8 * Z.of_nat 4)) : exists m2, Memory.store_bytes 4 m_L (ZToReg 16384 : W) v = Some m2.
  Proof.
    unfold Memory.store_bytes. unfold coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes.
    rewrite LittleEndianList.length_le_split.
    unfold coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_L) getF_L get_L).
    assert (Hl: List.option_all (List.map getF_L (coqutil.Map.Memory.footprint (ZToReg 16384 : W) 4)) = Some (List.repeat Byte.x00 4)) by (vm_compute; reflexivity).
    rewrite Hl. eexists. reflexivity.
  Qed.

  Lemma sgetr_L1 : sgetr s_L 1 = ZToReg 16384.
  Proof. change (sgetr (s_mem 4) 1 = ZToReg 16384). exact (sgetr_1 4). Qed.

  Lemma rel_L : rel st_pu s_L.
  Proof.
    pose proof (rel_wit 4) as (H1 & _). split.
    - intros i Hi. unfold st_pu. rewrite (supd_other st_x PC _ (R_bitvector_32 (xreg i)) (not_eq_sym (xreg_ne_PC i Hi))). exact (H1 i Hi).
    - rewrite st_pu_PC. reflexivity.
  Qed.


  Lemma va_eq_L : add_vec (sget st_pu (ridx (Regidx (subrange_vec_dec (Ox"0000A103" : mword 32) 19 15)))) (sign_extend' 32 (subrange_vec_dec (Ox"0000A103" : mword 32) 31 20)) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000A103" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_pu. rewrite supd_other by discriminate. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma addr_eq_L : Zmod.add (sgetr s_L (ridx (Regidx (subrange_vec_dec (Ox"0000A103" : mword 32) 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"0000A103" : mword 32) 31 20))) = (ZToReg 16384 : W).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000A103" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (subrange_vec_dec (Ox"0000A103" : mword 32) 31 20) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_L1. vm_compute. reflexivity.
  Qed.

  Theorem step_wit_lw_U :
    exists st'' s'', runm sail_step (st_pu, memL) = Some (tt, (st'', memL))
      /\ exec_free (run1 RV32IM) s_L = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s_L.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    refine (sail_step_lw_U st_pu memL s_L ram_region ram_region ram_region 41219 0 st_pu_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact rel_L.
    - exact mrel_L.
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
    - exact load_code_L.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"0000A103" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold lw_hyp. cbv zeta.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      + vm_compute. reflexivity.
      + rewrite (st_pu_other mstatus ltac:(discriminate) ltac:(discriminate)). rewrite !st_u_other by discriminate. vm_compute. reflexivity.
      + rewrite va_eq_L. vm_compute. reflexivity.
      + rewrite va_eq_L. rewrite st_pu_regions. vm_compute. reflexivity.
      + reflexivity.
      + rewrite va_eq_L. vm_compute. reflexivity.
      + rewrite addr_eq_L. change (mpcsrs s_L) with cs_u. change (mpmode s_L) with Spec.Machine.User. vm_compute. reflexivity.
      + rewrite addr_eq_L. exact load_data_L.
    - rewrite (st_pu_other elp ltac:(discriminate) ltac:(discriminate)), (st_u_other elp ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). to_st0. vm_compute. reflexivity.
  Qed.
End WitL.

Definition memW : pmem := fun a => if Z.eqb a 8192 then 35 else if Z.eqb a 8193 then 160 else 0.
Definition codeW : list Init.Byte.byte := Byte.x23 :: Byte.xa0 :: Byte.x00 :: Byte.x00 :: nil.


Section WitW.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_W : Mem := map.putmany (map.of_list_word_at (ZToReg 16384 : W) (List.repeat Byte.x00 4)) (map.of_list_word_at (ZToReg 8192 : W) codeW).
  Definition s_W : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 8192) (ZToReg 8196) m_W (ZToReg 8192 :: ZToReg 8193 :: ZToReg 8194 :: ZToReg 8195 :: nil) nil None) EmptyMetricLog)
      cs_u Spec.Machine.User.

  Definition getF_W (k: W) : option Init.Byte.byte :=
    match nth_error codeW (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 8192 : W)))) with
    | Some v => Some v
    | None => nth_error (List.repeat Byte.x00 4) (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 16384 : W))))
    end.

  Lemma get_W (k: W) : map.get m_W k = getF_W k.
  Proof.
    unfold m_W, getF_W. rewrite map.get_putmany_dec. rewrite !(map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity.
  Qed.

  Lemma mrel_W : @mrel Mem memW m_W.
  Proof.
    intros a b Ha H. rewrite get_W in H. unfold getF_W in H.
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
      rewrite (nth_big codeW (a - 8192 + 2 ^ 32)) in H by (cbn; lia).
      rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
    - assert (E1: (a - 8192) mod 2 ^ 32 = a - 8192) by (apply Z.mod_small; lia). rewrite E1 in H.
      destruct (Z_lt_ge_dec a 8196) as [L2|G2].
      + assert (Hc: a = 8192 \/ a = 8193 \/ a = 8194 \/ a = 8195) by lia.
        destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memW; cbn; injection H as <-; reflexivity.
      + rewrite (nth_big codeW (a - 8192)) in H by (cbn; lia).
        destruct (Z_lt_ge_dec a 16384) as [L3|G3].
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia).
          rewrite E2 in H. rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384 + 2 ^ 32)) in H by (rewrite List.repeat_length; lia). discriminate H.
        * assert (E2: (a - 16384) mod 2 ^ 32 = a - 16384) by (apply Z.mod_small; lia). rewrite E2 in H.
          destruct (Z_lt_ge_dec a 16388) as [L4|G4].
          -- assert (Hc: a = 16384 \/ a = 16385 \/ a = 16386 \/ a = 16387) by lia.
             destruct Hc as [H0|[H0|[H0|H0]]]; subst a; cbn in H; unfold memW; cbn; injection H as <-; reflexivity.
          -- rewrite (nth_big (List.repeat Byte.x00 4) (a - 16384)) in H by (rewrite List.repeat_length; lia). discriminate H.
  Qed.

  Lemma load_code_W : @coqutil.Map.Memory.load_Z 32 _ m_W (ZToReg 8192 : W) 4 = Some 40995.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_W) getF_W get_W).
    vm_compute. reflexivity.
  Qed.

  Lemma load_data_W : @coqutil.Map.Memory.load_Z 32 _ m_W (ZToReg 16384 : W) 4 = Some 0.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_W) getF_W get_W).
    vm_compute. reflexivity.
  Qed.

  Lemma store_ex_W (v: ZmodDef.bits (8 * Z.of_nat 4)) : exists m2, Memory.store_bytes 4 m_W (ZToReg 16384 : W) v = Some m2.
  Proof.
    unfold Memory.store_bytes. unfold coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes.
    rewrite LittleEndianList.length_le_split.
    unfold coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_W) getF_W get_W).
    assert (Hl: List.option_all (List.map getF_W (coqutil.Map.Memory.footprint (ZToReg 16384 : W) 4)) = Some (List.repeat Byte.x00 4)) by (vm_compute; reflexivity).
    rewrite Hl. eexists. reflexivity.
  Qed.

  Lemma sgetr_W1 : sgetr s_W 1 = ZToReg 16384.
  Proof. change (sgetr (s_mem 4) 1 = ZToReg 16384). exact (sgetr_1 4). Qed.

  Lemma rel_W : rel st_pu s_W.
  Proof.
    pose proof (rel_wit 4) as (H1 & _). split.
    - intros i Hi. unfold st_pu. rewrite (supd_other st_x PC _ (R_bitvector_32 (xreg i)) (not_eq_sym (xreg_ne_PC i Hi))). exact (H1 i Hi).
    - rewrite st_pu_PC. reflexivity.
  Qed.


  Lemma va_eq_W : add_vec (sget st_pu (ridx (Regidx (subrange_vec_dec (Ox"0000A023" : mword 32) 19 15)))) (sign_extend' 32 (concat_vec (subrange_vec_dec (Ox"0000A023" : mword 32) 31 25) (subrange_vec_dec (Ox"0000A023" : mword 32) 11 7))) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000A023" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_pu. rewrite supd_other by discriminate. unfold st_x, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma addr_eq_W : Zmod.add (sgetr s_W (ridx (Regidx (subrange_vec_dec (Ox"0000A023" : mword 32) 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (concat_vec (subrange_vec_dec (Ox"0000A023" : mword 32) 31 25) (subrange_vec_dec (Ox"0000A023" : mword 32) 11 7)))) = (ZToReg 16384 : W).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000A023" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    assert (E2: sint (concat_vec (subrange_vec_dec (Ox"0000A023" : mword 32) 31 25) (subrange_vec_dec (Ox"0000A023" : mword 32) 11 7)) = 0) by (vm_compute; reflexivity).
    rewrite E1, E2, sgetr_W1. vm_compute. reflexivity.
  Qed.

  Theorem step_wit_sw_U :
    exists st'' s'' mem'', runm sail_step (st_pu, memW) = Some (tt, (st'', mem''))
      /\ exec_free (run1 RV32IM) s_W = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ @mrel Mem mem'' (getMem s''.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    destruct (store_ex_W (regToInt32 (sgetr s_W (ridx (Regidx (subrange_vec_dec (Ox"0000A023" : mword 32) 24 20)))))) as [m2 Hm2].
    refine (sail_step_sw_U st_pu memW s_W ram_region ram_region ram_region 40995 m2 st_pu_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact rel_W.
    - exact mrel_W.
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
    - exact load_code_W.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"0000A023" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold sw_hyp. cbv zeta.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      + vm_compute. reflexivity.
      + rewrite (st_pu_other mstatus ltac:(discriminate) ltac:(discriminate)). rewrite !st_u_other by discriminate. vm_compute. reflexivity.
      + rewrite va_eq_W. vm_compute. reflexivity.
      + rewrite va_eq_W. rewrite st_pu_regions. vm_compute. reflexivity.
      + reflexivity.
      + rewrite va_eq_W. vm_compute. reflexivity.
      + rewrite addr_eq_W. change (mpcsrs s_W) with cs_u. change (mpmode s_W) with Spec.Machine.User. vm_compute. reflexivity.
      + rewrite addr_eq_W. exact Hm2.
    - rewrite (st_pu_other elp ltac:(discriminate) ltac:(discriminate)), (st_u_other elp ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). to_st0. vm_compute. reflexivity.
  Qed.
End WitW.
