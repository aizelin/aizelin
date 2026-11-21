(** * Témoins des pas LB, LH, LBU, LHU, SB, SH en mode Machine (engendré par scripts/sail-gen-wit-narrow.py M)

    À l'état du reset (pc = 0) : le mot est lu à l'adresse 0 et l'accès (lecture ou écriture de n octets) porte sur la même adresse.

    Même méthode que [SailStepWitD et SailStepWitE] ; toutes les hypothèses des théorèmes sont vraies ensemble ; le mot de l'instruction est celui du nom du témoin.

    Axiomes : ceux des pas correspondants et de [SailDecExecWitM] ou [SailStepWitU]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Map.OfListWord coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Utility.Monads riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging riscv.Platform.Memory.
Require Import riscv.Platform.Run.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode
  Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailReset Aizelin.Sail.SailResetWit
  Aizelin.Sail.SailDecExecA Aizelin.Sail.SailDecExecWit2 Aizelin.Sail.SailDecExecWitM Aizelin.Sail.SailExec Aizelin.Sail.SailDecExecA Aizelin.Sail.SailStepA Aizelin.Sail.SailDecExecD Aizelin.Sail.SailStepLW Aizelin.Sail.SailStepSW.
Require Import Aizelin.Sail.SailStepLB Aizelin.Sail.SailStepLH Aizelin.Sail.SailStepLBU Aizelin.Sail.SailStepLHU Aizelin.Sail.SailStepSB Aizelin.Sail.SailStepSH.
Import Defs.
Local Open Scope Z_scope.

(** Mémoire de Sail : les octets de 0x00000083 (petit-boutiste : 0x83, 0x00, 0x00, 0x00) à l'adresse 0, le reste nul. *)
Definition memLB : pmem := fun a => if Z.eqb a 0 then 131 else 0.

Definition bytesLB : list Init.Byte.byte := Byte.x83 :: Byte.x00 :: Byte.x00 :: Byte.x00 :: nil.

Section WitLB.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_LB : Mem := map.of_list_word_at (ZToReg 0 : W) bytesLB.
  Definition s_LB : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 0) (ZToReg 4) m_LB (ZToReg 0 :: ZToReg 1 :: ZToReg 2 :: ZToReg 3 :: nil) nil None) EmptyMetricLog)
      cs_reset Spec.Machine.Machine.

  Lemma mrel_LB : @mrel Mem memLB m_LB.
  Proof.
    intros a b Ha H. unfold m_LB in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 0 : W) = 0) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 0 : W)) = a).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0, Z.sub_0_r, Z.mod_mod by lia. apply Z.mod_small. lia. }
    rewrite Hu in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hc: a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ 4 <= a) by lia.
    destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memLB; cbn; try (injection H as <-; reflexivity).
    exfalso. assert (Hn: nth_error bytesLB (Z.to_nat a) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_LB : @coqutil.Map.Memory.load_Z 32 _ m_LB (ZToReg 0 : W) 4 = Some 131.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_LB.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesLB (ZToReg 0 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.


  Lemma get_LB (k: W) : map.get m_LB k = nth_error bytesLB (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W)))).
  Proof. unfold m_LB. rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity. Qed.

  Lemma load_data_LB : @coqutil.Map.Memory.load_Z 32 _ m_LB (ZToReg 0 : W) 1 = Some 131.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LB) (fun k: W => nth_error bytesLB (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W))))) get_LB).
    vm_compute. reflexivity.
  Qed.

  Lemma m_pcLB : st_m PC = st_reset PC.
  Proof. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. reflexivity. Qed.

  Theorem step_wit_lb_M :
    exists st'' s'', runm sail_step (st_m, memLB) = Some (tt, (st'', memLB))
      /\ exec_free (run1 RV32IM) s_LB = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s_LB.(mpbase).(MetricRiscvMachine.getMachine).

  Proof.
    refine (sail_step_lb_M st_m memLB s_LB ram_region ram_region ram_region 131 131 st_m_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact (rel_witM 4).
    - exact mrel_LB.
    - exact m_priv.
    - rewrite m_pcLB. to_st0. vm_compute. reflexivity.
    - exact m_htif.
    - exact m_hi_off.
    - rewrite m_regions, m_pcLB. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pcLB. to_st0. vm_compute. reflexivity.
    - rewrite m_regions, m_pcLB. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pcLB. to_st0. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact load_LB.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"00000083" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold lb_hyp. cbv zeta.
      refine (conj _ (conj m_mprv (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + rewrite m_regions. vm_compute. reflexivity.
      + reflexivity.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + assert (Ea: Zmod.add (sgetr s_LB (ridx (Regidx (subrange_vec_dec (Ox"00000083" : mword 32) 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"00000083" : mword 32) 31 20))) = (ZToReg 0 : W)) by (vm_compute; reflexivity).
        rewrite Ea. exact load_data_LB.
    - rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. to_st0. vm_compute. reflexivity.
  Qed.
End WitLB.

(** Mémoire de Sail : les octets de 0x00001083 (petit-boutiste : 0x83, 0x10, 0x00, 0x00) à l'adresse 0, le reste nul. *)
Definition memLH : pmem := fun a => if Z.eqb a 0 then 131 else if Z.eqb a 1 then 16 else 0.

Definition bytesLH : list Init.Byte.byte := Byte.x83 :: Byte.x10 :: Byte.x00 :: Byte.x00 :: nil.

Section WitLH.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_LH : Mem := map.of_list_word_at (ZToReg 0 : W) bytesLH.
  Definition s_LH : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 0) (ZToReg 4) m_LH (ZToReg 0 :: ZToReg 1 :: ZToReg 2 :: ZToReg 3 :: nil) nil None) EmptyMetricLog)
      cs_reset Spec.Machine.Machine.

  Lemma mrel_LH : @mrel Mem memLH m_LH.
  Proof.
    intros a b Ha H. unfold m_LH in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 0 : W) = 0) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 0 : W)) = a).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0, Z.sub_0_r, Z.mod_mod by lia. apply Z.mod_small. lia. }
    rewrite Hu in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hc: a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ 4 <= a) by lia.
    destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memLH; cbn; try (injection H as <-; reflexivity).
    exfalso. assert (Hn: nth_error bytesLH (Z.to_nat a) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_LH : @coqutil.Map.Memory.load_Z 32 _ m_LH (ZToReg 0 : W) 4 = Some 4227.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_LH.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesLH (ZToReg 0 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.


  Lemma get_LH (k: W) : map.get m_LH k = nth_error bytesLH (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W)))).
  Proof. unfold m_LH. rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity. Qed.

  Lemma load_data_LH : @coqutil.Map.Memory.load_Z 32 _ m_LH (ZToReg 0 : W) 2 = Some 4227.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LH) (fun k: W => nth_error bytesLH (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W))))) get_LH).
    vm_compute. reflexivity.
  Qed.

  Lemma m_pcLH : st_m PC = st_reset PC.
  Proof. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. reflexivity. Qed.

  Theorem step_wit_lh_M :
    exists st'' s'', runm sail_step (st_m, memLH) = Some (tt, (st'', memLH))
      /\ exec_free (run1 RV32IM) s_LH = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s_LH.(mpbase).(MetricRiscvMachine.getMachine).

  Proof.
    refine (sail_step_lh_M st_m memLH s_LH ram_region ram_region ram_region 4227 4227 st_m_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact (rel_witM 4).
    - exact mrel_LH.
    - exact m_priv.
    - rewrite m_pcLH. to_st0. vm_compute. reflexivity.
    - exact m_htif.
    - exact m_hi_off.
    - rewrite m_regions, m_pcLH. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pcLH. to_st0. vm_compute. reflexivity.
    - rewrite m_regions, m_pcLH. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pcLH. to_st0. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact load_LH.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"00001083" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold lh_hyp. cbv zeta.
      refine (conj _ (conj m_mprv (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + rewrite m_regions. vm_compute. reflexivity.
      + reflexivity.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + assert (Ea: Zmod.add (sgetr s_LH (ridx (Regidx (subrange_vec_dec (Ox"00001083" : mword 32) 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"00001083" : mword 32) 31 20))) = (ZToReg 0 : W)) by (vm_compute; reflexivity).
        rewrite Ea. exact load_data_LH.
    - rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. to_st0. vm_compute. reflexivity.
  Qed.
End WitLH.

(** Mémoire de Sail : les octets de 0x00004083 (petit-boutiste : 0x83, 0x40, 0x00, 0x00) à l'adresse 0, le reste nul. *)
Definition memLBU : pmem := fun a => if Z.eqb a 0 then 131 else if Z.eqb a 1 then 64 else 0.

Definition bytesLBU : list Init.Byte.byte := Byte.x83 :: Byte.x40 :: Byte.x00 :: Byte.x00 :: nil.

Section WitLBU.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_LBU : Mem := map.of_list_word_at (ZToReg 0 : W) bytesLBU.
  Definition s_LBU : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 0) (ZToReg 4) m_LBU (ZToReg 0 :: ZToReg 1 :: ZToReg 2 :: ZToReg 3 :: nil) nil None) EmptyMetricLog)
      cs_reset Spec.Machine.Machine.

  Lemma mrel_LBU : @mrel Mem memLBU m_LBU.
  Proof.
    intros a b Ha H. unfold m_LBU in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 0 : W) = 0) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 0 : W)) = a).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0, Z.sub_0_r, Z.mod_mod by lia. apply Z.mod_small. lia. }
    rewrite Hu in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hc: a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ 4 <= a) by lia.
    destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memLBU; cbn; try (injection H as <-; reflexivity).
    exfalso. assert (Hn: nth_error bytesLBU (Z.to_nat a) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_LBU : @coqutil.Map.Memory.load_Z 32 _ m_LBU (ZToReg 0 : W) 4 = Some 16515.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_LBU.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesLBU (ZToReg 0 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.


  Lemma get_LBU (k: W) : map.get m_LBU k = nth_error bytesLBU (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W)))).
  Proof. unfold m_LBU. rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity. Qed.

  Lemma load_data_LBU : @coqutil.Map.Memory.load_Z 32 _ m_LBU (ZToReg 0 : W) 1 = Some 131.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LBU) (fun k: W => nth_error bytesLBU (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W))))) get_LBU).
    vm_compute. reflexivity.
  Qed.

  Lemma m_pcLBU : st_m PC = st_reset PC.
  Proof. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. reflexivity. Qed.

  Theorem step_wit_lbu_M :
    exists st'' s'', runm sail_step (st_m, memLBU) = Some (tt, (st'', memLBU))
      /\ exec_free (run1 RV32IM) s_LBU = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s_LBU.(mpbase).(MetricRiscvMachine.getMachine).

  Proof.
    refine (sail_step_lbu_M st_m memLBU s_LBU ram_region ram_region ram_region 16515 131 st_m_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact (rel_witM 4).
    - exact mrel_LBU.
    - exact m_priv.
    - rewrite m_pcLBU. to_st0. vm_compute. reflexivity.
    - exact m_htif.
    - exact m_hi_off.
    - rewrite m_regions, m_pcLBU. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pcLBU. to_st0. vm_compute. reflexivity.
    - rewrite m_regions, m_pcLBU. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pcLBU. to_st0. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact load_LBU.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"00004083" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold lbu_hyp. cbv zeta.
      refine (conj _ (conj m_mprv (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + rewrite m_regions. vm_compute. reflexivity.
      + reflexivity.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + assert (Ea: Zmod.add (sgetr s_LBU (ridx (Regidx (subrange_vec_dec (Ox"00004083" : mword 32) 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"00004083" : mword 32) 31 20))) = (ZToReg 0 : W)) by (vm_compute; reflexivity).
        rewrite Ea. exact load_data_LBU.
    - rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. to_st0. vm_compute. reflexivity.
  Qed.
End WitLBU.

(** Mémoire de Sail : les octets de 0x00005083 (petit-boutiste : 0x83, 0x50, 0x00, 0x00) à l'adresse 0, le reste nul. *)
Definition memLHU : pmem := fun a => if Z.eqb a 0 then 131 else if Z.eqb a 1 then 80 else 0.

Definition bytesLHU : list Init.Byte.byte := Byte.x83 :: Byte.x50 :: Byte.x00 :: Byte.x00 :: nil.

Section WitLHU.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_LHU : Mem := map.of_list_word_at (ZToReg 0 : W) bytesLHU.
  Definition s_LHU : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 0) (ZToReg 4) m_LHU (ZToReg 0 :: ZToReg 1 :: ZToReg 2 :: ZToReg 3 :: nil) nil None) EmptyMetricLog)
      cs_reset Spec.Machine.Machine.

  Lemma mrel_LHU : @mrel Mem memLHU m_LHU.
  Proof.
    intros a b Ha H. unfold m_LHU in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 0 : W) = 0) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 0 : W)) = a).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0, Z.sub_0_r, Z.mod_mod by lia. apply Z.mod_small. lia. }
    rewrite Hu in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hc: a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ 4 <= a) by lia.
    destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memLHU; cbn; try (injection H as <-; reflexivity).
    exfalso. assert (Hn: nth_error bytesLHU (Z.to_nat a) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_LHU : @coqutil.Map.Memory.load_Z 32 _ m_LHU (ZToReg 0 : W) 4 = Some 20611.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_LHU.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesLHU (ZToReg 0 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.


  Lemma get_LHU (k: W) : map.get m_LHU k = nth_error bytesLHU (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W)))).
  Proof. unfold m_LHU. rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity. Qed.

  Lemma load_data_LHU : @coqutil.Map.Memory.load_Z 32 _ m_LHU (ZToReg 0 : W) 2 = Some 20611.
  Proof.
    unfold coqutil.Map.Memory.load_Z, coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_LHU) (fun k: W => nth_error bytesLHU (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W))))) get_LHU).
    vm_compute. reflexivity.
  Qed.

  Lemma m_pcLHU : st_m PC = st_reset PC.
  Proof. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. reflexivity. Qed.

  Theorem step_wit_lhu_M :
    exists st'' s'', runm sail_step (st_m, memLHU) = Some (tt, (st'', memLHU))
      /\ exec_free (run1 RV32IM) s_LHU = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s_LHU.(mpbase).(MetricRiscvMachine.getMachine).

  Proof.
    refine (sail_step_lhu_M st_m memLHU s_LHU ram_region ram_region ram_region 20611 20611 st_m_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact (rel_witM 4).
    - exact mrel_LHU.
    - exact m_priv.
    - rewrite m_pcLHU. to_st0. vm_compute. reflexivity.
    - exact m_htif.
    - exact m_hi_off.
    - rewrite m_regions, m_pcLHU. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pcLHU. to_st0. vm_compute. reflexivity.
    - rewrite m_regions, m_pcLHU. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pcLHU. to_st0. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact load_LHU.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"00005083" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold lhu_hyp. cbv zeta.
      refine (conj _ (conj m_mprv (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + rewrite m_regions. vm_compute. reflexivity.
      + reflexivity.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + assert (Ea: Zmod.add (sgetr s_LHU (ridx (Regidx (subrange_vec_dec (Ox"00005083" : mword 32) 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"00005083" : mword 32) 31 20))) = (ZToReg 0 : W)) by (vm_compute; reflexivity).
        rewrite Ea. exact load_data_LHU.
    - rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. to_st0. vm_compute. reflexivity.
  Qed.
End WitLHU.

(** Mémoire de Sail : les octets de 0x00000023 (petit-boutiste : 0x23, 0x00, 0x00, 0x00) à l'adresse 0, le reste nul. *)
Definition memSB : pmem := fun a => if Z.eqb a 0 then 35 else 0.

Definition bytesSB : list Init.Byte.byte := Byte.x23 :: Byte.x00 :: Byte.x00 :: Byte.x00 :: nil.

Section WitSB.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_SB : Mem := map.of_list_word_at (ZToReg 0 : W) bytesSB.
  Definition s_SB : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 0) (ZToReg 4) m_SB (ZToReg 0 :: ZToReg 1 :: ZToReg 2 :: ZToReg 3 :: nil) nil None) EmptyMetricLog)
      cs_reset Spec.Machine.Machine.

  Lemma mrel_SB : @mrel Mem memSB m_SB.
  Proof.
    intros a b Ha H. unfold m_SB in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 0 : W) = 0) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 0 : W)) = a).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0, Z.sub_0_r, Z.mod_mod by lia. apply Z.mod_small. lia. }
    rewrite Hu in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hc: a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ 4 <= a) by lia.
    destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memSB; cbn; try (injection H as <-; reflexivity).
    exfalso. assert (Hn: nth_error bytesSB (Z.to_nat a) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_SB : @coqutil.Map.Memory.load_Z 32 _ m_SB (ZToReg 0 : W) 4 = Some 35.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_SB.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesSB (ZToReg 0 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.

  Lemma get_SB (k: W) : map.get m_SB k = nth_error bytesSB (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W)))).
  Proof. unfold m_SB. rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity. Qed.

  Lemma store_ex_SB (v: ZmodDef.bits (8 * Z.of_nat 1)) : exists m2, Memory.store_bytes 1 m_SB (ZToReg 0 : W) v = Some m2.
  Proof.
    unfold Memory.store_bytes. unfold coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes.
    rewrite LittleEndianList.length_le_split.
    unfold coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_SB) (fun k: W => nth_error bytesSB (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W))))) get_SB).
    assert (Hl: List.option_all (List.map (fun k: W => nth_error bytesSB (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W))))) (coqutil.Map.Memory.footprint (ZToReg 0 : W) 1)) = Some (List.firstn 1 bytesSB)) by (vm_compute; reflexivity).
    rewrite Hl. eexists. reflexivity.
  Qed.

  Lemma m_pcSB : st_m PC = st_reset PC.
  Proof. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. reflexivity. Qed.

  Theorem step_wit_sb_M :
    exists st'' s'' mem'', runm sail_step (st_m, memSB) = Some (tt, (st'', mem''))
      /\ exec_free (run1 RV32IM) s_SB = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ @mrel Mem mem'' (getMem s''.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    destruct (store_ex_SB (regToInt8 (sgetr s_SB (ridx (Regidx (subrange_vec_dec (Ox"00000023" : mword 32) 24 20)))))) as [m2 Hm2].
    refine (sail_step_sb_M st_m memSB s_SB ram_region ram_region ram_region 35 m2 st_m_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact (rel_witM 4).
    - exact mrel_SB.
    - exact m_priv.
    - rewrite m_pcSB. to_st0. vm_compute. reflexivity.
    - exact m_htif.
    - exact m_hi_off.
    - rewrite m_regions, m_pcSB. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pcSB. to_st0. vm_compute. reflexivity.
    - rewrite m_regions, m_pcSB. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pcSB. to_st0. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact load_SB.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"00000023" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold sb_hyp. cbv zeta.
      refine (conj _ (conj m_mprv (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + rewrite m_regions. vm_compute. reflexivity.
      + reflexivity.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + assert (Ea: Zmod.add (sgetr s_SB (ridx (Regidx (subrange_vec_dec (Ox"00000023" : mword 32) 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (concat_vec (subrange_vec_dec (Ox"00000023" : mword 32) 31 25) (subrange_vec_dec (Ox"00000023" : mword 32) 11 7)))) = (ZToReg 0 : W)) by (vm_compute; reflexivity).
        rewrite Ea. exact Hm2.
    - rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. to_st0. vm_compute. reflexivity.
  Qed.
End WitSB.

(** Mémoire de Sail : les octets de 0x00001023 (petit-boutiste : 0x23, 0x10, 0x00, 0x00) à l'adresse 0, le reste nul. *)
Definition memSH : pmem := fun a => if Z.eqb a 0 then 35 else if Z.eqb a 1 then 16 else 0.

Definition bytesSH : list Init.Byte.byte := Byte.x23 :: Byte.x10 :: Byte.x00 :: Byte.x00 :: nil.

Section WitSH.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_SH : Mem := map.of_list_word_at (ZToReg 0 : W) bytesSH.
  Definition s_SH : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 0) (ZToReg 4) m_SH (ZToReg 0 :: ZToReg 1 :: ZToReg 2 :: ZToReg 3 :: nil) nil None) EmptyMetricLog)
      cs_reset Spec.Machine.Machine.

  Lemma mrel_SH : @mrel Mem memSH m_SH.
  Proof.
    intros a b Ha H. unfold m_SH in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 0 : W) = 0) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 0 : W)) = a).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0, Z.sub_0_r, Z.mod_mod by lia. apply Z.mod_small. lia. }
    rewrite Hu in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hc: a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ 4 <= a) by lia.
    destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memSH; cbn; try (injection H as <-; reflexivity).
    exfalso. assert (Hn: nth_error bytesSH (Z.to_nat a) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_SH : @coqutil.Map.Memory.load_Z 32 _ m_SH (ZToReg 0 : W) 4 = Some 4131.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_SH.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesSH (ZToReg 0 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.

  Lemma get_SH (k: W) : map.get m_SH k = nth_error bytesSH (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W)))).
  Proof. unfold m_SH. rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)). reflexivity. Qed.

  Lemma store_ex_SH (v: ZmodDef.bits (8 * Z.of_nat 2)) : exists m2, Memory.store_bytes 2 m_SH (ZToReg 0 : W) v = Some m2.
  Proof.
    unfold Memory.store_bytes. unfold coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes.
    rewrite LittleEndianList.length_le_split.
    unfold coqutil.Map.Memory.load_bytes.
    rewrite (List.map_ext (map.get m_SH) (fun k: W => nth_error bytesSH (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W))))) get_SH).
    assert (Hl: List.option_all (List.map (fun k: W => nth_error bytesSH (Z.to_nat (Zmod.unsigned (Zmod.sub k (ZToReg 0 : W))))) (coqutil.Map.Memory.footprint (ZToReg 0 : W) 2)) = Some (List.firstn 2 bytesSH)) by (vm_compute; reflexivity).
    rewrite Hl. eexists. reflexivity.
  Qed.

  Lemma m_pcSH : st_m PC = st_reset PC.
  Proof. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. reflexivity. Qed.

  Theorem step_wit_sh_M :
    exists st'' s'' mem'', runm sail_step (st_m, memSH) = Some (tt, (st'', mem''))
      /\ exec_free (run1 RV32IM) s_SH = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ @mrel Mem mem'' (getMem s''.(mpbase).(MetricRiscvMachine.getMachine)).
  Proof.
    destruct (store_ex_SH (regToInt16 (sgetr s_SH (ridx (Regidx (subrange_vec_dec (Ox"00001023" : mword 32) 24 20)))))) as [m2 Hm2].
    refine (sail_step_sh_M st_m memSH s_SH ram_region ram_region ram_region 4131 m2 st_m_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact (rel_witM 4).
    - exact mrel_SH.
    - exact m_priv.
    - rewrite m_pcSH. to_st0. vm_compute. reflexivity.
    - exact m_htif.
    - exact m_hi_off.
    - rewrite m_regions, m_pcSH. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pcSH. to_st0. vm_compute. reflexivity.
    - rewrite m_regions, m_pcSH. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pcSH. to_st0. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact load_SH.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"00001023" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold sh_hyp. cbv zeta.
      refine (conj _ (conj m_mprv (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + rewrite m_regions. vm_compute. reflexivity.
      + reflexivity.
      + vm_compute. reflexivity.
      + vm_compute. reflexivity.
      + assert (Ea: Zmod.add (sgetr s_SH (ridx (Regidx (subrange_vec_dec (Ox"00001023" : mword 32) 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (concat_vec (subrange_vec_dec (Ox"00001023" : mword 32) 31 25) (subrange_vec_dec (Ox"00001023" : mword 32) 11 7)))) = (ZToReg 0 : W)) by (vm_compute; reflexivity).
        rewrite Ea. exact Hm2.
    - rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. to_st0. vm_compute. reflexivity.
  Qed.
End WitSH.
