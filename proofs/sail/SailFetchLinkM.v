(** * Lien du fetch Sail avec celui de la spécification en mode Machine : le même mot est lu des deux côtés

    [fetch_link_M] : sous [InvM], [rel], [mrel], une PMP quelconque ([pmp_hi_off], donc [pmpCheck] accepte les deux lectures de deux octets : [hp_M]), des régions PMA exécutables
    qui apparient les deux moitiés, [pmp_gate] de la spécification pour l'accès [Fetch] et [isXAddr4B] (le pc est une adresse exécutable de la spécification), si les quatre octets sont
    en mémoire de la spécification ([load_Z] = [z]) alors le [fetch] de Sail lit deux moitiés [ilo] et [ihi] sans changer l'état, leur concaténation vaut [z] et
    [exec_free (loadWord Fetch (spc s))] de la spécification rend [z] sans rien changer (hors compteurs de métriques).  Le mot lu des deux côtés est donc le même.

    Restent à la charge de l'appelant : [isRVC ilo = false] (le cœur n'a pas de Zca ; [isRVC_false_of_concat] le tire de [z mod 4 = 3], les deux bits bas du mot valant 11) et la composition avec [InvM_decexec_*] sur le mot [concat_vec ihi ilo].

    Axiomes : ceux de [SailFetchOkM], [SailInvMemP] et [SailEquivMem]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.FreeMonad.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv
  Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailDecodeBridge Aizelin.Sail.SailEquivMem
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailPmpRel Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailCsrInstCfg Aizelin.Sail.SailPmpAllowM Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailNoCsr Aizelin.Sail.SailInvNoncsr Aizelin.Sail.SailInvMem Aizelin.Sail.SailInvMemP
  Aizelin.Sail.SailFetchOkM Aizelin.Sail.SailFetchLink.
Import Defs.
Local Open Scope Z_scope.

Lemma memval_split4 (mem: pmem) (a: Z) :
  memval_nat mem a 4 = Z.lor (memval_nat mem a 2) (Z.shiftl (memval_nat mem (a + 2) 2) 16).
Proof.
  cbn [memval_nat].
  replace (a + 1 + 1) with (a + 2) by lia. replace (a + 1 + 1 + 1) with (a + 2 + 1) by lia.
  set (A := mem a mod 256). set (B := mem (a + 1) mod 256). set (C := mem (a + 2) mod 256). set (D := mem (a + 2 + 1) mod 256).
  repeat (rewrite ?Z.shiftl_lor, ?Z.shiftl_0_l, ?Z.lor_0_r).
  repeat (rewrite ?Z.shiftl_shiftl by lia).
  change (8 + 8) with 16. change (8 + 16) with 24.
  repeat (rewrite ?Z.lor_assoc).
  reflexivity.
Qed.

Lemma lor_shiftl16_mod4 (x y: Z) : (Z.lor (Z.shiftl x 16) y) mod 4 = y mod 4.
Proof.
  assert (G: forall a, a mod 4 = Z.land a 3).
  { intros a. pose proof (Z.land_ones a 2 ltac:(lia)) as H. change (Z.ones 2) with 3 in H. rewrite H. reflexivity. }
  rewrite (G (Z.lor _ y)), (G y), Z.land_lor_distr_l. rewrite <- (G (Z.shiftl x 16)).
  assert (E: Z.shiftl x 16 mod 4 = 0).
  { rewrite Z.shiftl_mul_pow2 by lia. replace (x * 2 ^ 16) with ((x * 2 ^ 14) * 4) by ring. apply Z.mod_mul. lia. }
  rewrite E. rewrite Z.lor_0_l. reflexivity.
Qed.

(** Un mot de 32 bits dont les deux bits bas valent 11 n'est pas une instruction compressée : [isRVC ilo = false]. *)
Lemma isRVC_false_of_concat (ilo ihi: mword (8 * 2)) (z: Z) :
  uint (concat_vec ihi ilo) = z -> z mod 4 = 3 -> isRVC ilo = false.
Proof.
  intros Hz H4. rewrite uint_concat in Hz by lia. subst z. rewrite lor_shiftl16_mod4 in H4.
  unfold isRVC. apply Bool.negb_false_iff. apply eq_vec_true_iff. apply mword_eq_uintP. rewrite uint_subrange by lia.
  change (1 - 0 + 1) with 2. rewrite Z.shiftr_0_r. change (2 ^ 2) with 4. refine (eq_trans H4 _). reflexivity.
Qed.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Theorem fetch_link_M (st: sstate) (mem: pmem) (s: MPrivMachine) (reg1 reg2: PMA_Region) (z: Z) :
    InvM st (mpcsrs s) -> rel st s -> @mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine -> uint (st PC) mod 4 = 0 -> st htif_tohost_base = None -> pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (st PC))) 2 = Some reg1 ->
    (reg1.(PMA_Region_attributes)).(PMA_executable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 (st PC))) 2 = true ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (add_vec_int (st PC) 2))) 2 = Some reg2 ->
    (reg2.(PMA_Region_attributes)).(PMA_executable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 (add_vec_int (st PC) 2))) 2 = true ->
    pmp_gate Fetch s.(mpcsrs) s.(mpmode) (ld_access Fetch) (regToZ_unsigned (spc s)) 4 = true ->
    isXAddr4B (spc s) (getXAddrs s.(mpbase).(MetricRiscvMachine.getMachine)) = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) (spc s) 4 = Some z ->
    exists ilo ihi: mword (8 * 2),
      runm (fetch tt) (st, mem) = Some ((if isRVC ilo then F_RVC ilo else F_Base (concat_vec ihi ilo)), (st, mem))
      /\ uint (concat_vec ihi ilo) = z
      /\ exists m1, exec_free (Spec.Machine.loadWord Fetch (spc s)) s
           = ONormal (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)
               (mkMPrivMachine (mkMetricRiscvMachine s.(mpbase).(MetricRiscvMachine.getMachine) m1) s.(mpcsrs) s.(mpmode)).
  Proof.
    intros HI Hrel Hmr Hc Ha Hh Hhi Hm1 Hr1 Hal1 Hm2 Hr2 Hal2 Hg Hx Hl.
    pose proof (inv_pmp st _ (proj1 HI)) as Hpmp.
    pose proof (unlocked4_of_rel st _ (csr_rel_P_of_N st _ (proj1 (proj1 HI)))) as Hun.
    pose proof (proj2 Hrel) as Hpc.
    assert (Hu: uint (st PC) = Zmod.unsigned (spc s)) by (rewrite Hpc, uint_to_mw; reflexivity).
    pose proof (Zmod.unsigned_range (spc s)) as Rs. change (2 ^ 32) with 4294967296 in Rs.
    assert (Rs': 0 <= Zmod.unsigned (spc s) < 4294967296) by (destruct Rs as [R|[R|R]]; [exact R | discriminate R | lia]).
    assert (Hmod: Zmod.unsigned (spc s) mod 4 = 0) by (rewrite <- Hu; exact Ha).
    pose proof (Z.div_mod (Zmod.unsigned (spc s)) 4 ltac:(lia)) as Hdm.
    assert (Hlast: Zmod.unsigned (spc s) + 4 <= 4294967296) by lia.
    assert (Hadd: uint (add_vec_int (st PC) 2) = Zmod.unsigned (spc s) + 2).
    { unfold add_vec_int. rewrite uint_add_vec. rewrite (uint_of_int 32 2) by lia. rewrite Hu.
      change (2 mod 2 ^ 32) with 2. apply Z.mod_small. change (2 ^ 32) with 4294967296 in *. lia. }
    assert (Hp1: run (pmpCheck (Physaddr (zero_extend' 34 (st PC))) 2 (InstructionFetch tt) Machine) st = Some (None, st)).
    { refine (hp_M st _ 2 (InstructionFetch tt) Spec.Machine.Instr _ _ _ _ _ Hpmp Hun Hhi _ _ _).
      - right; left; reflexivity.
      - rewrite uint_zext34. lia.
      - right; right; reflexivity. }
    assert (Hp2: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec_int (st PC) 2))) 2 (InstructionFetch tt) Machine) st = Some (None, st)).
    { refine (hp_M st _ 2 (InstructionFetch tt) Spec.Machine.Instr _ _ _ _ _ Hpmp Hun Hhi _ _ _).
      - right; left; reflexivity.
      - rewrite uint_zext34. rewrite Hadd. lia.
      - right; right; reflexivity. }
    destruct (runm_fetch_M_ok st mem reg1 reg2 Hc Ha Hh Hp1 Hm1 Hr1 Hal1 Hp2 Hm2 Hr2 Hal2) as (ilo & ihi & Hlo & Hhi' & Hrun).
    assert (E1: bv_unsigned (zero_extend' 34 (st PC)) = Zmod.unsigned (spc s)) by (rewrite <- Hu, <- uint_zext34, uint_bv'; reflexivity).
    assert (E2: bv_unsigned (zero_extend' 34 (add_vec_int (st PC) 2)) = Zmod.unsigned (spc s) + 2) by (rewrite <- Hadd, <- uint_zext34, uint_bv'; reflexivity).
    rewrite E1 in Hlo. rewrite E2 in Hhi'.
    pose proof (load_Z_mem mem _ (spc s) z Hmr Hlast Hl) as Hz.
    exists ilo, ihi. split; [exact Hrun|]. split.
    - rewrite uint_concat by lia. rewrite Hz, memval_split4, Hlo, Hhi'. rewrite Z.lor_comm. reflexivity.
    - assert (Hlb: Memory.load_bytes 4 (getMem (mpbase s)) (spc s) = Some (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) by (cbv beta; rewrite Hl; reflexivity).
      destruct (exec_fetchw s (spc s) _ Hg Hx Hlb) as [m1 E]. exists m1. exact E.
  Qed.
End T.
