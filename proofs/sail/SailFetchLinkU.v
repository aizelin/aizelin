(** * Lien du fetch Sail avec celui de la spécification en mode Utilisateur : le même mot est lu des deux côtés

    [fetch_link_U] : comme [SailFetchLinkM.fetch_link_M], mais en mode U : [cur_privilege = User] et [mpmode s = User].  La PMP n'est plus ouverte d'office :
    c'est [pmp_gate] de la spécification (accès [Fetch], 4 octets, [pmp_ok ... User Instr]) qui accepte la lecture, et [pmp_ok_sub2] (un accès de quatre octets aligné et chacune
    de ses deux moitiés de deux octets tiennent dans le même mot de PMP, donc se décident pareil) puis [pmpCheck_user_of_pmp_ok_F] en tirent les deux [pmpCheck] des deux lectures de Sail.
    Même conclusion : le [fetch] de Sail lit deux moitiés [ilo], [ihi] sans changer l'état, [uint (concat_vec ihi ilo) = z], et le [loadWord Fetch] de la spécification rend [z].

    Restent à la charge de l'appelant : [isRVC ilo = false] ([SailFetchLinkM.isRVC_false_of_concat]) et la composition avec [InvM_decexec_*].

    Axiomes : ceux de [SailFetchOk], [SailPmpAllowF] et [SailEquivMem]. *)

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
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailCsrInstCfg Aizelin.Sail.SailPmpAllowM Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailNoCsr Aizelin.Sail.SailInvNoncsr Aizelin.Sail.SailInvMem Aizelin.Sail.SailInvMemP
  Aizelin.Sail.SailPmpDenyF Aizelin.Sail.SailPmpAllowF Aizelin.Sail.SailFetchOk Aizelin.Sail.SailFetchLink Aizelin.Sail.SailFetchLinkM.
Import Defs.
Local Open Scope Z_scope.

(** Un accès de 4 octets aligné et chacune de ses deux moitiés se décident pareil. *)
Lemma pmp_ok_sub2 cfg0 a0 a1 a2 a3 md at_ (a: Z) :
  0 <= a -> a mod 4 = 0 ->
  Logic.and (PmpSpec.pmp_ok cfg0 a0 a1 a2 a3 md at_ a 4 = PmpSpec.pmp_ok cfg0 a0 a1 a2 a3 md at_ a 2)
      (PmpSpec.pmp_ok cfg0 a0 a1 a2 a3 md at_ a 4 = PmpSpec.pmp_ok cfg0 a0 a1 a2 a3 md at_ (a + 2) 2).
Proof.
  intros H0 Hm.
  assert (E1: (a + 4 - 1) / 4 = a / 4) by (Z.to_euclidean_division_equations; lia).
  assert (E2: (a + 2 - 1) / 4 = a / 4) by (Z.to_euclidean_division_equations; lia).
  assert (E3: (a + 2) / 4 = a / 4) by (Z.to_euclidean_division_equations; lia).
  assert (E4: (a + 2 + 2 - 1) / 4 = a / 4) by (Z.to_euclidean_division_equations; lia).
  split; unfold PmpSpec.pmp_ok.
  - rewrite E1, E2. reflexivity.
  - rewrite E1, E3, E4. reflexivity.
Qed.

Section T.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Theorem fetch_link_U (st: sstate) (mem: pmem) (s: MPrivMachine) (reg1 reg2: PMA_Region) (z: Z) :
    InvM st (mpcsrs s) -> rel st s -> @mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User -> s.(mpmode) = Spec.Machine.User -> uint (st PC) mod 4 = 0 -> st htif_tohost_base = None ->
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
    intros HI Hrel Hmr Hc Hsm Ha Hh Hm1 Hr1 Hal1 Hm2 Hr2 Hal2 Hg Hx Hl.
    pose proof (inv_pmp st _ (proj1 HI)) as Hpmp.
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
    assert (HF: exists f, run (accessFaultFromAccessType (InstructionFetch tt)) st = Some (f, st)) by (eexists; reflexivity).
    destruct HF as [f HF].
    assert (Hgu: PmpSpec.pmp_ok (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) Spec.Machine.User Spec.Machine.Instr (Zmod.unsigned (spc s)) 4 = true).
    { unfold pmp_gate, pmp_okR in Hg. rewrite Hsm in Hg. cbn [ld_access] in Hg. exact Hg. }
    destruct (pmp_ok_sub2 (r_pmpcfg0 s.(mpcsrs)) (r_pmpaddr0 s.(mpcsrs)) (r_pmpaddr1 s.(mpcsrs)) (r_pmpaddr2 s.(mpcsrs)) (r_pmpaddr3 s.(mpcsrs)) Spec.Machine.User Spec.Machine.Instr (Zmod.unsigned (spc s)) ltac:(lia) Hmod) as [S1 S2].
    assert (Hp1: run (pmpCheck (Physaddr (zero_extend' 34 (st PC))) 2 (InstructionFetch tt) User) st = Some (None, st)).
    { refine (pmpCheck_user_of_pmp_ok_F st _ _ _ _ _ (zero_extend' 34 (st PC)) 2 (InstructionFetch tt) Spec.Machine.Instr f Hpmp ltac:(lia) (conj eq_refl eq_refl) HF _).
      rewrite uint_zext34, Hu, <- S1. exact Hgu. }
    assert (Hp2: run (pmpCheck (Physaddr (zero_extend' 34 (add_vec_int (st PC) 2))) 2 (InstructionFetch tt) User) st = Some (None, st)).
    { refine (pmpCheck_user_of_pmp_ok_F st _ _ _ _ _ (zero_extend' 34 (add_vec_int (st PC) 2)) 2 (InstructionFetch tt) Spec.Machine.Instr f Hpmp ltac:(lia) (conj eq_refl eq_refl) HF _).
      rewrite uint_zext34, Hadd, <- S2. exact Hgu. }
    destruct (runm_fetch_U_ok st mem reg1 reg2 Hc Ha Hh Hp1 Hm1 Hr1 Hal1 Hp2 Hm2 Hr2 Hal2) as (ilo & ihi & Hlo & Hhi' & Hrun).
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
