(** * Témoins des pas FENCE et JAL en mode Utilisateur, à 0x2000 sur [st_pu]

    [step_wit_fence_U] (mot 0x0000000F) et [step_wit_jump_U] (mot 0x008000EF, [jal x1, 8]) instancient [SailStepUC.sail_step_fence_U] et [SailStepUB.sail_step_jump_U] au même état que
    [SailStepWitU.step_wit_compute_U] ([st_pu] : privilège User, PMP du processus 0, pc = 0x2000, fenêtre de code [0x2000, 0x3000)), avec les quatre octets du mot à 0x2000 des deux mémoires.
    Toutes les hypothèses des théorèmes sont vraies ensemble.

    Axiomes : ceux de [SailStepUB], [SailStepUC] et [SailResetWit]. *)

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
  Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailDecExecA Aizelin.Sail.SailDecExecWit2 Aizelin.Sail.SailDecExecWitM Aizelin.Sail.SailStepA Aizelin.Sail.SailStepUA Aizelin.Sail.SailDecExecB Aizelin.Sail.SailDecExecC Aizelin.Sail.SailStepRunB Aizelin.Sail.SailStepB Aizelin.Sail.SailStepUB Aizelin.Sail.SailStepUC Aizelin.Sail.SailStepWitU.
Import Defs.
Local Open Scope Z_scope.

Definition memF : pmem := fun a => if Z.eqb a 8192 then 15 else 0.
Definition bytesF : list Init.Byte.byte := Byte.x0f :: Byte.x00 :: Byte.x00 :: Byte.x00 :: nil.

Section WitF.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_F : Mem := map.of_list_word_at (ZToReg 8192 : W) bytesF.
  Definition s_F : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 8192) (ZToReg 8196) m_F (ZToReg 8192 :: ZToReg 8193 :: ZToReg 8194 :: ZToReg 8195 :: nil) nil None) EmptyMetricLog)
      cs_u Spec.Machine.User.

  Lemma mrel_F : @mrel Mem memF m_F.
  Proof.
    intros a b Ha H. unfold m_F in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 8192 : W) = 8192) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 8192 : W)) = (a - 8192) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0. destruct Ha as [Ha0 Ha1]. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    rewrite Hu in H. destruct Ha as [Ha0 Ha1].
    destruct (Z_lt_ge_dec a 8192) as [Hlt|Hge].
    - exfalso. assert (Hn: nth_error bytesF (Z.to_nat ((a - 8192) mod 2 ^ 32)) = None).
      { apply nth_error_None. cbn [bytesF length]. assert (Hm: (a - 8192) mod 2 ^ 32 = a - 8192 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia). rewrite Hm. lia. }
      rewrite Hn in H. discriminate H.
    - rewrite (Z.mod_small (a - 8192) (2 ^ 32)) in H by lia.
      assert (Hc: a = 8192 \/ a = 8193 \/ a = 8194 \/ a = 8195 \/ 8196 <= a) by lia.
      destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memF; cbn; try (injection H as <-; reflexivity).
      exfalso. assert (Hn: nth_error bytesF (Z.to_nat (a - 8192)) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_F : @coqutil.Map.Memory.load_Z 32 _ m_F (ZToReg 8192 : W) 4 = Some 15.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_F.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesF (ZToReg 8192 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.

  Lemma rel_F : rel st_pu s_F.
  Proof.
    pose proof (rel_wit 4) as (H1 & _). split.
    - intros i Hi. unfold st_pu. rewrite (supd_other st_x PC _ (R_bitvector_32 (xreg i)) (not_eq_sym (xreg_ne_PC i Hi))). exact (H1 i Hi).
    - rewrite st_pu_PC. reflexivity.
  Qed.

  Theorem step_wit_fence_U :
    exists st'' s'', runmB sail_step (st_pu, memF) = Some (tt, (st'', memF))
      /\ exec_free (run1 RV32IM) s_F = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s_F.(mpbase).(MetricRiscvMachine.getMachine)
      /\ exists b, run sail_pro st_pu = Some (tt, supd st_pu minstret_increment b)
           /\ st'' minstret = (if b then add_vec_int (st_pu minstret) 1 else st_pu minstret).
  Proof.
    refine (sail_step_fence_U st_pu memF s_F ram_region ram_region 15 st_pu_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact rel_F.
    - exact mrel_F.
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
    - exact load_F.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"0000000F" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold fam_fence. left. split; vm_compute; reflexivity.
    - rewrite (st_pu_other elp ltac:(discriminate) ltac:(discriminate)), (st_u_other elp ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). to_st0. vm_compute. reflexivity.
  Qed.
End WitF.

Definition memJ : pmem := fun a => if Z.eqb a 8192 then 239 else if Z.eqb a 8194 then 128 else 0.
Definition bytesJ : list Init.Byte.byte := Byte.xef :: Byte.x00 :: Byte.x80 :: Byte.x00 :: nil.

Section WitJ.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_J : Mem := map.of_list_word_at (ZToReg 8192 : W) bytesJ.
  Definition s_J : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 8192) (ZToReg 8196) m_J (ZToReg 8192 :: ZToReg 8193 :: ZToReg 8194 :: ZToReg 8195 :: nil) nil None) EmptyMetricLog)
      cs_u Spec.Machine.User.

  Lemma mrel_J : @mrel Mem memJ m_J.
  Proof.
    intros a b Ha H. unfold m_J in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 8192 : W) = 8192) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 8192 : W)) = (a - 8192) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0. destruct Ha as [Ha0 Ha1]. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    rewrite Hu in H. destruct Ha as [Ha0 Ha1].
    destruct (Z_lt_ge_dec a 8192) as [Hlt|Hge].
    - exfalso. assert (Hn: nth_error bytesJ (Z.to_nat ((a - 8192) mod 2 ^ 32)) = None).
      { apply nth_error_None. cbn [bytesJ length]. assert (Hm: (a - 8192) mod 2 ^ 32 = a - 8192 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia). rewrite Hm. lia. }
      rewrite Hn in H. discriminate H.
    - rewrite (Z.mod_small (a - 8192) (2 ^ 32)) in H by lia.
      assert (Hc: a = 8192 \/ a = 8193 \/ a = 8194 \/ a = 8195 \/ 8196 <= a) by lia.
      destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memJ; cbn; try (injection H as <-; reflexivity).
      exfalso. assert (Hn: nth_error bytesJ (Z.to_nat (a - 8192)) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_J : @coqutil.Map.Memory.load_Z 32 _ m_J (ZToReg 8192 : W) 4 = Some 8388847.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_J.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesJ (ZToReg 8192 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.

  Lemma rel_J : rel st_pu s_J.
  Proof.
    pose proof (rel_wit 4) as (H1 & _). split.
    - intros i Hi. unfold st_pu. rewrite (supd_other st_x PC _ (R_bitvector_32 (xreg i)) (not_eq_sym (xreg_ne_PC i Hi))). exact (H1 i Hi).
    - rewrite st_pu_PC. reflexivity.
  Qed.

  Theorem step_wit_jump_U :
    exists st'' s'', runm sail_step (st_pu, memJ) = Some (tt, (st'', memJ))
      /\ exec_free (run1 RV32IM) s_J = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'').
  Proof.
    refine (sail_step_jump_U st_pu memJ s_J ram_region ram_region 8388847 st_pu_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact rel_J.
    - exact mrel_J.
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
    - exact load_J.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"008000EF" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold fam_jump, fam_jal. right. left. vm_compute. reflexivity.
    - intros w Hw. assert (Hw': w = (Ox"008000EF" : mword 32)) by (apply mw_ext_gen; rewrite Hw; vm_compute; reflexivity). subst w.
      unfold jump_hyp, branch_hyp, fam_jal, fam_jalr, known.
      refine (conj (conj _ (conj _ (conj _ (conj _ (conj _ _))))) (conj _ _)).
      all: try (intros Hk; exfalso; vm_compute in Hk; congruence).
      intros _. rewrite st_pu_PC. vm_compute. reflexivity.
    - rewrite (st_pu_other elp ltac:(discriminate) ltac:(discriminate)), (st_u_other elp ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). to_st0. vm_compute. reflexivity.
  Qed.
End WitJ.

