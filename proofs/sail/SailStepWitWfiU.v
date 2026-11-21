(** * Témoin du pas de WFI en mode Utilisateur : [wfi] à 0x2000

    [step_wit_wfi_U] instancie [SailStepWfiU.sail_step_wfi_U_cond] (avec [dec_WFI] de [SailDecWfi], [Hnop] et [Hav] = [eq_refl], la configuration corrigée du cœur
    [wfi_available_to_user_mode = true]) à l'état User de [SailStepWitU] ([st_pu], pc = 0x2000, fenêtre de code [0x2000, 0x3000) exécutable) avec une mémoire dont les quatre octets
    à 0x2000 sont ceux du mot 0x10500073 ([wfi]).  Le pas retire comme en mode Machine : [pc] + 4, privilège User des deux côtés, [mstatus.TW] = 0 à cet état.

    Axiomes : ceux de [SailStepWfiU], [SailDecWfi] et [SailStepWitU]. *)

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
  Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailDecExecA Aizelin.Sail.SailDecExecWit2 Aizelin.Sail.SailDecExecWitM
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailMretBits Aizelin.Sail.SailTrap
  Aizelin.Sail.SailStepA Aizelin.Sail.SailStepWfi Aizelin.Sail.SailStepWfiU Aizelin.Sail.SailDecWfi Aizelin.Sail.SailStepWitU.
Import Defs.
Local Open Scope Z_scope.

Definition memWU : pmem := fun a => if Z.eqb a 8192 then 115 else if Z.eqb a 8194 then 80 else if Z.eqb a 8195 then 16 else 0.
Definition bytesWU : list Init.Byte.byte := Byte.x73 :: Byte.x00 :: Byte.x50 :: Byte.x10 :: nil.

Section WitWU.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_WU : Mem := map.of_list_word_at (ZToReg 8192 : W) bytesWU.
  Definition s_WU : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 8192) (ZToReg 8196) m_WU (ZToReg 8192 :: ZToReg 8193 :: ZToReg 8194 :: ZToReg 8195 :: nil) nil None) EmptyMetricLog)
      cs_u Spec.Machine.User.

  Lemma mrel_WU : @mrel Mem memWU m_WU.
  Proof.
    intros a b Ha H. unfold m_WU in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 8192 : W) = 8192) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 8192 : W)) = (a - 8192) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0. destruct Ha as [Ha0 Ha1]. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    rewrite Hu in H. destruct Ha as [Ha0 Ha1].
    destruct (Z_lt_ge_dec a 8192) as [Hlt|Hge].
    - exfalso. assert (Hn: nth_error bytesWU (Z.to_nat ((a - 8192) mod 2 ^ 32)) = None).
      { apply nth_error_None. cbn [bytesWU length]. assert (Hm: (a - 8192) mod 2 ^ 32 = a - 8192 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia). rewrite Hm. lia. }
      rewrite Hn in H. discriminate H.
    - rewrite (Z.mod_small (a - 8192) (2 ^ 32)) in H by lia.
      assert (Hc: a = 8192 \/ a = 8193 \/ a = 8194 \/ a = 8195 \/ 8196 <= a) by lia.
      destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memWU; cbn; try (injection H as <-; reflexivity).
      exfalso. assert (Hn: nth_error bytesWU (Z.to_nat (a - 8192)) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_WU : @coqutil.Map.Memory.load_Z 32 _ m_WU (ZToReg 8192 : W) 4 = Some 273678451.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_WU.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesWU (ZToReg 8192 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.

  Lemma rel_WU : rel st_pu s_WU.
  Proof.
    pose proof (rel_wit 4) as (H1 & _). split.
    - intros i Hi. unfold st_pu. rewrite (supd_other st_x PC _ (R_bitvector_32 (xreg i)) (not_eq_sym (xreg_ne_PC i Hi))). exact (H1 i Hi).
    - rewrite st_pu_PC. reflexivity.
  Qed.

  Theorem step_wit_wfi_U :
    exists st'' s'', runm (sail_step_w true) (st_pu, memWU) = Some (tt, (st'', memWU))
      /\ exec_free (run1 RV32IM) s_WU = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ mpmode s'' = Spec.Machine.User /\ st'' cur_privilege = User
      /\ exists b, run sail_pro st_pu = Some (tt, supd st_pu minstret_increment b)
           /\ st'' minstret = (if b then add_vec_int (st_pu minstret) 1 else st_pu minstret).
  Proof.
    refine (sail_step_wfi_U_cond dec_WFI true eq_refl eq_refl st_pu memWU s_WU ram_region ram_region 273678451 st_pu_InvM rel_WU mrel_WU st_pu_priv eq_refl _ st_pu_htif _ _ _ _ _ _ _ _ load_WU _ _ _).
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - rewrite st_pu_regions, st_pu_PC. vm_compute. reflexivity.
    - reflexivity.
    - rewrite st_pu_PC. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - reflexivity.
    - rewrite (st_pu_other elp ltac:(discriminate) ltac:(discriminate)), (st_u_other elp ltac:(discriminate) ltac:(discriminate) ltac:(discriminate) ltac:(discriminate)). to_st0. vm_compute. reflexivity.
  Qed.
End WitWU.
