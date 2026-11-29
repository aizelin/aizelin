(** * Témoins du pas de SRET : [sret] au pc de reset (mode Machine) et à 0x2000 (mode Utilisateur)

    [step_wit_sret_M] instancie [SailStepSret.sail_step_sret_M] à l'état du reset ([st_m], pc = 0, PMP éteinte) avec les quatre octets de 0x10200073 à l'adresse 0 des deux mémoires ;
    [step_wit_sret_U] instancie [SailStepSret.sail_step_sret_U] à [st_pu] (processus 0, pc = 0x2000, fenêtre de code de la PMP) avec les mêmes octets à 0x2000.  Toutes les hypothèses des
    deux théorèmes sont vraies ensemble (le fetch, le décodage [SailDecSret.dec_SRET], la PMA et la PMP, l'hypothèse [elp]).  Le pas entre en trap illégal : [mcause] = 2, [mepc] = pc du
    [sret], [mtval] = 0x10200073, pc d'arrivée = base de [mtvec], privilège [Machine] des deux côtés.  Même méthode que [SailStepWitEc] et [SailStepWitT] ([ecall]).

    Axiomes : ceux de [SailStepSret], [SailDecExecWitM] et [SailResetWit]. *)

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
  Aizelin.Sail.SailStepA Aizelin.Sail.SailStepEcall Aizelin.Sail.SailStepWitU Aizelin.Sail.SailStepWitT Aizelin.Sail.SailDecSret Aizelin.Sail.SailStepSret.
Import Defs.
Local Open Scope Z_scope.

(** ---- SRET en mode Machine au pc de reset ---- *)

Definition memSM : pmem := fun a => if Z.eqb a 0 then 115 else if Z.eqb a 2 then 32 else if Z.eqb a 3 then 16 else 0.
Definition bytesS : list Init.Byte.byte := Byte.x73 :: Byte.x00 :: Byte.x20 :: Byte.x10 :: nil.

Lemma m_pcS : st_m PC = st_reset PC.
Proof. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. reflexivity. Qed.

Section WitSM.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_SM : Mem := map.of_list_word_at (ZToReg 0 : W) bytesS.
  Definition s_SM : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 0) (ZToReg 4) m_SM (ZToReg 0 :: ZToReg 1 :: ZToReg 2 :: ZToReg 3 :: nil) nil None) EmptyMetricLog)
      cs_reset Spec.Machine.Machine.

  Lemma mrel_SM : @mrel Mem memSM m_SM.
  Proof.
    intros a b Ha H. unfold m_SM in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 0 : W) = 0) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 0 : W)) = a).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0, Z.sub_0_r, Z.mod_mod by lia. apply Z.mod_small. lia. }
    rewrite Hu in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hc: a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ 4 <= a) by lia.
    destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memSM; cbn; try (injection H as <-; reflexivity).
    exfalso. assert (Hn: nth_error bytesS (Z.to_nat a) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_SM : @coqutil.Map.Memory.load_Z 32 _ m_SM (ZToReg 0 : W) 4 = Some 0x10200073.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_SM.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesS (ZToReg 0 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.

  Theorem step_wit_sret_M :
    exists st'' s'', runm sail_step (st_m, memSM) = Some (tt, (st'', memSM))
      /\ exec_free (run1 RV32IM) s_SM = OEarly s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ st'' cur_privilege = Machine /\ mpmode s'' = Spec.Machine.Machine
      /\ uint (st'' mcause) = 2 /\ st'' mepc = st_m PC /\ uint (st'' mtval) = 0x10200073
      /\ st'' PC = concat_vec (_get_Mtvec_Base (st_m mtvec)) (('b"00") : mword 2)
      /\ st'' mstatus = trap_ms (st_m mstatus) Machine.
  Proof.
    exact (sail_step_sret_M st_m memSM s_SM ram_region ram_region 0x10200073 st_m_InvM (rel_witM 4) mrel_SM m_priv eq_refl
                ltac:(rewrite m_pcS; to_st0; vm_compute; reflexivity) m_htif m_hi_off
                ltac:(rewrite m_regions, m_pcS; to_st0; vm_compute; reflexivity) eq_refl
                ltac:(rewrite m_pcS; to_st0; vm_compute; reflexivity)
                ltac:(rewrite m_regions, m_pcS; to_st0; vm_compute; reflexivity) eq_refl
                ltac:(rewrite m_pcS; to_st0; vm_compute; reflexivity)
                ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) load_SM ltac:(vm_compute; reflexivity) eq_refl
                ltac:(rewrite st_m_other by discriminate; rewrite st_m0_other by discriminate; to_st0; vm_compute; reflexivity)).
  Qed.
End WitSM.

(** ---- SRET en mode Utilisateur à 0x2000 ---- *)

Definition memSU : pmem := fun a => if Z.eqb a 8192 then 115 else if Z.eqb a 8194 then 32 else if Z.eqb a 8195 then 16 else 0.

Section WitSU.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_SU : Mem := map.of_list_word_at (ZToReg 8192 : W) bytesS.
  Definition s_SU : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 8192) (ZToReg 8196) m_SU (ZToReg 8192 :: ZToReg 8193 :: ZToReg 8194 :: ZToReg 8195 :: nil) nil None) EmptyMetricLog)
      cs_u Spec.Machine.User.

  Lemma mrel_SU : @mrel Mem memSU m_SU.
  Proof.
    intros a b Ha H. unfold m_SU in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 8192 : W) = 8192) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 8192 : W)) = (a - 8192) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0. destruct Ha as [Ha0 Ha1]. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    rewrite Hu in H. destruct Ha as [Ha0 Ha1].
    destruct (Z_lt_ge_dec a 8192) as [Hlt|Hge].
    - exfalso. assert (Hn: nth_error bytesS (Z.to_nat ((a - 8192) mod 2 ^ 32)) = None).
      { apply nth_error_None. cbn [bytesS length]. assert (Hm: (a - 8192) mod 2 ^ 32 = a - 8192 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia). rewrite Hm. lia. }
      rewrite Hn in H. discriminate H.
    - rewrite (Z.mod_small (a - 8192) (2 ^ 32)) in H by lia.
      assert (Hc: a = 8192 \/ a = 8193 \/ a = 8194 \/ a = 8195 \/ 8196 <= a) by lia.
      destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memSU; cbn; try (injection H as <-; reflexivity).
      exfalso. assert (Hn: nth_error bytesS (Z.to_nat (a - 8192)) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_SU : @coqutil.Map.Memory.load_Z 32 _ m_SU (ZToReg 8192 : W) 4 = Some 0x10200073.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_SU.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesS (ZToReg 8192 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.

  Lemma rel_SU : rel st_pu s_SU.
  Proof.
    pose proof (rel_wit 4) as (H1 & _). split.
    - intros i Hi. unfold st_pu. rewrite (supd_other st_x PC _ (R_bitvector_32 (xreg i)) (not_eq_sym (xreg_ne_PC i Hi))). exact (H1 i Hi).
    - rewrite st_pu_PC. reflexivity.
  Qed.

  Theorem step_wit_sret_U :
    exists st'' s'', runm sail_step (st_pu, memSU) = Some (tt, (st'', memSU))
      /\ exec_free (run1 RV32IM) s_SU = OEarly s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ st'' cur_privilege = Machine /\ mpmode s'' = Spec.Machine.Machine
      /\ uint (st'' mcause) = 2 /\ st'' mepc = to_mw (ZToReg 8192 : W) /\ uint (st'' mtval) = 0x10200073
      /\ st'' PC = concat_vec (_get_Mtvec_Base (st_pu mtvec)) (('b"00") : mword 2)
      /\ st'' mstatus = trap_ms (st_pu mstatus) User.
  Proof.
    rewrite <- st_pu_PC.
    refine (sail_step_sret_U st_pu memSU s_SU ram_region ram_region 0x10200073 st_pu_InvM rel_SU mrel_SU st_pu_priv eq_refl _ st_pu_htif _ _ _ _ _ _ _ _ load_SU _ _ _).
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
End WitSU.
