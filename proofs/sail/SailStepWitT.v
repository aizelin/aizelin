(** * Témoins des pas de MRET (mode Machine) et d'ECALL (mode Utilisateur)

    [step_wit_mret_M] instancie [SailStepMret.sail_step_mret_M_cond] à l'état du reset ([st_m] : mode Machine, PMP éteinte, région PMA [ram_region], [pc] = 0) avec une mémoire de Sail [memR]
    et une machine de la spécification [s_R] dont les quatre octets à l'adresse 0 sont ceux du mot 0x30200073 ([mret]).  Au reset [mepc] = 0 et le champ MPP de [mstatus] vaut 0 : le pas retourne donc au pc 0 en mode User
    ([uint (st'' PC) = 0], privilège [User] des deux côtés).

    [step_wit_ecall_U] instancie [SailStepUEcall.sail_step_ecall_U_cond] à l'état User de [SailStepWitU] ([st_pu] : privilège User, PMP du processus 0, [pc] = 0x2000, fenêtre de code
    [0x2000, 0x3000) exécutable) avec une mémoire dont les quatre octets à 0x2000 sont ceux du mot 0x00000073 ([ecall]).  Le pas entre en trap : privilège [Machine] des deux côtés,
    [mcause] = 8, [mepc] = 0x2000, pc d'arrivée = base de [mtvec], [mstatus] = [trap_ms] avec MPP = User.

    Les deux témoins sont CONDITIONNELS au décodage Sail du mot ([dec_MRET_h], [dec_ECALL_h] : variables de section, lemmes non encore démontrés).  Toutes les autres hypothèses des théorèmes sont
    démontrées vraies à ces états.

    Axiomes : ceux de [SailStepMret], [SailStepUEcall], [SailDecExecWitM] et [SailResetWit]. *)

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
  Aizelin.Sail.SailStepA Aizelin.Sail.SailStepMret Aizelin.Sail.SailStepEcall Aizelin.Sail.SailStepUEcall Aizelin.Sail.SailStepWitU.
Import Defs.
Local Open Scope Z_scope.

(** ---- MRET au reset ---- *)

Definition memR : pmem := fun a => if Z.eqb a 0 then 115 else if Z.eqb a 2 then 32 else if Z.eqb a 3 then 48 else 0.
Definition bytesR : list Init.Byte.byte := Byte.x73 :: Byte.x00 :: Byte.x20 :: Byte.x30 :: nil.

Lemma m_pcR : st_m PC = st_reset PC.
Proof. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. reflexivity. Qed.

Lemma m_mepc_apc0 : uint (apc (st_m mepc)) = 0.
Proof. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. to_st0. vm_compute. reflexivity. Qed.

Lemma m_mpp0 : uint (_get_Mstatus_MPP (st_m mstatus)) = 0.
Proof. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. to_st0. vm_compute. reflexivity. Qed.

Section WitR.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Variable dec_MRET_h : forall (w: mword 32) (st: sstate), known w 0xFFFFFFFF 0x30200073 -> run (encdec_backwards w) st = Some (MRET tt, st).

  Definition m_R : Mem := map.of_list_word_at (ZToReg 0 : W) bytesR.
  Definition s_R : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 0) (ZToReg 4) m_R (ZToReg 0 :: ZToReg 1 :: ZToReg 2 :: ZToReg 3 :: nil) nil None) EmptyMetricLog)
      cs_reset Spec.Machine.Machine.

  Lemma mrel_R : @mrel Mem memR m_R.
  Proof.
    intros a b Ha H. unfold m_R in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 0 : W) = 0) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 0 : W)) = a).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0, Z.sub_0_r, Z.mod_mod by lia. apply Z.mod_small. lia. }
    rewrite Hu in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hc: a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ 4 <= a) by lia.
    destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memR; cbn; try (injection H as <-; reflexivity).
    exfalso. assert (Hn: nth_error bytesR (Z.to_nat a) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_R : @coqutil.Map.Memory.load_Z 32 _ m_R (ZToReg 0 : W) 4 = Some 807403635.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_R.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesR (ZToReg 0 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.

  Theorem step_wit_mret_M :
    exists st'' s'', runm sail_step (st_m, memR) = Some (tt, (st'', memR))
      /\ exec_free (run1 RV32IM) s_R = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ st'' cur_privilege = User /\ mpmode s'' = Spec.Machine.User
      /\ uint (st'' PC) = 0.
  Proof.
    destruct (sail_step_mret_M_cond dec_MRET_h st_m memR s_R ram_region ram_region 807403635 st_m_InvM (rel_witM 4) mrel_R m_priv eq_refl
                ltac:(rewrite m_pcR; to_st0; vm_compute; reflexivity) m_htif m_hi_off
                ltac:(rewrite m_regions, m_pcR; to_st0; vm_compute; reflexivity) eq_refl
                ltac:(rewrite m_pcR; to_st0; vm_compute; reflexivity)
                ltac:(rewrite m_regions, m_pcR; to_st0; vm_compute; reflexivity) eq_refl
                ltac:(rewrite m_pcR; to_st0; vm_compute; reflexivity)
                ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) load_R ltac:(vm_compute; reflexivity) eq_refl
                ltac:(rewrite st_m_other by discriminate; rewrite st_m0_other by discriminate; to_st0; vm_compute; reflexivity))
      as (st'' & s'' & R1 & E & Rl & Sn & HI & Dp & HPC & HM).
    exists st'', s''. refine (conj R1 (conj E (conj Rl (conj Sn (conj HI _))))).
    assert (Hm: st'' cur_privilege = User /\ mpmode s'' = Spec.Machine.User).
    { destruct HM as [(Hc & H3) | (Hc & H0)].
      - rewrite m_mpp0 in H3. discriminate H3.
      - destruct Dp as [(Hu & _) | Dp]; [rewrite Hc in Hu; discriminate Hu | exact Dp]. }
    refine (conj (proj1 Hm) (conj (proj2 Hm) _)).
    rewrite HPC. exact m_mepc_apc0.
  Qed.
End WitR.

(** ---- ECALL en mode Utilisateur à 0x2000 ---- *)

Definition memE : pmem := fun a => if Z.eqb a 8192 then 115 else 0.
Definition bytesE : list Init.Byte.byte := Byte.x73 :: Byte.x00 :: Byte.x00 :: Byte.x00 :: nil.

Section WitE.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Variable dec_ECALL_h : forall (w: mword 32) (st: sstate), known w 0xFFFFFFFF 0x73 -> run (encdec_backwards w) st = Some (ECALL tt, st).

  Definition m_E : Mem := map.of_list_word_at (ZToReg 8192 : W) bytesE.
  Definition s_E : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 8192) (ZToReg 8196) m_E (ZToReg 8192 :: ZToReg 8193 :: ZToReg 8194 :: ZToReg 8195 :: nil) nil None) EmptyMetricLog)
      cs_u Spec.Machine.User.

  Lemma mrel_E : @mrel Mem memE m_E.
  Proof.
    intros a b Ha H. unfold m_E in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 8192 : W) = 8192) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 8192 : W)) = (a - 8192) mod 2 ^ 32).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0. destruct Ha as [Ha0 Ha1]. rewrite (Z.mod_small a (2 ^ 32)) by lia. reflexivity. }
    rewrite Hu in H. destruct Ha as [Ha0 Ha1].
    destruct (Z_lt_ge_dec a 8192) as [Hlt|Hge].
    - exfalso. assert (Hn: nth_error bytesE (Z.to_nat ((a - 8192) mod 2 ^ 32)) = None).
      { apply nth_error_None. cbn [bytesE length]. assert (Hm: (a - 8192) mod 2 ^ 32 = a - 8192 + 2 ^ 32) by (symmetry; apply Z.mod_unique_pos with (q := -1); lia). rewrite Hm. lia. }
      rewrite Hn in H. discriminate H.
    - rewrite (Z.mod_small (a - 8192) (2 ^ 32)) in H by lia.
      assert (Hc: a = 8192 \/ a = 8193 \/ a = 8194 \/ a = 8195 \/ 8196 <= a) by lia.
      destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memE; cbn; try (injection H as <-; reflexivity).
      exfalso. assert (Hn: nth_error bytesE (Z.to_nat (a - 8192)) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_E : @coqutil.Map.Memory.load_Z 32 _ m_E (ZToReg 8192 : W) 4 = Some 115.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_E.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesE (ZToReg 8192 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.

  Lemma rel_E : rel st_pu s_E.
  Proof.
    pose proof (rel_wit 4) as (H1 & _). split.
    - intros i Hi. unfold st_pu. rewrite (supd_other st_x PC _ (R_bitvector_32 (xreg i)) (not_eq_sym (xreg_ne_PC i Hi))). exact (H1 i Hi).
    - rewrite st_pu_PC. reflexivity.
  Qed.

  Theorem step_wit_ecall_U :
    exists st'' s'', runm sail_step (st_pu, memE) = Some (tt, (st'', memE))
      /\ exec_free (run1 RV32IM) s_E = OEarly s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ st'' cur_privilege = Machine /\ mpmode s'' = Spec.Machine.Machine
      /\ uint (st'' mcause) = 8 /\ st'' mepc = to_mw (ZToReg 8192 : W)
      /\ st'' PC = concat_vec (_get_Mtvec_Base (st_pu mtvec)) (('b"00") : mword 2)
      /\ st'' mstatus = trap_ms (st_pu mstatus) User.
  Proof.
    rewrite <- st_pu_PC.
    refine (sail_step_ecall_U_cond dec_ECALL_h st_pu memE s_E ram_region ram_region 115 st_pu_InvM rel_E mrel_E st_pu_priv eq_refl _ st_pu_htif _ _ _ _ _ _ _ _ load_E _ _ _).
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
End WitE.
