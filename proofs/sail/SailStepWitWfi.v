(** * Témoin du pas de WFI en mode Machine : [wfi] au pc de reset

    [step_wit_wfi_M] instancie [SailStepWfi.sail_step_wfi_M_cond] à l'état du reset ([st_m], pc = 0, PMP éteinte) avec les quatre octets de 0x10500073 à l'adresse 0 des deux mémoires.
    Le pas retire [wfi] sans effet : pc d'arrivée = 4, privilège [Machine] des deux côtés, avec [wfi_is_nop = true].  Conditionnel au décodage Sail du mot ([dec_WFI_h], variable de section).

    Axiomes : ceux de [SailStepWfi], [SailDecExecWitM] et [SailResetWit]. *)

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
  Aizelin.Sail.SailStepA Aizelin.Sail.SailStepWfi Aizelin.Sail.SailStepWitT.
Import Defs.
Local Open Scope Z_scope.

Definition memJW : pmem := fun a => if Z.eqb a 0 then 115 else if Z.eqb a 2 then 80 else if Z.eqb a 3 then 16 else 0.
Definition bytesJW : list Init.Byte.byte := Byte.x73 :: Byte.x00 :: Byte.x50 :: Byte.x10 :: nil.

Lemma m_pcJW : st_m PC = st_reset PC.
Proof. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. reflexivity. Qed.

Section WitJW.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Variable dec_WFI_h : forall (w: mword 32) (st: sstate), known w 0xFFFFFFFF 0x10500073 -> run (encdec_backwards w) st = Some (WFI tt, st).

  Definition m_JW : Mem := map.of_list_word_at (ZToReg 0 : W) bytesJW.
  Definition s_JW : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 0) (ZToReg 4) m_JW (ZToReg 0 :: ZToReg 1 :: ZToReg 2 :: ZToReg 3 :: nil) nil None) EmptyMetricLog)
      cs_reset Spec.Machine.Machine.

  Lemma mrel_JW : @mrel Mem memJW m_JW.
  Proof.
    intros a b Ha H. unfold m_JW in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 0 : W) = 0) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 0 : W)) = a).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0, Z.sub_0_r, Z.mod_mod by lia. apply Z.mod_small. lia. }
    rewrite Hu in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hc: a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ 4 <= a) by lia.
    destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memJW; cbn; try (injection H as <-; reflexivity).
    exfalso. assert (Hn: nth_error bytesJW (Z.to_nat a) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_JW : @coqutil.Map.Memory.load_Z 32 _ m_JW (ZToReg 0 : W) 4 = Some 273678451.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_JW.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesJW (ZToReg 0 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.

  Theorem step_wit_wfi_M :
    exists st'' s'', runm (sail_step_w true) (st_m, memJW) = Some (tt, (st'', memJW))
      /\ exec_free (run1 RV32IM) s_JW = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ mpmode s'' = Spec.Machine.Machine /\ st'' cur_privilege = Machine
      /\ exists b, run sail_pro st_m = Some (tt, supd st_m minstret_increment b)
           /\ st'' minstret = (if b then add_vec_int (st_m minstret) 1 else st_m minstret).
  Proof.
    exact (sail_step_wfi_M_cond dec_WFI_h true eq_refl st_m memJW s_JW ram_region ram_region 273678451 st_m_InvM (rel_witM 4) mrel_JW m_priv eq_refl
                ltac:(rewrite m_pcJW; to_st0; vm_compute; reflexivity) m_htif m_hi_off
                ltac:(rewrite m_regions, m_pcJW; to_st0; vm_compute; reflexivity) eq_refl
                ltac:(rewrite m_pcJW; to_st0; vm_compute; reflexivity)
                ltac:(rewrite m_regions, m_pcJW; to_st0; vm_compute; reflexivity) eq_refl
                ltac:(rewrite m_pcJW; to_st0; vm_compute; reflexivity)
                ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) load_JW ltac:(vm_compute; reflexivity) eq_refl
                ltac:(rewrite st_m_other by discriminate; rewrite st_m0_other by discriminate; to_st0; vm_compute; reflexivity)).
  Qed.
End WitJW.
