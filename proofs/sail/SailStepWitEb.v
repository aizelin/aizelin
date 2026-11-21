(** * Témoin du pas d'EBREAK en mode Machine : [ebreak] au pc de reset

    [step_wit_ebreak_M] instancie [SailStepEbreak.sail_step_ebreak_M_cond] à l'état du reset ([st_m], pc = 0, PMP éteinte) avec les quatre octets de 0x00100073 à l'adresse 0 des deux mémoires.
    Le pas entre en trap : [mcause] = 3, [mepc] = 0, pc d'arrivée = base de [mtvec], privilège [Machine] des deux côtés.  Conditionnel au décodage Sail du mot ([dec_EBREAK_h], variable de section).

    Axiomes : ceux de [SailStepEbreak], [SailDecExecWitM] et [SailResetWit]. *)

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
  Aizelin.Sail.SailStepA Aizelin.Sail.SailStepEbreak Aizelin.Sail.SailStepWitT.
Import Defs.
Local Open Scope Z_scope.

Definition memB : pmem := fun a => if Z.eqb a 0 then 115 else if Z.eqb a 2 then 16 else 0.
Definition bytesB : list Init.Byte.byte := Byte.x73 :: Byte.x00 :: Byte.x10 :: Byte.x00 :: nil.

Lemma m_pcB : st_m PC = st_reset PC.
Proof. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. reflexivity. Qed.

Section WitB.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Variable dec_EBREAK_h : forall (w: mword 32) (st: sstate), known w 0xFFFFFFFF 0x100073 -> run (encdec_backwards w) st = Some (EBREAK tt, st).

  Definition m_B : Mem := map.of_list_word_at (ZToReg 0 : W) bytesB.
  Definition s_B : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 0) (ZToReg 4) m_B (ZToReg 0 :: ZToReg 1 :: ZToReg 2 :: ZToReg 3 :: nil) nil None) EmptyMetricLog)
      cs_reset Spec.Machine.Machine.

  Lemma mrel_B : @mrel Mem memB m_B.
  Proof.
    intros a b Ha H. unfold m_B in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    assert (Z0: Zmod.unsigned (ZToReg 0 : W) = 0) by reflexivity.
    assert (Hu: Zmod.unsigned (Zmod.of_Z (2 ^ 32) a - (ZToReg 0 : W)) = a).
    { rewrite Zmod.unsigned_sub, Zmod.unsigned_of_Z, Z0, Z.sub_0_r, Z.mod_mod by lia. apply Z.mod_small. lia. }
    rewrite Hu in H.
    destruct Ha as [Ha0 Ha1].
    assert (Hc: a = 0 \/ a = 1 \/ a = 2 \/ a = 3 \/ 4 <= a) by lia.
    destruct Hc as [->|[->|[->|[->|Hc]]]]; cbn in H; unfold memB; cbn; try (injection H as <-; reflexivity).
    exfalso. assert (Hn: nth_error bytesB (Z.to_nat a) = None) by (apply nth_error_None; cbn; lia). rewrite Hn in H. discriminate H.
  Qed.

  Lemma load_B : @coqutil.Map.Memory.load_Z 32 _ m_B (ZToReg 0 : W) 4 = Some 1048691.
  Proof.
    unfold coqutil.Map.Memory.load_Z, m_B.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) bytesB (ZToReg 0 : W) 4 eq_refl) by lia.
    reflexivity.
  Qed.

    Theorem step_wit_ebreak_M :
    exists st'' s'', runm sail_step (st_m, memB) = Some (tt, (st'', memB))
      /\ exec_free (run1 RV32IM) s_B = OEarly s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ st'' cur_privilege = Machine /\ mpmode s'' = Spec.Machine.Machine
      /\ uint (st'' mcause) = 3 /\ st'' mepc = st_m PC
      /\ st'' PC = concat_vec (_get_Mtvec_Base (st_m mtvec)) (('b"00") : mword 2)
      /\ st'' mstatus = trap_ms (st_m mstatus) Machine.
  Proof.
    exact (sail_step_ebreak_M_cond dec_EBREAK_h st_m memB s_B ram_region ram_region 1048691 st_m_InvM (rel_witM 4) mrel_B m_priv eq_refl
                ltac:(rewrite m_pcB; to_st0; vm_compute; reflexivity) m_htif m_hi_off
                ltac:(rewrite m_regions, m_pcB; to_st0; vm_compute; reflexivity) eq_refl
                ltac:(rewrite m_pcB; to_st0; vm_compute; reflexivity)
                ltac:(rewrite m_regions, m_pcB; to_st0; vm_compute; reflexivity) eq_refl
                ltac:(rewrite m_pcB; to_st0; vm_compute; reflexivity)
                ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) load_B ltac:(vm_compute; reflexivity) eq_refl
                ltac:(rewrite st_m_other by discriminate; rewrite st_m0_other by discriminate; to_st0; vm_compute; reflexivity)).
  Qed.
End WitB.
