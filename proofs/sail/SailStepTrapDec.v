(** * Les pas de MRET et d'EBREAK (mode Machine) et d'ECALL (modes Machine et Utilisateur), sans condition de décodage

    Instancie [SailStepMret.sail_step_mret_M_cond], [SailStepEcall.sail_step_ecall_M_cond], [SailStepUEcall.sail_step_ecall_U_cond] et les témoins [SailStepWitT.step_wit_mret_M],
    [step_wit_ecall_U] par les lemmes de décodage Sail démontrés de [SailDecEcall] ([dec_MRET], [dec_ECALL]) ; de même [SailStepEbreak.sail_step_ebreak_M_cond] et [SailStepWitEb.step_wit_ebreak_M] par [SailDecEbreak.dec_EBREAK] : plus de variable de section.

    Axiomes : ceux de [SailStepMret], [SailStepEcall], [SailStepUEcall] et [SailStepWitT]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Utility.Monads riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging riscv.Platform.Memory.
Require Import riscv.Platform.Run.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailMemRel Aizelin.Sail.SailInvMs Aizelin.Sail.SailDecEcall Aizelin.Sail.SailStepMret Aizelin.Sail.SailStepEcall Aizelin.Sail.SailStepUEcall Aizelin.Sail.SailStepWitT
  Aizelin.Sail.SailDecEbreak Aizelin.Sail.SailStepEbreak Aizelin.Sail.SailStepWitEb.
Import Defs.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Definition sail_step_mret_M := sail_step_mret_M_cond dec_MRET.
  Definition sail_step_ecall_M := sail_step_ecall_M_cond dec_ECALL.
  Definition sail_step_ecall_U := sail_step_ecall_U_cond dec_ECALL.
  Definition step_wit_mret_M_ok := step_wit_mret_M dec_MRET.
  Definition step_wit_ecall_U_ok := step_wit_ecall_U dec_ECALL.
  Definition sail_step_ebreak_M := sail_step_ebreak_M_cond dec_EBREAK.
  Definition step_wit_ebreak_M_ok := step_wit_ebreak_M dec_EBREAK.
End S.
