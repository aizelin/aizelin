(** * Témoin du pas d'ECALL en mode Machine, sans condition de décodage

    Instancie [SailStepWitEc.step_wit_ecall_M] par [SailDecEcall.dec_ECALL].

    Axiomes : ceux de [SailStepWitEc] et [SailStepEcall]. *)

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
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailMemRel Aizelin.Sail.SailInvMs
  Aizelin.Sail.SailDecEcall Aizelin.Sail.SailStepWitEc.
Import Defs.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Definition step_wit_ecall_M_ok := step_wit_ecall_M dec_ECALL.
End S.
