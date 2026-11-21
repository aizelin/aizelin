(** * Les pas de WFI (modes Machine et Utilisateur), sans condition de décodage

    Instancie [SailStepWfi.sail_step_wfi_M_cond], [SailStepWfiU.sail_step_wfi_U_cond] et le témoin [SailStepWitWfi.step_wit_wfi_M] par le lemme de décodage Sail démontré de
    [SailDecWfi.dec_WFI] : plus de variable de section [dec_WFI_h].

    Reste l'hypothèse de configuration [Hnop : wfi_is_nop = true] : cette valeur de [platform.wfi_is_nop] n'est pas dans la sortie Rocq du modèle (voir [SailStepWfi]) ;
    elle est établie par la configuration du cœur ([scripts/sail-config.py], [config-coeur.json]) et par le rapprochement exécutable [verif/sail/wfi-u.S].
    En mode Utilisateur, [Hav : plat_wfi_available_to_usermode = true] est déchargée ici par [eq_refl] : la configuration du cœur ([wfi_available_to_user_mode = true]) est dans la sortie Rocq.

    Axiomes : ceux de [SailStepWfi], [SailStepWfiU] et [SailStepWitWfi]. *)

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
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailMemRel Aizelin.Sail.SailInvMs Aizelin.Sail.SailDecWfi Aizelin.Sail.SailStepWfi Aizelin.Sail.SailStepWfiU
  Aizelin.Sail.SailStepWitWfi.
Import Defs.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Definition sail_step_wfi_M := sail_step_wfi_M_cond dec_WFI.
  Definition sail_step_wfi_U (wfi_is_nop: bool) (Hnop: wfi_is_nop = true) := sail_step_wfi_U_cond dec_WFI wfi_is_nop Hnop (eq_refl : plat_wfi_available_to_usermode = true).
  Definition step_wit_wfi_M_ok := step_wit_wfi_M dec_WFI.
End S.
