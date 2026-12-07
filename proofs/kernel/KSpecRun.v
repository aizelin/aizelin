(** * La spécification exécutable depuis l'image vérifiée : son journal est un préfixe du message

    [SpecExec.exec_steps n b s] calcule [n] pas de la plateforme privilégiée (fil du timer [b]) ; c'est ce calcul,
    extrait en OCaml, que [scripts/spec-check.sh] compare aux traces du processeur simulé (docs/spec-executable.md).
    Ici, avec les instances du noyau ([KCompile.mem32], [KCompile.localsL32]) et depuis l'état de reset de l'image
    ([KamiPrivEnd.s_reset … img_vec], celui de [KHwOut.hw_output]) :
    - [spec_run_inv] : tout état calculé vérifie [KHwOut.HInvO] (par [SpecExec.exec_steps_inv], [hinvO_step],
      [hinvO_reset]) ;
    - [spec_run_output] : son journal est un [outlog j], préfixe de « Hello from CompCert » répété sur le port
      0x1001200c, et rien d'autre ([hinvO_log]).
    Le pilote extrait utilise une autre instance de la mémoire (un arbre [PositiveMap], verif/spec/SpecExtract.v) et
    l'état de reset de la spécification avec les registres et les CSR à 0 : ces énoncés portent sur le calcul, pas
    sur ce programme OCaml. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import compiler.util.Common.
Require Import riscv.Platform.MinimalLogging bedrock2.MetricLogging riscv.Platform.MetricMinimal.
Require Import riscv.Utility.Utility riscv.Utility.Encode coqutil.Map.SortedList coqutil.Tactics.fwd.
Require Import compiler.MemoryLayout compiler.StringNameGen riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MMIO bedrock2.FE310CSemantics coqutil.Map.SortedListZ.
Require Import KCompile.
Require Import processor.PrivPlatform processor.CsrSpec.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Platform.MetricLogging riscv.Platform.RiscvMachine.
Require Import Kami.Syntax Kami.Semantics.
Require Import processor.KamiRiscv processor.KamiPrivEnd.
Require Import KHwMem KOut KHwOut.
Require Import processor.SpecExec.
Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation kreset := (@s_reset KCompile.localsL32 KCompile.mem32 14 16 img_vec).

Theorem spec_run_inv (n : nat) (b : bool) (s' : MPrivMachine) :
  exec_steps n b kreset = Some s' -> HInvO s'.
Proof.
  intros E. exact (exec_steps_inv HInvO b (fun s Hs => hinvO_step s Hs b) n kreset s' hinvO_reset E).
Qed.

Theorem spec_run_output (n : nat) (b : bool) (s' : MPrivMachine) :
  exec_steps n b kreset = Some s' -> exists j, RiscvMachine.getLog (getMachine (mpbase s')) = outlog j.
Proof.
  intros E. exact (hinvO_log s' (spec_run_inv n b s' E)).
Qed.
