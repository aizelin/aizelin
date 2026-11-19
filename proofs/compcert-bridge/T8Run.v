(** * T8 : composition des pas sur une exécution.

    [run_ok] est une exécution de CompCert (suite de pas [Asm.exec_instr] dans la fonction [f], compteur de programme dans le
    bloc [bf]) dont chaque pas a ses opérandes dans le fragment couvert ([ops_ok] ou [memops_ok]).  [sim_run] : si l'état de
    départ est en relation avec un état de riscv-coq, il existe une suite d'instructions de riscv-coq (la concaténation des
    expansions) dont l'exécution, cycle par cycle, mène à un état en relation avec l'état d'arrivée de CompCert, registres,
    compteur de programme et mémoire.

    CE QUE C'EST : une récurrence sur les pas à partir de [T8Step.sim_instr_all] et [T8Link.expand_code_at].
    CE QUE CE N'EST PAS : une exécution de [main] entière (les appels aux trois routines système traversent un [ecall], hors du
    fragment), ni la preuve que les opérandes de chaque pas restent dans le fragment le long d'une exécution donnée : c'est une
    hypothèse de [run_ok]. *)

From Coq Require Import ZArith List Lia FunctionalExtensionality.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.AST compcert.common.Values
  compcert.common.Memdata compcert.common.Globalenvs compcert.common.Memory compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Lemma steps_app l1 : forall l2 s Q,
  steps (l1 ++ l2) s Q = steps l1 s (fun s1 => steps l2 s1 Q).
Proof.
  induction l1 as [|i r IH]; intros l2 s Q; [reflexivity|].
  destruct i; try reflexivity.
  simpl app. cbn [steps]. f_equal. apply functional_extensionality. intros s1. apply IH.
Qed.

Section Run.
Variables (ge: genv) (f: function) (bf: block) (a0: Z) (symtab ls: list (positive * Z)) (L: list Instruction)
          (symaddr: block -> Z -> Z).
Variable Hp : Archi.ptr64 = false.
Variable Hbe : Archi.big_endian = false.
Variable Hlay : layout a0 (fn_code f) = Some ls.
Variable Hexp : expand_code (mkenv (assoc symtab) (assoc ls)) a0 (fn_code f) = Some L.
Variable Ha0 : a0 mod 4 = 0.
Variable Hrange : forall i, 0 <= iaddr a0 (fn_code f) i < M32.
Variable Hlen : Z.of_nat (length (fn_code f)) < M32.
Local Notation addr := (laddr bf a0 (fn_code f) symaddr).
Local Notation env := (mkenv (assoc symtab) (assoc ls)).

Inductive run_ok : regset -> Memory.Mem.mem -> nat -> regset -> Memory.Mem.mem -> Prop :=
  | RO0 : forall rs m, run_ok rs m 0%nat rs m
  | ROS : forall rs m o ins rs1 m1 n rs2 m2,
      rs PC = Vptr bf o ->
      nth_error (fn_code f) (Z.to_nat (Ptrofs.unsigned o)) = Some ins ->
      (ops_ok ge addr symtab rs ins \/ memops_ok addr m rs ins) ->
      exec_instr ge f ins rs m = Next rs1 m1 ->
      run_ok rs1 m1 n rs2 m2 ->
      run_ok rs m (S n) rs2 m2.

Theorem sim_run n rs m rs2 m2 (R: run_ok rs m n rs2 m2) : forall s,
  srel addr rs s -> mrel addr m s ->
  exists Ls s2, (forall Q, steps Ls s Q = Q s2) /\ srel addr rs2 s2 /\ mrel addr m2 s2.
Proof.
  induction R as [rs m | rs m o ins rs1 m1 n rs2 m2 HPC Hi Hops Hex R IH]; intros s S M.
  - exists [], s. split; [intros Q; reflexivity | split; assumption].
  - destruct (expand_code_at env (fn_code f) a0 L (Z.to_nat (Ptrofs.unsigned o)) ins Hexp Hi) as [l Hl].
    assert (Hl': expand env (addr bf (Ptrofs.unsigned o)) ins = Some l).
    { rewrite (addr_bf f bf a0 symaddr (Ptrofs.unsigned o) ltac:(pose proof (Ptrofs.unsigned_range o); lia)). exact Hl. }
    destruct (sim_instr_all ge f bf a0 symtab ls symaddr m Hp Hbe Hlay Ha0 Hrange Hlen rs s o ins l S M HPC Hi Hl' Hops)
      as (rs1' & m1' & s1 & Hex' & Hst & Hs1 & Hm1).
    rewrite Hex in Hex'. injection Hex' as E1 E2. subst rs1' m1'.
    destruct (IH s1 Hs1 Hm1) as (Ls & s2 & Hst2 & Hs2 & Hm2).
    exists (l ++ Ls), s2. split; [|split; assumption].
    intros Q. rewrite steps_app, Hst. apply Hst2.
Qed.

End Run.
