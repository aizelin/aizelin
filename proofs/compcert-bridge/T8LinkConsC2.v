(** * T8 : [segment_main_cons], du reset utilisateur du consommateur à l'[ecall] de [sys_recv] (11 pas)

    [main_rest_cons] : de [pc s4 = 0x3028] : [Addi 10 0 1 ; Jal 1 48 ; Addi 11 0 (-1) ; Addi 17 0 2] (4 pas) mènent à
    [pc = 0x3064] (l'[ecall] de [sys_recv]), [a7 = 2].
    [segment_main_cons] : pour [UEnv c … h] ([c = cfgP1]) au [pc] 0x3000 en début de cycle : 11 pas déterministes
    ([runN 11] : crt0 (3), prologue (4), reste (4)), tous les états intermédiaires en mode utilisateur ([ModeChain]), [code_invC]
    conservé, [Rpm DomU … s'] avec [pc s' = 0x3064], [a7 = 2], [Rz s'].
    [ufetchable_ecall_cons] : l'[ecall] du [pc] 0x3064 est lisible depuis [code_invC] et [UEnv]. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Spec.LeakageOfInstr riscv.Platform.MetricLogging riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import KCompile processor.KernelProgs processor.KernelUProd processor.KernelUT processor.KernelSaves processor.KernelProg
  processor.PrivPlatform processor.PmpSpec processor.CsrSpec processor.KernelPmpProc.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8Rz t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8LinkCrt0 t8.T8LinkStart3 t8.T8PmpStack t8.T8LinkSegProd3 t8.T8LinkSegCons t8.T8LinkSegMain t8.T8LinkSegMain2
  t8.T8LinkSegMain3 t8.T8LinkSegMain5 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain8 t8.T8LinkSegMain9 t8.T8LinkSegMain10
  t8.T8LinkSegModes t8.T8LinkSegRz t8.T8LinkConsB t8.T8LinkConsC1 t8.T8StepsRed.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Arguments det_run : simpl never.

Section C2g.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.

  Theorem main_rest_cons Dom cs md (mem0 : Mem) xa0 (s4 : st) (mp : MPrivMachine) :
    pc s4 = ZToReg 0x3028 -> Rz s4 -> Rpm Dom cs md (start s4) mp -> code_invC mem0 xa0 mp ->
    FetchAll cs md mem0 xa0 0x3028 [Addi 10 0 1] ->
    FetchOK cs md mem0 xa0 0x302c (Jal 1 48) ->
    FetchAll cs md mem0 xa0 0x305c [Addi 11 0 (-1); Addi 17 0 2] ->
    exists mp' s', det_run interp_action_priv (runN 4) mp tt mp' /\ code_invC mem0 xa0 mp' /\
      Rpm Dom cs md (start s') mp' /\ pc s' = ZToReg 0x3064 /\ getr s' 17 = ZToReg 2 /\ Rz s' /\ ModeChain md 4 mp /\
      getr s' 1 = ZToReg 0x3030 /\ s' = fold_left (fun s i => redS i s) [Addi 10 0 1; Jal 1 48; Addi 11 0 (-1); Addi 17 0 2] s4.
  Proof.
    intros Hpc HRz R Hinv FA FJ FC.
    set (lA := [Addi 10 0 1]).
    assert (HlA : all_rf lA) by (cbn; repeat split; lia).
    destruct (straight_lineC Dom cs md mem0 xa0 lA 0x3028 s4 mp HlA ltac:(lia) ltac:(cbn; lia) Hpc R Hinv FA)
      as (mpA & HdA & HiA & RA & HMA).
    set (sA := run_red lA s4) in *.
    assert (HpcA : pc sA = ZToReg 0x302c) by exact (red_pc (Addi 10 0 1) _ _ ltac:(cbn; lia) Hpc).
    assert (Hal : Zmod.unsigned (Utility.add (pc sA) (ZToReg 48)) mod 4 = 0).
    { rewrite HpcA, zadd_zreg, unsigned_zreg. rewrite (Z.mod_small (0x302c + 48) 4294967296) by lia. reflexivity. }
    destruct (jal_stepC Dom cs md mem0 xa0 1 48 0x302c sA mpA ltac:(lia) ltac:(lia) ltac:(lia) HpcA RA HiA FJ Hal)
      as (mpJ & HdJ & HiJ & RJ).
    set (sJ := mkst (regs (setr sA 1 (Utility.add (pc sA) (ZToReg 4)))) (Utility.add (pc sA) (ZToReg 48)) (Utility.add (pc sA) (ZToReg 48))) in *.
    assert (HpcJ : pc sJ = ZToReg 0x305c) by (subst sJ; cbn [pc]; rewrite HpcA; rewrite zadd_zreg; reflexivity).
    set (lC := [Addi 11 0 (-1); Addi 17 0 2]).
    assert (HlC : all_rf lC) by (cbn; repeat split; lia).
    destruct (straight_lineC Dom cs md mem0 xa0 lC 0x305c sJ mpJ HlC ltac:(lia) ltac:(cbn; lia) HpcJ RJ HiJ FC)
      as (mpC & HdC & HiC & RC & HMC).
    exists mpC, (run_red lC sJ). refine (conj _ (conj HiC (conj RC (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
    - exact (det_run_runN_app _ _ _ _ _ (det_run_runN_app _ _ _ _ _ HdA HdJ) HdC).
    - subst lC. cbn [run_red fold_left red].
      assert (E1 : pc (red (Addi 11 0 (-1)) sJ) = ZToReg (0x305c + 4)) by (apply red_pc; [cbn; lia | exact HpcJ]).
      exact (red_pc (Addi 17 0 2) _ _ ltac:(cbn; lia) E1).
    - subst lC. cbn [run_red fold_left red]. rewrite gs_same by lia. rewrite getr_zero, zadd_zreg. reflexivity.
    - pose proof (Rz_run_red lA s4 HlA HRz) as HzA.
      assert (HzJ : Rz sJ) by (subst sJ; exact (Rz_mkst _ _ _ (Rz_setr _ 1 _ ltac:(lia) HzA))).
      exact (Rz_run_red lC sJ HlC HzJ).
    - pose proof (det_run_runN_app _ _ _ _ _ HdA HdJ) as DJ.
      exact (chain_seq md (1 + 1) 2 mp mpJ DJ
               (chain_seq md 1 1 mp mpA HdA HMA (chain_one md mpA (proj2 (proj2 RA)))) HMC).
    - subst lC. cbn [run_red fold_left red]. rewrite gs_other by lia. rewrite gs_other by lia.
      subst sJ. unfold getr, setr. cbn [regs Z.eqb Pos.eqb]. rewrite HpcA, zadd_zreg. reflexivity.
    - subst lC sJ sA lA. reflexivity.
  Qed.
End C2g.

Print Assumptions main_rest_cons.
