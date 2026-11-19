(** * T8 : composition des pas, appels externes compris (lot L1, première moitié).

    [runx_ok] étend [T8Run.run_ok] par les deux formes d'étape externe de CompCert ([Asm.exec_step_external]) que font les
    deux programmes : sans résultat ([sys_send], [sys_yield]) et à résultat entier dans [a0] ([sys_recv]).  Les prémisses de
    la règle de CompCert y figurent (bloc externe, [extcall_arguments], [external_call] avec mémoire inchangée) ; le code des
    routines placé à l'adresse du bloc externe est le paramètre [stub_void] / [stub_recv] (contenu de [sw/user/sys.s],
    contrôlé par [KernelAbi]).
    [sim_runx] : pour toute exécution [runx_ok], il existe une suite de segments d'instructions de riscv-coq, indépendante
    de l'état de riscv-coq, telle que, pour tout état en relation au départ ([srel], [mrel]) et pour tout comportement de
    l'[ecall] permis par [ecall_contract] (valeur [w] fixée par segment), l'exécution mène à un état en relation avec l'état
    d'arrivée de CompCert.
    CE QUE CE N'EST PAS : une exécution concrète (celle-ci est faite dans T8Prod.v et T8Cons.v : états initiaux de CompCert,
    [genv], mémoire de [Genv.init_mem]) ni la preuve de [ecall_contract] (lot L2 de docs/t8-plan.md). *)

From Coq Require Import ZArith List Lia FunctionalExtensionality.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step t8.T8Run t8.T8Ext.
Require Import compcert.riscV.Machregs compcert.backend.Locations compcert.riscV.Conventions1.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.AST compcert.common.Values
  compcert.common.Memdata compcert.common.Globalenvs compcert.common.Memory compcert.common.Events compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

(** Segments : une liste d'instructions riscv-coq exécutée avec la valeur [w] que l'[ecall] qu'elle contient dépose dans [a1]. *)
Definition seg := (W * list Instruction)%type.

Fixpoint stepsSegs (addr: block -> Z -> Z) (l: list seg) (s: st) (P: st -> Prop) : Prop :=
  match l with
  | [] => P s
  | (w, i) :: r => stepsE addr w i s (fun s1 => stepsSegs addr r s1 P)
  end.

Definition all_iinstr (l: list Instruction) : Prop := Forall (fun i => exists j, i = IInstruction j) l.

Lemma stepsE_steps addr w l : all_iinstr l -> forall s P, stepsE addr w l s P = steps l s P.
Proof.
  induction l as [|i r IH]; intros H s P; [reflexivity|].
  inversion H as [|? ? Hi Hr]; subst. destruct Hi as [j ->]. cbn [stepsE steps].
  f_equal. apply functional_extensionality. intros s1. apply IH. exact Hr.
Qed.

(** Les formes que la simulation sait traiter (hypothèse [Hops]) s'étendent en instructions de base ; les formes de
    l'extension M (qui s'étendent en [MInstruction]) en sont exclues. *)
Lemma expand_iinstr ge addr symtab rs m e pc i l
  (Hops: ops_ok ge addr symtab rs i \/ memops_ok addr m rs i) : expand e pc i = Some l -> all_iinstr l.
Proof.
  intros H. destruct i;
  try (solve [destruct Hops as [Hops|Hops]; simpl in Hops; contradiction]);
  cbn [expand] in H; try discriminate;
  repeat match type of H with
  | context [bind ?o _] => let E := fresh "E" in destruct o eqn:E; cbn [bind] in H
  end;
  try discriminate; inversion H; subst; repeat (constructor; [eexists; reflexivity|]); constructor.
Qed.

Section RunX.
Variables (ge: genv) (f: function) (bf: block) (a0: Z) (symtab ls: list (positive * Z)) (L: list Instruction)
          (symaddr: block -> Z -> Z).
Variable Hp : Archi.ptr64 = false.
Variable Hbe : Archi.big_endian = false.
Variable Hlay : layout a0 (fn_code f) = Some ls.
Variable Hexp : expand_code (mkenv (assoc symtab) (assoc ls)) a0 (fn_code f) = Some L.
Variable Ha0 : a0 mod 4 = 0.
Variable Hrange : forall i, 0 <= iaddr a0 (fn_code f) i < M32.
Variable Hlen : Z.of_nat (length (fn_code f)) < M32.
(** Le code placé à l'adresse du bloc externe [bs] est [li a7,k ; ecall ; ret] (envoi, cession) ou la routine de réception :
    contenu de [sw/user/sys.s], contrôlé par [KernelAbi.stubs] / [KernelProgs]. *)
Variables (stub_void: block -> Z -> Prop) (stub_recv: block -> Prop).
Local Notation addr := (laddr bf a0 (fn_code f) symaddr).
Local Notation env := (mkenv (assoc symtab) (assoc ls)).

Definition void_code (k: Z) : list Instruction := [IInstruction (Addi 17 0 k); CSRInstruction Ecall; IInstruction (Jalr 0 1 0)].
Definition recv_code : list Instruction :=
  [IInstruction (Addi 11 0 (-1)); IInstruction (Addi 17 0 2); CSRInstruction Ecall;
   IInstruction (Addi 10 11 0); IInstruction (Jalr 0 1 0)].

Inductive runx_ok : regset -> Memory.Mem.mem -> nat -> regset -> Memory.Mem.mem -> Prop :=
  | XO0 : forall rs m, runx_ok rs m 0%nat rs m
  | XOS : forall rs m o ins rs1 m1 n rs2 m2,
      rs PC = Vptr bf o ->
      nth_error (fn_code f) (Z.to_nat (Ptrofs.unsigned o)) = Some ins ->
      (ops_ok ge addr symtab rs ins \/ memops_ok addr m rs ins) ->
      exec_instr ge f ins rs m = Next rs1 m1 ->
      runx_ok rs1 m1 n rs2 m2 ->
      runx_ok rs m (Datatypes.S n) rs2 m2
  (* étape externe sans résultat : exec_step_external avec external_call ef ge args m t Vundef m *)
  | XOV : forall rs m ef args t bs o1 k (w: W) n rs2 m2,
      rs PC = Vptr bs Ptrofs.zero ->
      Genv.find_funct_ptr ge bs = Some (External ef) ->
      extcall_arguments rs m (ef_sig ef) args ->
      external_call ef ge args m t Vundef m ->
      stub_void bs k ->
      rs (IR X1) = Vptr bf o1 ->
      0 <= addr bf (Ptrofs.unsigned o1) < M32 -> addr bf (Ptrofs.unsigned o1) mod 4 = 0 ->
      runx_ok ((set_pair (loc_external_result (ef_sig ef)) Vundef (undef_caller_save_regs rs)) # PC <- (rs (IR X1))) m n rs2 m2 ->
      runx_ok rs m (Datatypes.S n) rs2 m2
  (* étape externe à résultat entier dans a0 *)
  | XOR : forall rs m ef args t bs o1 nn n rs2 m2,
      rs PC = Vptr bs Ptrofs.zero ->
      Genv.find_funct_ptr ge bs = Some (External ef) ->
      extcall_arguments rs m (ef_sig ef) args ->
      loc_external_result (ef_sig ef) = One (IR X10) ->
      external_call ef ge args m t (Vint nn) m ->
      stub_recv bs ->
      rs (IR X1) = Vptr bf o1 ->
      0 <= addr bf (Ptrofs.unsigned o1) < M32 -> addr bf (Ptrofs.unsigned o1) mod 4 = 0 ->
      runx_ok ((set_pair (One (IR X10)) (Vint nn) (undef_caller_save_regs rs)) # PC <- (rs (IR X1))) m n rs2 m2 ->
      runx_ok rs m (Datatypes.S n) rs2 m2.

Theorem sim_runx n rs m rs2 m2 (R: runx_ok rs m n rs2 m2) :
  exists Ls : list seg, forall s, srel addr rs s -> mrel addr m s ->
    stepsSegs addr Ls s (fun s2 => srel addr rs2 s2 /\ mrel addr m2 s2).
Proof.
  induction R as [rs m | rs m o ins rs1 m1 n rs2 m2 HPC Hi Hops Hex R IH
                 | rs m ef args t bs o1 k w n rs2 m2 HPC Hfun Hargs Hext Hstub HRA Hrng Hal R IH
                 | rs m ef args t bs o1 nn n rs2 m2 HPC Hfun Hargs Hrp Hext Hstub HRA Hrng Hal R IH].
  - exists []. intros s S M. cbn [stepsSegs]. split; assumption.
  - destruct (expand_code_at env (fn_code f) a0 L (Z.to_nat (Ptrofs.unsigned o)) ins Hexp Hi) as [l Hl].
    assert (Hl': expand env (addr bf (Ptrofs.unsigned o)) ins = Some l).
    { rewrite (addr_bf f bf a0 symaddr (Ptrofs.unsigned o) ltac:(pose proof (Ptrofs.unsigned_range o); lia)). exact Hl. }
    destruct IH as [Ls' IH].
    exists ((ZToReg 0, l) :: Ls'). intros s S M.
    destruct (sim_instr_all ge f bf a0 symtab ls symaddr m Hp Hbe Hlay Ha0 Hrange Hlen rs s o ins l S M HPC Hi Hl' Hops)
      as (rs1' & m1' & s1 & Hex' & Hst & Hs1 & Hm1).
    rewrite Hex in Hex'. injection Hex' as E1 E2. subst rs1' m1'.
    cbn [stepsSegs]. rewrite (stepsE_steps _ _ _ (expand_iinstr ge addr symtab rs m _ _ _ _ Hops Hl')), Hst.
    exact (IH s1 Hs1 Hm1).
  - destruct IH as [Ls' IH].
    exists ((w, void_code k) :: Ls'). intros s S M. cbn [stepsSegs].
    eapply (sim_ext_void addr k rs m s (loc_external_result (ef_sig ef)) bs bf o1 w S M HPC HRA Hrng Hal).
    intros s2 S2 M2. exact (IH s2 S2 M2).
  - destruct IH as [Ls' IH].
    exists ((ZToReg (Int.unsigned nn), recv_code) :: Ls'). intros s S M. cbn [stepsSegs].
    eapply (sim_ext_recv addr rs m s nn bs bf o1 (ZToReg (Int.unsigned nn)) S M HPC HRA eq_refl Hrng Hal).
    intros s2 S2 M2. exact (IH s2 S2 M2).
Qed.

End RunX.
