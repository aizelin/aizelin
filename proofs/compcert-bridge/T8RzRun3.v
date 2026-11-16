(** * T8 : les pas de [sim_runx_cz] en lemmes séparés

    [sim_xos_z] (une instruction du code de [main], développée en [l]) et [sim_xov_z] (une étape externe sans résultat) : les deux
    cas de la preuve de [T8RzRun2.sim_runx_cz], avec une postcondition [Post] quelconque et une liste de segments [Ls'] explicite.
    Ils permettent d'écrire à la main, pour un début d'exécution concret, la liste des segments et l'état de simulation à chaque
    point (au lieu de l'existentielle de [sim_runx_cz]). *)
From Coq Require Import ZArith List Lia Bool FunctionalExtensionality.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Step t8.T8Run t8.T8Ext t8.T8Run2 t8.T8Kernel t8.T8Rz t8.T8ExtConf t8.T8RzRun t8.T8RzSeg.
Require Import compcert.riscV.Machregs compcert.backend.Locations compcert.riscV.Conventions1.
Require Import compcert.lib.Coqlib compcert.lib.Integers compcert.common.AST compcert.common.Values
  compcert.common.Memdata compcert.common.Globalenvs compcert.common.Memory compcert.common.Events compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.
Require Import t8.T8RzRun2.
Import ListNotations.
Local Open Scope Z_scope.

Section RunXZ.
Variables (ge: genv) (f: function) (bf: block) (a0: Z) (symtab ls: list (positive * Z)) (L: list Instruction)
          (symaddr: block -> Z -> Z).
Variable Hp : Archi.ptr64 = false.
Variable Hbe : Archi.big_endian = false.
Variable Hlay : layout a0 (fn_code f) = Some ls.
Variable Hexp : expand_code (mkenv (assoc symtab) (assoc ls)) a0 (fn_code f) = Some L.
Variable Ha0 : a0 mod 4 = 0.
Variable Hrange : forall i, 0 <= iaddr a0 (fn_code f) i < M32.
Variable Hlen : Z.of_nat (length (fn_code f)) < M32.
Variables (stub_void: block -> Z -> Prop) (stub_recv: block -> Prop).
Local Notation addr := (laddr bf a0 (fn_code f) symaddr).
Local Notation env := (mkenv (assoc symtab) (assoc ls)).
Local Notation runx_ok := (runx_ok ge f bf a0 symtab symaddr stub_void stub_recv).


Lemma sim_xos_z rs m o ins l rs1 m1 (Ls' : list segc) (Post : st -> Prop)
  (HPC : rs PC = Vptr bf o) (Hi : nth_error (fn_code f) (Z.to_nat (Ptrofs.unsigned o)) = Some ins)
  (Hops : ops_ok ge addr symtab rs ins \/ memops_ok addr m rs ins)
  (Hl' : expand env (addr bf (Ptrofs.unsigned o)) ins = Some l)
  (Hex : exec_instr ge f ins rs m = Next rs1 m1)
  (Hcont : forall s1, Rz s1 -> srel addr rs1 s1 -> mrel addr m1 s1 -> stepsSegsCZ addr Ls' s1 Post) :
  forall s, Rz s -> srel addr rs s -> mrel addr m s -> stepsSegsCZ addr ((m, ZToReg 0, l) :: Ls') s Post.
Proof.
  intros s Hz S M.
  assert (Hseg : segOK l) by exact (expand_StepRz ge addr symtab rs m _ _ ins l Hops Hl').
  destruct (sim_instr_all ge f bf a0 symtab ls symaddr m Hp Hbe Hlay Ha0 Hrange Hlen rs s o ins l S M HPC Hi Hl' Hops)
    as (rs1' & m1' & s1 & Hex' & Hst & Hs1 & Hm1).
  rewrite Hex in Hex'. injection Hex' as E1 E2. subst rs1' m1'.
  cbn [stepsSegsCZ].
  assert (HS : stepsEc addr m (ZToReg 0) l s (fun s2 => Rz s2 -> stepsSegsCZ addr Ls' s2 Post)).
  { rewrite (stepsEc_steps _ _ _ _ (expand_iinstr ge addr symtab rs m _ _ _ _ Hops Hl')), Hst.
    intros Hz1. exact (Hcont s1 Hz1 Hs1 Hm1). }
  refine (stepsEcZ_mono _ _ _ _ _ _ _ _ (Rz_stepsEcZ addr m _ l Hseg s _ Hz HS)).
  intros s2 (Hp2 & Hz2). exact (Hp2 Hz2).
Qed.

Lemma sim_xov_z rs m ef bs o1 k w (Ls' : list segc) (Post : st -> Prop)
  (HPC : rs PC = Vptr bs Ptrofs.zero) (Hfun : Genv.find_funct_ptr ge bs = Some (External ef))
  (HRA : rs (IR X1) = Vptr bf o1) (Hstub : stub_void bs k)
  (Hrng : 0 <= addr bf (Ptrofs.unsigned o1) < M32) (Hal : addr bf (Ptrofs.unsigned o1) mod 4 = 0)
  (Hcont : forall s2, Rz s2 ->
     srel addr ((set_pair (loc_external_result (ef_sig ef)) Vundef (undef_caller_save_regs rs)) # PC <- (rs (IR X1))) s2 ->
     mrel addr m s2 -> stepsSegsCZ addr Ls' s2 Post) :
  forall s, Rz s -> srel addr rs s -> mrel addr m s -> stepsSegsCZ addr ((m, w, void_code k) :: Ls') s Post.
Proof.
  intros s Hz S M. cbn [stepsSegsCZ].
  assert (HS : stepsEc addr m w (void_code k) s (fun s2 => Rz s2 -> stepsSegsCZ addr Ls' s2 Post)).
  { eapply (sim_ext_void_c addr k rs m s (loc_external_result (ef_sig ef)) bs bf o1 w S M HPC HRA Hrng Hal).
    intros s2 S2 M2 Hz2. exact (Hcont s2 Hz2 S2 M2). }
  refine (stepsEcZ_mono _ _ _ _ _ _ _ _ (Rz_stepsEcZ addr m w _ (segOK_void k) s _ Hz HS)).
  intros s2 (Hp2 & Hz2). exact (Hp2 Hz2).
Qed.


Lemma sim_xor_z rs m bs o1 nn (Ls' : list segc) (Post : st -> Prop)
  (HPC : rs PC = Vptr bs Ptrofs.zero)
  (HRA : rs (IR X1) = Vptr bf o1)
  (Hrng : 0 <= addr bf (Ptrofs.unsigned o1) < M32) (Hal : addr bf (Ptrofs.unsigned o1) mod 4 = 0)
  (Hcont : forall s2, Rz s2 ->
     srel addr ((set_pair (One (IR X10)) (Vint nn) (undef_caller_save_regs rs)) # PC <- (rs (IR X1))) s2 ->
     mrel addr m s2 -> stepsSegsCZ addr Ls' s2 Post) :
  forall s, Rz s -> srel addr rs s -> mrel addr m s ->
    stepsSegsCZ addr ((m, ZToReg (Int.unsigned nn), recv_code) :: Ls') s Post.
Proof.
  intros s Hz S M. cbn [stepsSegsCZ].
  assert (HS : stepsEc addr m (ZToReg (Int.unsigned nn)) recv_code s (fun s2 => Rz s2 -> stepsSegsCZ addr Ls' s2 Post)).
  { eapply (sim_ext_recv_c addr rs m s nn bs bf o1 (ZToReg (Int.unsigned nn)) S M HPC HRA eq_refl Hrng Hal).
    intros s2 S2 M2 Hz2. exact (Hcont s2 Hz2 S2 M2). }
  refine (stepsEcZ_mono _ _ _ _ _ _ _ _ (Rz_stepsEcZ addr m _ _ segOK_recv s _ Hz HS)).
  intros s2 (Hp2 & Hz2). exact (Hp2 Hz2).
Qed.

End RunXZ.

Print Assumptions sim_xor_z.
Print Assumptions sim_xos_z.
Print Assumptions sim_xov_z.
