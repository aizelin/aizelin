(** * Instruction illégale : entrée en trap, [InvM] conservé ; SRET

    [InvM_illegal_trap] : si la spécification lève une exception d'instruction illégale (code 2, [trap_result s s' 2]), l'entrée en trap de Sail
    ([handle_exception (ctx_illegal w)]) et celle de la spécification s'apparient, [rel] et [InvM] sont conservés, privilège et mode Machine.
    C'est le cœur de [InvM_CSRRW_ro], isolé pour servir à toute instruction qui se termine en trap illégal.

    [InvM_SRET] : en privilège Machine, sans extension S, [execute_SRET] de Sail rend [Illegal_Instruction] sans toucher l'état, et la spécification
    lève l'exception 2 ([Sret]) : conséquence de [InvM_illegal_trap].

    Axiomes : ceux de [SailInvMsEv]. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.FreeMonad riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailBitsZ Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec
  Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrInst Aizelin.Sail.SailMret Aizelin.Sail.SailMretBits Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrap
  Aizelin.Sail.SailDecode Aizelin.Sail.SailMretSpec Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailTrapEq Aizelin.Sail.SailIllegalSpec Aizelin.Sail.SailIllegalEq
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMret Aizelin.Sail.SailCsrMtvec Aizelin.Sail.SailInvMtvec
  Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailEquivJump Aizelin.Sail.SailInvMie.
Import Defs.
Local Open Scope Z_scope.

Lemma run_execute_SRET_M (st: sstate) : st cur_privilege = Machine -> run (execute_SRET tt) st = Some (Illegal_Instruction tt, st).
Proof.
  intros Hp. unfold execute_SRET.
  repeat (first [ rewrite run_bind | rewrite run_ret | rewrite run_rd | cbv beta iota ]).
  rewrite Hp. rewrite ce_S. cbv beta iota. repeat (first [ rewrite run_bind | rewrite run_ret | rewrite run_rd | cbv beta iota ]).
  rewrite Hp. cbv beta iota. reflexivity.
Qed.

Section Ill.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  Theorem InvM_illegal_trap (st: sstate) (s s': MPrivMachine) (w: mword 32) :
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine -> trap_result s s' 2 ->
    exists st1, run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros Hi Hrel Hcp Hmd Tr. destruct Hi as (Hinv & Hc & Mtw).
    destruct Hinv as (H1 & H2 & H3 & H4 & H5 & H6).
    destruct (equiv_illegal_trap st s s' w Hrel H1 H2 H3 Hcp Hmd Tr)
      as (st1 & R1 & V1 & Hr & Hcs & Hm & Ht & Hpv & Hmd' & Hmi & H39 & Hmpp).
    destruct (hyps_illegal w) as (Hgen & Hval & Hgva).
    destruct (run_handle_exception (ctx_illegal w) (Some w) Hgen Hval Hgva eq_refl eq_refl st Machine (or_introl eq_refl) Hcp (mtv_dir st _ H3))
      as (st1' & R1' & M1 & _). rewrite R1 in R1'. injection R1' as Hst1. subst st1'.
    assert (HIn: Inv (supd st1 PC (st1 nextPC)) (mpcsrs s')).
    { refine (conj Hcs (conj Hm (conj Ht (conj Hmpp (conj H39 _))))). rewrite Hmi. exact H6. }
    exists st1. refine (conj R1 (conj Hr (conj (conj HIn _) (conj Hpv Hmd')))).
    exact (invM_trap st st1 (supd st1 PC (st1 nextPC)) s s' Machine 2 0 (or_introl eq_refl) Hc Mtw M1 (supd_other st1 PC (st1 nextPC) mstatus ltac:(discriminate)) Tr).
  Qed.
  Lemma exec_Sret (s: MPrivMachine) :
    exists s', exec_free (Execute.execute (CSRInstruction Sret)) s = OEarly s' /\ trap_result s s' 2.
  Proof.
    change (Execute.execute (CSRInstruction Sret)) with (ExecuteCSR.execute Sret).
    cbv [ExecuteCSR.execute].
    destruct (exec_raise 2 s ltac:(lia) (trap_okb_raised 2 (regToZ_unsigned (spc s)) (mpcsrs s) ltac:(tauto))) as (s' & E & R). exists s'. split; [exact E|exact R].
  Qed.

  Theorem InvM_SRET (st: sstate) (s: MPrivMachine) (w: mword 32) :
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_SRET tt) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction Sret)) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros Hi Hrel Hcp Hmd.
    destruct (exec_Sret s) as (s' & E & Tr).
    destruct (InvM_illegal_trap st s s' w Hi Hrel Hcp Hmd Tr) as (st1 & R & Hr & HI & Hpv & Hmd').
    exists st1, s'. refine (conj (run_execute_SRET_M st Hcp) (conj R (conj E (conj Hr (conj HI (conj Hpv Hmd')))))).
  Qed.
End Ill.
