(** * SRET en mode U : trap illégal des deux côtés, [InvM] conservé ; entrée en trap illégal pour un privilège Machine ou User

    [equiv_illegal_trap_P] et [InvM_illegal_trap_P] : [SailIllegalEq.equiv_illegal_trap] et [SailInvIllegal.InvM_illegal_trap] pour un privilège [p] de
    Machine ou User (mêmes preuves, [trap_core_N] et [invM_trap] étant déjà générales en [p]).
    [InvM_SRET_U] : en privilège User, [execute_SRET] de Sail rend [Illegal_Instruction] sans toucher l'état (SRET illégal en U, comme sans extension S en M)
    et la spécification lève l'exception 2 ; [InvM] est conservé par l'entrée en trap.

    Axiomes : ceux de [SailInvIllegal]. *)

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
  Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailEquivJump Aizelin.Sail.SailInvMie Aizelin.Sail.SailInvIllegal.
Import Defs.
Local Open Scope Z_scope.

Lemma run_execute_SRET_U (st: sstate) : st cur_privilege = User -> run (execute_SRET tt) st = Some (Illegal_Instruction tt, st).
Proof.
  intros Hp. unfold execute_SRET.
  repeat (first [ rewrite run_bind | rewrite run_ret | rewrite run_rd | rewrite Hp | cbv beta iota ]).
  reflexivity.
Qed.

Section IllP.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  (** [equiv_illegal_trap] pour un privilège [p] de Machine ou User. *)
  Theorem equiv_illegal_trap_P (st: sstate) (s s': MPrivMachine) (p: Privilege) (w: mword 32) :
    rel st s -> csr_rel csr_tblN st (mpcsrs s) -> mst_rel st (mpcsrs s) -> mtv_rel st (mpcsrs s) ->
    (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p -> trap_result s s' 2 ->
    exists st1, run (handle_exception (ctx_illegal w)) st = Some (tt, st1) /\ st1 mtval = w
      /\ let st2 := supd st1 PC (st1 nextPC) in
         rel st2 s' /\ csr_rel csr_tblN st2 (mpcsrs s') /\ mst_rel st2 (mpcsrs s') /\ mtv_rel st2 (mpcsrs s')
         /\ st2 cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine /\ st2 misa = st misa
         /\ tb (st2 mstatus) 39 = false /\ (r_mpp (mpcsrs s') = 0 \/ r_mpp (mpcsrs s') = 3).
  Proof.
    intros Hrel Hcsr Hmst Hmtv Hp Hcp Hmd Tr.
    destruct (hyps_illegal w) as (Hgen & Hval & Hgva).
    destruct (run_handle_exception (ctx_illegal w) (Some w) Hgen Hval Hgva eq_refl eq_refl st p Hp Hcp (mtv_dir st _ Hmtv))
      as (st1 & R1 & M1 & C1 & V1 & E1 & P1 & T1 & F1).
    assert (HC : uint (st1 mcause) = 2).
    { rewrite C1. apply trap_mcause_val; [vm_compute; reflexivity | change (2 ^ 31) with 2147483648; lia]. }
    exists st1. refine (conj R1 (conj V1 _)).
    exact (trap_core_N st st1 s s' p 2 Hrel Hcsr Hmst Hmtv Hp Hcp Hmd ltac:(tauto) Tr M1 HC E1 P1 T1
             (fun r a b c d e f g h _ => F1 r a b c d e f g h)).
  Qed.

  (** [InvM_illegal_trap] pour un privilège [p] de Machine ou User : entrée en trap illégal, [InvM] conservé. *)
  Theorem InvM_illegal_trap_P (st: sstate) (s s': MPrivMachine) (p: Privilege) (w: mword 32) :
    InvM st (mpcsrs s) -> rel st s -> (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p -> trap_result s s' 2 ->
    exists st1, run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros Hi Hrel Hp Hcp Hmd Tr. destruct Hi as (Hinv & Hc & Mtw).
    destruct Hinv as (H1 & H2 & H3 & H4 & H5 & H6).
    destruct (equiv_illegal_trap_P st s s' p w Hrel H1 H2 H3 Hp Hcp Hmd Tr)
      as (st1 & R1 & V1 & Hr & Hcs & Hm & Ht & Hpv & Hmd' & Hmi & H39 & Hmpp).
    destruct (hyps_illegal w) as (Hgen & Hval & Hgva).
    destruct (run_handle_exception (ctx_illegal w) (Some w) Hgen Hval Hgva eq_refl eq_refl st p Hp Hcp (mtv_dir st _ H3))
      as (st1' & R1' & M1 & _). rewrite R1 in R1'. injection R1' as Hst1. subst st1'.
    assert (HIn: Inv (supd st1 PC (st1 nextPC)) (mpcsrs s')).
    { refine (conj Hcs (conj Hm (conj Ht (conj Hmpp (conj H39 _))))). rewrite Hmi. exact H6. }
    exists st1. refine (conj R1 (conj Hr (conj (conj HIn _) (conj Hpv Hmd')))).
    exact (invM_trap st st1 (supd st1 PC (st1 nextPC)) s s' p 2 0 Hp Hc Mtw M1 (supd_other st1 PC (st1 nextPC) mstatus ltac:(discriminate)) Tr).
  Qed.

  (** SRET en mode U : Sail refuse (pas d'extension S) et la spécification lève l'exception 2, comme en mode M. *)
  Theorem InvM_SRET_U (st: sstate) (s: MPrivMachine) (w: mword 32) :
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = User -> mpmode s = Spec.Machine.User ->
    exists st1 s', run (execute_SRET tt) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction Sret)) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros Hi Hrel Hcp Hmd.
    destruct (exec_Sret s) as (s' & E & Tr).
    destruct (InvM_illegal_trap_P st s s' User w Hi Hrel (or_intror eq_refl) Hcp Hmd Tr) as (st1 & R & Hr & HI & Hpv & Hmd').
    exists st1, s'. refine (conj (run_execute_SRET_U st Hcp) (conj R (conj E (conj Hr (conj HI (conj Hpv Hmd')))))).
  Qed.
End IllP.
