(** * CSR inconnu de la spécification : trap illégal des deux côtés, [InvM] conservé

    Pour un numéro [csr] avec [ExecuteCSR.csr_exists (uint csr) = false] (le contrôle d'accès de Sail refuse aussi : [SailCsrUndef.csr_undef_check]),
    en privilège Machine, les six instructions Zicsr rendent [Illegal_Instruction] côté Sail sans toucher l'état, et la spécification lève l'exception 2 ;
    [InvM_CSR_undef_reg] et [InvM_CSR_undef_imm] : entrée en trap, [rel] et [InvM] conservés (par [SailInvIllegal.InvM_illegal_trap]).
    Ils ferment le trou « numéro de CSR quelconque » de la jonction décodage → exécution pour les numéros inconnus de la spécification.
    Les numéros que la spécification connaît mais qui n'ont pas de théorème [InvM_CSR_*] restent des lacunes nommées (mhpmcounter, mhpmevent,
    mcounteren, menvcfg, mstatush, identifiants en lecture seule : §5 ter du cadrage).

    Axiomes : ceux de [SailInvIllegal] et de [SailCsrUndef] (aucun de plus). *)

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
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrInst Aizelin.Sail.SailMret Aizelin.Sail.SailTrap Aizelin.Sail.SailDecode
  Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailIllegalSpec Aizelin.Sail.SailIllegalSail Aizelin.Sail.SailIllegalEq
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvIllegal Aizelin.Sail.SailCsrUndef.
Import Defs.
Local Open Scope Z_scope.

Lemma check_res_undef (c: mword 12) (acc: CSRAccessType) :
  ExecuteCSR.csr_exists (uint c) = false -> check_CSR_result c Machine acc = returnM (CSR_Illegal tt).
Proof. intros He. unfold check_CSR_result. rewrite (csr_undef_check c acc He). reflexivity. Qed.

Lemma run_doCSR_undef (c: mword 12) (v: mword 32) (rd: regidx) (op: csrop) (acc: CSRAccessType) (st: sstate) :
  st cur_privilege = Machine -> ExecuteCSR.csr_exists (uint c) = false ->
  run (doCSR c v rd op acc) st = Some (Illegal_Instruction tt, st).
Proof.
  intros Hp He. unfold doCSR. rewrite run_bind, run_rd, Hp. cbv iota.
  rewrite (check_res_undef c acc He). reflexivity.
Qed.

Lemma run_execute_CSRReg_undef (c: mword 12) (rs1 rd: regidx) (op: csrop) (st: sstate) :
  st cur_privilege = Machine -> ExecuteCSR.csr_exists (uint c) = false ->
  run (execute_CSRReg c rs1 rd op) st = Some (Illegal_Instruction tt, st).
Proof.
  intros Hp He. unfold execute_CSRReg. cbv zeta. rewrite run_bind, rX_bits_run. cbv iota beta.
  exact (run_doCSR_undef c _ rd op _ st Hp He).
Qed.

Lemma run_execute_CSRImm_undef (c: mword 12) (imm: mword 5) (rd: regidx) (op: csrop) (st: sstate) :
  st cur_privilege = Machine -> ExecuteCSR.csr_exists (uint c) = false ->
  run (execute_CSRImm c imm rd op) st = Some (Illegal_Instruction tt, st).
Proof.
  intros Hp He. unfold execute_CSRImm. cbv zeta.
  exact (run_doCSR_undef c _ rd op _ st Hp He).
Qed.

Section Undef.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  Lemma exec_perm_nex (isW: bool) (c: Z) {A} (k: unit -> free _ _ A) (s: MPrivMachine) :
    ExecuteCSR.csr_exists c = false ->
    exists s', exec_free (Monads.Bind (checkPermissions isW c) k) s = OEarly s' /\ trap_result s s' 2.
  Proof.
    intros He. cbv [checkPermissions]. rewrite exec_free_bind, exec_free_bind, ef_getPrivMode. cbv beta iota.
    cbv [Monads.when].
    assert (E : orb (orb (PrivMode_ltb (mpmode s) (decodePrivMode (bitSlice c 8 10))) (andb (Z.eqb (bitSlice c 10 12) 3) isW))
                    (negb (ExecuteCSR.csr_exists c)) = true) by (rewrite He; apply Bool.orb_true_r).
    rewrite E. cbv iota.
    destruct (exec_raise 2 s ltac:(lia) (trap_okb_raised 2 (regToZ_unsigned (spc s)) (mpcsrs s) ltac:(tauto))) as (s' & E1 & R).
    rewrite E1. exists s'. split; [reflexivity | exact R].
  Qed.

  Lemma exec_csr_nex (i: InstructionCSR) (s: MPrivMachine) (c: Z) :
    (match i with
     | Csrrw _ _ c' | Csrrs _ _ c' | Csrrc _ _ c' | Csrrwi _ _ c' | Csrrsi _ _ c' | Csrrci _ _ c' => c' = c
     | _ => False end) ->
    ExecuteCSR.csr_exists c = false ->
    exists s', exec_free (Execute.execute (CSRInstruction i)) s = OEarly s' /\ trap_result s s' 2.
  Proof.
    intros Hi He. change (Execute.execute (CSRInstruction i)) with (ExecuteCSR.execute i).
    destruct i; try contradiction; subst; cbv [ExecuteCSR.execute]; apply exec_perm_nex; exact He.
  Qed.

  Theorem InvM_CSR_undef_reg (op: csrop) (csr: mword 12) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    ExecuteCSR.csr_exists (uint csr) = false ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRReg csr rs1 rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) (uint csr)))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros He Hi Hrel Hcp Hmd.
    destruct (exec_csr_nex (csr_ci_reg op (ridx rd) (ridx rs1) (uint csr)) s (uint csr) ltac:(destruct op; exact eq_refl) He) as (s' & E & Tr).
    destruct (InvM_illegal_trap st s s' w Hi Hrel Hcp Hmd Tr) as (st1 & R & Hr & HI & Hpv & Hmd').
    exists st1, s'. exact (conj (run_execute_CSRReg_undef csr rs1 rd op st Hcp He) (conj R (conj E (conj Hr (conj HI (conj Hpv Hmd')))))).
  Qed.

  Theorem InvM_CSR_undef_imm (op: csrop) (csr: mword 12) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) (w: mword 32) :
    ExecuteCSR.csr_exists (uint csr) = false ->
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRImm csr imm rd op) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) (uint csr)))) s = OEarly s'
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros He Hi Hrel Hcp Hmd.
    destruct (exec_csr_nex (csr_ci_imm op (ridx rd) (uint imm) (uint csr)) s (uint csr) ltac:(destruct op; exact eq_refl) He) as (s' & E & Tr).
    destruct (InvM_illegal_trap st s s' w Hi Hrel Hcp Hmd Tr) as (st1 & R & Hr & HI & Hpv & Hmd').
    exists st1, s'. exact (conj (run_execute_CSRImm_undef csr imm rd op st Hcp He) (conj R (conj E (conj Hr (conj HI (conj Hpv Hmd')))))).
  Qed.
End Undef.
