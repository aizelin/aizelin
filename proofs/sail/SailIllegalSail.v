(** * Écriture d'un CSR en lecture seule : côté Sail

    [run_doCSR_ro] : en privilège Machine, une écriture ([CSRWrite] ou [CSRReadWrite]) d'un CSR dont les bits 11 et 10
    valent 11 rend [Illegal_Instruction] sans rien modifier.  La conversion de ce résultat en trap est faite par le
    [step] de Sail, absent de la sortie Rocq (docs/spec-sail-preuve-cadrage.md §5). *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List Bool.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailDecode Aizelin.Sail.SailJump
  Aizelin.Sail.SailMret Aizelin.Sail.SailTrap.
Import Defs.
Local Open Scope Z_scope.

Lemma uint_csrAccess (csr: mword 12) : 0 <= uint (csrAccess csr) < 4.
Proof. pose proof (uint_range (csrAccess csr)) as R. specialize (R ltac:(lia)). lia. Qed.

Lemma ret_bind {A B} (a: A) (f: A -> monad exception B) : returnM a >>= f = f a. Proof. reflexivity. Qed.

Lemma priv_bits_M : privLevel_to_CSR_privbits Machine = returnM (('b"11") : mword 2).
Proof. reflexivity. Qed.

Lemma csrPriv_ge (csr: mword 12) : zopz0zKzJ_u (('b"11") : mword 2) (csrPriv csr) = true.
Proof.
  unfold zopz0zKzJ_u. apply Z.geb_le.
  assert (R: 0 <= uint (csrPriv csr) < 4).
  { pose proof (uint_range (csrPriv csr)) as R. specialize (R ltac:(lia)). lia. }
  assert (U: uint ((('b"11") : mword 2)) = 3) by (vm_compute; reflexivity).
  rewrite U. lia.
Qed.

Lemma access_ro (csr: mword 12) (acc: CSRAccessType) : uint (csrAccess csr) = 3 -> (acc = CSRWrite \/ acc = CSRReadWrite) ->
  check_CSR_access csr acc = false.
Proof.
  intros Hacc Hw. unfold check_CSR_access.
  assert (E: eq_vec (csrAccess csr) (('b"11") : mword 2) = true).
  { rewrite SailMret.eq_vec_uint, Hacc. vm_compute. reflexivity. }
  rewrite E. destruct Hw as [H|H]; subst acc; reflexivity.
Qed.

Lemma check_CSR_ro (csr: mword 12) (acc: CSRAccessType) : uint (csrAccess csr) = 3 -> (acc = CSRWrite \/ acc = CSRReadWrite) ->
  check_CSR csr Machine acc = returnM false.
Proof.
  intros Hacc Hw. unfold check_CSR. rewrite (access_ro csr acc Hacc Hw).
  unfold check_CSR_priv. rewrite priv_bits_M, ret_bind. rewrite csrPriv_ge. reflexivity.
Qed.

Lemma check_res_ro (csr: mword 12) (acc: CSRAccessType) : uint (csrAccess csr) = 3 -> (acc = CSRWrite \/ acc = CSRReadWrite) ->
  check_CSR_result csr Machine acc = returnM (CSR_Illegal tt).
Proof.
  intros Hacc Hw. unfold check_CSR_result. rewrite (check_CSR_ro csr acc Hacc Hw). reflexivity.
Qed.

Lemma run_doCSR_ro (csr: mword 12) (v: mword 32) (rd: regidx) (op: csrop) (acc: CSRAccessType) (st: sstate) :
  st cur_privilege = Machine -> uint (csrAccess csr) = 3 -> (acc = CSRWrite \/ acc = CSRReadWrite) ->
  run (doCSR csr v rd op acc) st = Some (Illegal_Instruction tt, st).
Proof.
  intros Hp Hacc Hw. unfold doCSR. rewrite run_bind, run_rd, Hp. cbv iota.
  rewrite (check_res_ro csr acc Hacc Hw). reflexivity.
Qed.

Lemma run_execute_CSRReg_ro (csr: mword 12) (rs1 rd: regidx) (op: csrop) (st: sstate) :
  st cur_privilege = Machine -> uint (csrAccess csr) = 3 ->
  (csr_access_type op (generic_eq rd zreg) (generic_eq rs1 zreg) = CSRWrite \/ csr_access_type op (generic_eq rd zreg) (generic_eq rs1 zreg) = CSRReadWrite) ->
  run (execute_CSRReg csr rs1 rd op) st = Some (Illegal_Instruction tt, st).
Proof.
  intros Hp Hacc Hw. unfold execute_CSRReg. cbv zeta. rewrite run_bind, rX_bits_run. cbv iota beta.
  exact (run_doCSR_ro csr _ rd op _ st Hp Hacc Hw).
Qed.

Lemma run_execute_CSRImm_ro (csr: mword 12) (imm: mword 5) (rd: regidx) (op: csrop) (st: sstate) :
  st cur_privilege = Machine -> uint (csrAccess csr) = 3 ->
  (csr_access_type op (generic_eq rd zreg) (eq_vec imm (zeros' 5)) = CSRWrite \/ csr_access_type op (generic_eq rd zreg) (eq_vec imm (zeros' 5)) = CSRReadWrite) ->
  run (execute_CSRImm csr imm rd op) st = Some (Illegal_Instruction tt, st).
Proof.
  intros Hp Hacc Hw. unfold execute_CSRImm. cbv zeta.
  exact (run_doCSR_ro csr _ rd op _ st Hp Hacc Hw).
Qed.
