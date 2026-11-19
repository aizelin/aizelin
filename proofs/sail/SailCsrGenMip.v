(** * CSR : [doCSR] du modèle Sail pour [mip] (0x344)

    Copie adaptée de [SailCsrGen] : pour [mip], la valeur rendue dans [rd] est celle de [read_mip IncludePlatformInterrupts] ([dv]) et non
    celle de [read_CSR] ([rdv], qui sert à calculer la valeur écrite).  Mêmes énoncés, avec [rd] reçoit [dv st].

    Axiomes : ceux de [SailCsrGen]. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrGen.
Import Defs.
Local Open Scope Z_scope.

Section Gen.
  Variable c : mword 12.
  Variable rdv : sstate -> mword 32.
  Variable wres : sstate -> mword 32 -> mword 32.
  Variable wst : sstate -> mword 32 -> sstate.
  Variable okw : sstate -> mword 32 -> Prop.
  Hypothesis hRead : forall st, run (read_CSR c) st = Some (rdv st, st).
  Hypothesis hWrite : forall st v, okw st v -> run (write_CSR c v) st = Some (Ok (wres st v), wst st v).
  Hypothesis hCheck : forall acc st, run (check_CSR_result c Machine acc) st = Some (CSR_Check_OK tt, st).
  Hypothesis hExt : forall acc, ext_check_CSR c Machine acc = true.
  Hypothesis hCbW : forall st v, run (csr_id_write_callback c v) st = Some (tt, st).
  Hypothesis hCbR : forall st v, run (csr_id_read_callback c v) st = Some (tt, st).
  Hypothesis hn344 : eq_vec c (Ox"344") = true.
  Variable dv : sstate -> mword 32.
  Hypothesis hDest : forall st, run (read_mip IncludePlatformInterrupts) st = Some (dv st, st).

  Lemma run_doCSR_gen_rwI (op: csrop) (v: mword 32) (rd: regidx) (st: sstate) : st cur_privilege = Machine ->
    okw st (csr_nv op (rdv st) v) ->
    run (doCSR c v rd op CSRReadWrite) st
    = Some (RETIRE_SUCCESS, sset (wst st (csr_nv op (rdv st) v)) (ridx rd) (dv st)).
  Proof.
    intros H Hok. unfold doCSR. rewrite run_read_reg_bind, H. cbv iota.
    rewrite run_bind, hCheck. cbv iota beta.
    rewrite run_read_reg_bind, H. cbv iota.
    rewrite hExt. change (not true) with false. cbv iota.
    rewrite csr_ne_true. cbv iota beta. rewrite run_bind, hRead. cbv iota beta.
    rewrite hn344. cbv iota beta. rewrite run_bind, hDest. cbv iota beta.
    rewrite csr_rw_false. cbv iota. rewrite run_bind.
    change (match op with CSRRW => v | CSRRS => or_vec (rdv st) v | CSRRC => and_vec (rdv st) (not_vec v) end) with (csr_nv op (rdv st) v).
    rewrite hWrite; [|exact Hok]. cbv iota beta. rewrite run_bind0, run_bind0, wX_bits_run, hCbW, run_ret. reflexivity.
  Qed.

  Lemma run_doCSR_gen_wI (v: mword 32) (rd: regidx) (st: sstate) : st cur_privilege = Machine -> okw st v ->
    run (doCSR c v rd CSRRW CSRWrite) st
    = Some (RETIRE_SUCCESS, sset (wst st v) (ridx rd) (dv st)).
  Proof.
    intros H Hok. unfold doCSR. rewrite run_read_reg_bind, H. cbv iota.
    rewrite run_bind, hCheck. cbv iota beta.
    rewrite run_read_reg_bind, H. cbv iota.
    rewrite hExt. change (not true) with false. cbv iota.
    rewrite csr_ne_false. cbv iota beta. rewrite run_bind, run_ret. cbv iota beta.
    rewrite hn344. cbv iota beta. rewrite run_bind, hDest. cbv iota beta.
    rewrite csr_w_false. cbv iota. rewrite run_bind, hWrite; [|exact Hok]. cbv iota beta.
    rewrite run_bind0, run_bind0, wX_bits_run, hCbW, run_ret. reflexivity.
  Qed.

  Lemma run_doCSR_gen_rI (op: csrop) (v: mword 32) (rd: regidx) (st: sstate) : st cur_privilege = Machine ->
    run (doCSR c v rd op CSRRead) st = Some (RETIRE_SUCCESS, sset st (ridx rd) (dv st)).
  Proof.
    intros H. unfold doCSR. rewrite run_read_reg_bind, H. cbv iota.
    rewrite run_bind, hCheck. cbv iota beta.
    rewrite run_read_reg_bind, H. cbv iota.
    rewrite hExt. change (not true) with false. cbv iota.
    rewrite gen_ne_true_rd. cbv iota beta. rewrite run_bind, hRead. cbv iota beta.
    rewrite hn344. cbv iota beta. rewrite run_bind, hDest. cbv iota beta.
    rewrite gen_eq_true_rd. cbv iota. rewrite run_bind0, run_bind0, hCbR, wX_bits_run, run_ret. reflexivity.
  Qed.
  Definition csr_resI (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) : sstate :=
    match op with
    | CSRRW => sset (wst st v) (ridx rd) (dv st)
    | _ => if isz then sset st (ridx rd) (dv st) else sset (wst st (csr_nv op (rdv st) v)) (ridx rd) (dv st)
    end.

  Definition wr_neededI (op: csrop) (isz: bool) : Prop :=
    match op with CSRRW => True | _ => isz = false end.

  Lemma run_doCSR_genI (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) : st cur_privilege = Machine ->
    (wr_neededI op isz -> okw st (csr_nv op (rdv st) v)) ->
    run (doCSR c v rd op (csr_access_type op (generic_eq rd zreg) isz)) st
    = Some (RETIRE_SUCCESS, csr_resI op v rd isz st).
  Proof.
    intros H Hok. destruct op.
    - destruct (generic_eq rd zreg) eqn:E; cbv [csr_access_type]; cbv iota.
      + rewrite (run_doCSR_gen_wI v rd st H (Hok I)). cbv [csr_resI]. rewrite (ridx_zreg_eq rd E). reflexivity.
      + rewrite (run_doCSR_gen_rwI CSRRW v rd st H (Hok I)). reflexivity.
    - destruct isz; cbv [csr_access_type]; cbv iota.
      + rewrite (run_doCSR_gen_rI CSRRS v rd st H). reflexivity.
      + rewrite (run_doCSR_gen_rwI CSRRS v rd st H (Hok eq_refl)). reflexivity.
    - destruct isz; cbv [csr_access_type]; cbv iota.
      + rewrite (run_doCSR_gen_rI CSRRC v rd st H). reflexivity.
      + rewrite (run_doCSR_gen_rwI CSRRC v rd st H (Hok eq_refl)). reflexivity.
  Qed.

  Lemma run_CSRReg_genI (rs1 rd: regidx) (op: csrop) (st: sstate) : st cur_privilege = Machine ->
    (wr_neededI op (generic_eq rs1 zreg) -> okw st (csr_nv op (rdv st) (sget st (ridx rs1)))) ->
    run (execute_CSRReg c rs1 rd op) st = Some (RETIRE_SUCCESS, csr_resI op (sget st (ridx rs1)) rd (generic_eq rs1 zreg) st).
  Proof.
    intros H Hok. unfold execute_CSRReg. rewrite run_bind, rX_bits_run. cbv iota beta.
    exact (run_doCSR_genI op _ rd _ st H Hok).
  Qed.

  Lemma run_CSRImm_genI (imm: mword 5) (rd: regidx) (op: csrop) (st: sstate) : st cur_privilege = Machine ->
    (wr_neededI op (eq_vec imm (zeros' 5)) -> okw st (csr_nv op (rdv st) (zero_extend' 32 imm))) ->
    run (execute_CSRImm c imm rd op) st = Some (RETIRE_SUCCESS, csr_resI op (zero_extend' 32 imm) rd (eq_vec imm (zeros' 5)) st).
  Proof.
    intros H Hok. unfold execute_CSRImm. exact (run_doCSR_genI op _ rd _ st H Hok).
  Qed.
End Gen.
