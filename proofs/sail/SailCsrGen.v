(** * CSR : [doCSR] du modèle Sail pour un CSR quelconque, à lecture et écriture connues

    [run_doCSR_gen_*] : pour un numéro de CSR [c] dont le contrôle d'accès réussit en privilège Machine, dont la
    lecture et l'écriture ont les formes données par les hypothèses de la section ([hRead], [hWrite]) et qui n'est
    ni [mip] ni [sip], [doCSR c v rd op acc] rend [RETIRE_SUCCESS] ; l'état final est celui où le CSR a reçu
    [csr_nv op (lecture) v] (sauf lecture seule) et où [rd] a reçu l'ancienne lecture.

    Instances : un CSR de plus est un ensemble d'hypothèses calculées par [vm_compute] sur le numéro (voir
    [SailCsr]) ; la preuve d'enchaînement n'est pas refaite.

    Axiomes : ceux des fonctions du modèle que les calculs d'instances traversent. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailCsr.
Import Defs.
Local Open Scope Z_scope.

Definition csr_nv (op: csrop) (old v: mword 32) : mword 32 :=
  match op with
  | CSRRW => v
  | CSRRS => or_vec old v
  | CSRRC => and_vec old (not_vec v)
  end.

Lemma gen_ne_true_rd : generic_neq CSRRead CSRWrite = true.
Proof. vm_compute. reflexivity. Qed.
Lemma gen_eq_true_rd : generic_eq CSRRead CSRRead = true.
Proof. vm_compute. reflexivity. Qed.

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
  Hypothesis hn344 : eq_vec c (Ox"344") = false.
  Hypothesis hn144 : eq_vec c (Ox"144") = false.

  Lemma run_doCSR_gen_rw (op: csrop) (v: mword 32) (rd: regidx) (st: sstate) : st cur_privilege = Machine ->
    okw st (csr_nv op (rdv st) v) ->
    run (doCSR c v rd op CSRReadWrite) st
    = Some (RETIRE_SUCCESS, sset (wst st (csr_nv op (rdv st) v)) (ridx rd) (rdv st)).
  Proof.
    intros H Hok. unfold doCSR. rewrite run_read_reg_bind, H. cbv iota.
    rewrite run_bind, hCheck. cbv iota beta.
    rewrite run_read_reg_bind, H. cbv iota.
    rewrite hExt. change (not true) with false. cbv iota.
    rewrite csr_ne_true. cbv iota beta. rewrite run_bind, hRead. cbv iota beta.
    rewrite hn344, hn144. cbv iota beta. rewrite run_bind, run_ret. cbv iota beta.
    rewrite csr_rw_false. cbv iota. rewrite run_bind.
    change (match op with CSRRW => v | CSRRS => or_vec (rdv st) v | CSRRC => and_vec (rdv st) (not_vec v) end) with (csr_nv op (rdv st) v).
    rewrite hWrite; [|exact Hok]. cbv iota beta. rewrite run_bind0, run_bind0, wX_bits_run, hCbW, run_ret. reflexivity.
  Qed.

  Lemma run_doCSR_gen_w (v: mword 32) (rd: regidx) (st: sstate) : st cur_privilege = Machine -> okw st v ->
    run (doCSR c v rd CSRRW CSRWrite) st
    = Some (RETIRE_SUCCESS, sset (wst st v) (ridx rd) (zeros' 32)).
  Proof.
    intros H Hok. unfold doCSR. rewrite run_read_reg_bind, H. cbv iota.
    rewrite run_bind, hCheck. cbv iota beta.
    rewrite run_read_reg_bind, H. cbv iota.
    rewrite hExt. change (not true) with false. cbv iota.
    rewrite csr_ne_false. cbv iota beta. rewrite run_bind, run_ret. cbv iota beta.
    rewrite hn344, hn144. cbv iota beta. rewrite run_bind, run_ret. cbv iota beta.
    rewrite csr_w_false. cbv iota. rewrite run_bind, hWrite; [|exact Hok]. cbv iota beta.
    rewrite run_bind0, run_bind0, wX_bits_run, hCbW, run_ret. reflexivity.
  Qed.

  Lemma run_doCSR_gen_r (op: csrop) (v: mword 32) (rd: regidx) (st: sstate) : st cur_privilege = Machine ->
    run (doCSR c v rd op CSRRead) st = Some (RETIRE_SUCCESS, sset st (ridx rd) (rdv st)).
  Proof.
    intros H. unfold doCSR. rewrite run_read_reg_bind, H. cbv iota.
    rewrite run_bind, hCheck. cbv iota beta.
    rewrite run_read_reg_bind, H. cbv iota.
    rewrite hExt. change (not true) with false. cbv iota.
    rewrite gen_ne_true_rd. cbv iota beta. rewrite run_bind, hRead. cbv iota beta.
    rewrite hn344, hn144. cbv iota beta. rewrite run_bind, run_ret. cbv iota beta.
    rewrite gen_eq_true_rd. cbv iota. rewrite run_bind0, run_bind0, hCbR, wX_bits_run, run_ret. reflexivity.
  Qed.
  Definition csr_res (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) : sstate :=
    match op with
    | CSRRW => sset (wst st v) (ridx rd) (rdv st)
    | _ => if isz then sset st (ridx rd) (rdv st) else sset (wst st (csr_nv op (rdv st) v)) (ridx rd) (rdv st)
    end.

  Definition wr_needed (op: csrop) (isz: bool) : Prop :=
    match op with CSRRW => True | _ => isz = false end.

  Lemma ridx_zreg_eq (rd: regidx) : generic_eq rd zreg = true -> ridx rd = 0.
  Proof. intros E. apply generic_eq_true in E. subst rd. apply ridx_zreg. Qed.

  Lemma run_doCSR_gen (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) : st cur_privilege = Machine ->
    (wr_needed op isz -> okw st (csr_nv op (rdv st) v)) ->
    run (doCSR c v rd op (csr_access_type op (generic_eq rd zreg) isz)) st
    = Some (RETIRE_SUCCESS, csr_res op v rd isz st).
  Proof.
    intros H Hok. destruct op.
    - destruct (generic_eq rd zreg) eqn:E; cbv [csr_access_type]; cbv iota.
      + rewrite (run_doCSR_gen_w v rd st H (Hok I)). cbv [csr_res]. rewrite (ridx_zreg_eq rd E). reflexivity.
      + rewrite (run_doCSR_gen_rw CSRRW v rd st H (Hok I)). reflexivity.
    - destruct isz; cbv [csr_access_type]; cbv iota.
      + rewrite (run_doCSR_gen_r CSRRS v rd st H). reflexivity.
      + rewrite (run_doCSR_gen_rw CSRRS v rd st H (Hok eq_refl)). reflexivity.
    - destruct isz; cbv [csr_access_type]; cbv iota.
      + rewrite (run_doCSR_gen_r CSRRC v rd st H). reflexivity.
      + rewrite (run_doCSR_gen_rw CSRRC v rd st H (Hok eq_refl)). reflexivity.
  Qed.

  Lemma run_CSRReg_gen (rs1 rd: regidx) (op: csrop) (st: sstate) : st cur_privilege = Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> okw st (csr_nv op (rdv st) (sget st (ridx rs1)))) ->
    run (execute_CSRReg c rs1 rd op) st = Some (RETIRE_SUCCESS, csr_res op (sget st (ridx rs1)) rd (generic_eq rs1 zreg) st).
  Proof.
    intros H Hok. unfold execute_CSRReg. rewrite run_bind, rX_bits_run. cbv iota beta.
    exact (run_doCSR_gen op _ rd _ st H Hok).
  Qed.

  Lemma run_CSRImm_gen (imm: mword 5) (rd: regidx) (op: csrop) (st: sstate) : st cur_privilege = Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> okw st (csr_nv op (rdv st) (zero_extend' 32 imm))) ->
    run (execute_CSRImm c imm rd op) st = Some (RETIRE_SUCCESS, csr_res op (zero_extend' 32 imm) rd (eq_vec imm (zeros' 5)) st).
  Proof.
    intros H Hok. unfold execute_CSRImm. exact (run_doCSR_gen op _ rd _ st H Hok).
  Qed.
End Gen.
