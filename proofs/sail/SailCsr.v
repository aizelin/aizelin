(** * CSR : `CSRRW` sur `mscratch` dans le modèle Sail (mode machine)

    Le chemin de [execute_CSRReg] pour [mscratch] (0x340) : contrôle d'accès, lecture, écriture, callbacks.  Les calculs
    sur des constantes (numéro de CSR, privilège) sont faits par [vm_compute] ; les résultats sont énoncés par
    réécriture, car [vm_compute] sur un état écrit laisse des [eq_rect] sur des preuves.

    Restrictions : privilège courant Machine ; seul [CSRRW] et seul [mscratch] ; pas de comparaison avec la
    spécification ici.

    Axiomes : ceux des fonctions du modèle que le calcul traverse : à vérifier par [Print Assumptions]. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec.
Import Defs.
Local Open Scope Z_scope.

Lemma run_read_reg_bind {A} (r: register) (f: Arch.reg_type r -> monad exception A) (st: sstate) : run (read_reg r >>= f) st = run (f (st r)) st.
Proof. rewrite run_bind. reflexivity. Qed.

Lemma csr340_check acc st : acc = CSRReadWrite \/ acc = CSRWrite ->
  run (check_CSR_result (Ox"340") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. intros [-> | ->]; vm_compute; reflexivity. Qed.

Lemma csr340_ext acc : acc = CSRReadWrite \/ acc = CSRWrite -> ext_check_CSR (Ox"340") Machine acc = true.
Proof. intros [-> | ->]; vm_compute; reflexivity. Qed.

Lemma csr340_read : read_CSR (Ox"340") = read_reg mscratch.
Proof. vm_compute. reflexivity. Qed.

Lemma csr340_write v : write_CSR (Ox"340") v = (write_reg mscratch v >> (read_reg mscratch >>= fun w => returnM (Ok w))).
Proof. vm_compute. reflexivity. Qed.

Lemma csr340_write_cb st v : run (csr_id_write_callback (Ox"340") v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.

Lemma csr340_read_cb st v : run (csr_id_read_callback (Ox"340") v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.

Lemma csr_ne_true: generic_neq CSRReadWrite CSRWrite = true.
Proof. vm_compute. reflexivity. Qed.
Lemma csr_rw_false: generic_eq CSRReadWrite CSRRead = false.
Proof. vm_compute. reflexivity. Qed.

Lemma e340_344 : eq_vec (Ox"340" : mword 12) (Ox"344") = false.
Proof. vm_compute. reflexivity. Qed.
Lemma e340_144 : eq_vec (Ox"340" : mword 12) (Ox"144") = false.
Proof. vm_compute. reflexivity. Qed.

Lemma run_read_mscratch {A} (f: mword 32 -> monad exception A) (st: sstate) :
  run (read_reg mscratch >>= f) st = run (f (st mscratch)) st.
Proof. rewrite run_bind. reflexivity. Qed.

Lemma run_read_mscratch1 (st: sstate) : run (read_reg mscratch) st = Some (st mscratch, st).
Proof. reflexivity. Qed.

Lemma run_write_reg_bind0 {A} (r: register) (v: Arch.reg_type r) (n: monad exception A) (st: sstate) :
  run (write_reg r v >> n) st = run n (supd st r v).
Proof. rewrite run_bind0. reflexivity. Qed.

Lemma run_doCSR_340_rw (v: mword 32) (rd: regidx) (st: sstate) : st cur_privilege = Machine ->
  run (doCSR (Ox"340") v rd CSRRW CSRReadWrite) st
  = Some (RETIRE_SUCCESS, sset (supd st mscratch v) (ridx rd) (st mscratch)).
Proof.
  intros H. unfold doCSR. rewrite run_read_reg_bind, H. cbv iota.
  rewrite run_bind, (csr340_check _ st (or_introl eq_refl)). cbv iota beta.
  rewrite run_read_reg_bind, H. cbv iota.
  rewrite (csr340_ext _ (or_introl eq_refl)).
  change (not true) with false. cbv iota.
  rewrite csr340_read, csr_ne_true. cbv iota beta. rewrite run_read_mscratch.
  rewrite e340_344, e340_144. cbv iota beta. rewrite run_bind, run_ret. cbv iota beta.
  rewrite csr_rw_false. cbv iota. rewrite run_bind, csr340_write, run_write_reg_bind0, run_bind.
  rewrite (run_read_mscratch1 (supd st mscratch v)), supd_same. cbv iota beta. rewrite run_ret. cbv iota beta.
  rewrite run_bind0, run_bind0, wX_bits_run, csr340_write_cb, run_ret. reflexivity.
Qed.

Lemma csr_ne_false: generic_neq CSRWrite CSRWrite = false.
Proof. vm_compute. reflexivity. Qed.
Lemma csr_w_false: generic_eq CSRWrite CSRRead = false.
Proof. vm_compute. reflexivity. Qed.

Lemma run_doCSR_340_w (v: mword 32) (rd: regidx) (st: sstate) : st cur_privilege = Machine ->
  run (doCSR (Ox"340") v rd CSRRW CSRWrite) st
  = Some (RETIRE_SUCCESS, sset (supd st mscratch v) (ridx rd) (zeros' 32)).
Proof.
  intros H. unfold doCSR. rewrite run_read_reg_bind, H. cbv iota.
  rewrite run_bind, (csr340_check _ st (or_intror eq_refl)). cbv iota beta.
  rewrite run_read_reg_bind, H. cbv iota.
  rewrite (csr340_ext _ (or_intror eq_refl)).
  change (not true) with false. cbv iota.
  rewrite csr_ne_false. cbv iota beta. rewrite run_bind, run_ret. cbv iota beta.
  rewrite e340_344, e340_144. cbv iota beta. rewrite run_bind, run_ret. cbv iota beta.
  rewrite csr_w_false. cbv iota. rewrite run_bind, csr340_write, run_write_reg_bind0, run_bind.
  rewrite (run_read_mscratch1 (supd st mscratch v)), supd_same. cbv iota beta. rewrite run_ret. cbv iota beta.
  rewrite run_bind0, run_bind0, wX_bits_run, csr340_write_cb, run_ret. reflexivity.
Qed.

Lemma ridx_zreg : ridx zreg = 0.
Proof. vm_compute. reflexivity. Qed.

Lemma run_CSRRW_340 (rs1 rd: regidx) (st: sstate) : st cur_privilege = Machine ->
  run (execute_CSRReg (Ox"340") rs1 rd CSRRW) st
  = Some (RETIRE_SUCCESS, sset (supd st mscratch (sget st (ridx rs1))) (ridx rd) (st mscratch)).
Proof.
  intros H. unfold execute_CSRReg. rewrite run_bind, rX_bits_run. cbv iota beta.
  destruct (generic_eq rd zreg) eqn:E; cbv [csr_access_type]; cbv iota.
  - apply generic_eq_true in E. subst rd. rewrite (run_doCSR_340_w _ _ _ H), ridx_zreg. cbv [sset]. cbn. reflexivity.
  - apply run_doCSR_340_rw. exact H.
Qed.
