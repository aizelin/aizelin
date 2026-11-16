(** * CSR : instances de l'équivalence générale pour [mscratch] (0x340) et [mtval] (0x343)

    [equiv_CSR_340_reg] et [equiv_CSR_340_imm] ([mscratch]), [equiv_CSR_343_reg] et [equiv_CSR_343_imm] ([mtval]) : les
    six instructions ([CSRRW], [CSRRS], [CSRRC] et leurs formes immédiates), en privilège Machine des deux côtés, avec
    [rel] et [csr_rel] ([csr_tblN], deux entrées) conservées.  Chaque CSR de plus est une instance de
    [SailEquivCsrGen] : les calculs de numéro par [vm_compute], les obligations [hR], [hW], [hWx], [hTbl] de la
    relation.

    Axiomes : [functional_extensionality_dep] et [rv32d.get_16_random_bits]. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec Aizelin.Sail.SailEquivCsr
  Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrCause.
Import Defs.
Local Open Scope Z_scope.

Definition e_mtval : csr_entry := (fun st : sstate => uint (st mtval), r_mtval).
Definition e_mepc : csr_entry := (fun st : sstate => uint (apc (st mepc)), r_mepc).
Definition e_mcause : csr_entry := (fun st : sstate => uint (st mcause), fun cs => Z.lor (Z.shiftl (r_mci cs) 31) (r_mcc cs)).
Definition csr_tblN : list csr_entry := e_mscratch :: e_mtval :: e_mepc :: e_mcause :: nil.

Lemma xreg_ne_mtval i : 1 <= i < 32 -> R_bitvector_32 (xreg i) <> R_bitvector_32 mtval.
Proof.
  intros H E. injection E as E. apply (f_equal regnum) in E. rewrite regnum_xreg in E by lia. cbn in E. lia.
Qed.

Lemma xreg_ne_mepc i : 1 <= i < 32 -> R_bitvector_32 (xreg i) <> R_bitvector_32 mepc.
Proof.
  intros H E. injection E as E. apply (f_equal regnum) in E. rewrite regnum_xreg in E by lia. cbn in E. lia.
Qed.

Lemma xreg_ne_mcause i : 1 <= i < 32 -> R_bitvector_32 (xreg i) <> R_bitvector_32 mcause.
Proof.
  intros H E. injection E as E. apply (f_equal regnum) in E. rewrite regnum_xreg in E by lia. cbn in E. lia.
Qed.

Lemma m340_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"340") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m340_ext (acc: CSRAccessType) : ext_check_CSR (Ox"340") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m340_lookup : Spec.CSR.lookupCSR 832 = Spec.CSR.MScratch.
Proof. vm_compute. reflexivity. Qed.
Lemma m340_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 832 8 10)))
    (andb (Z.eqb (bitSlice 832 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 832)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma csr340_write_cb' (st: sstate) v : run (csr_id_write_callback (Ox"340") v) st = Some (tt, st).
Proof. apply csr340_write_cb. Qed.
Lemma csr340_read_cb' (st: sstate) v : run (csr_id_read_callback (Ox"340") v) st = Some (tt, st).
Proof. apply csr340_read_cb. Qed.

Lemma m343_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"343") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m343_ext (acc: CSRAccessType) : ext_check_CSR (Ox"343") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m343_lookup : Spec.CSR.lookupCSR 835 = Spec.CSR.MTVal.
Proof. vm_compute. reflexivity. Qed.
Lemma m343_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 835 8 10)))
    (andb (Z.eqb (bitSlice 835 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 835)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m343_n344 : eq_vec (Ox"343" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m343_n144 : eq_vec (Ox"343" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m343_wcb (st: sstate) v : run (csr_id_write_callback (Ox"343") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m343_rcb (st: sstate) v : run (csr_id_read_callback (Ox"343") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m343_read : read_CSR (Ox"343") = read_reg mtval. Proof. vm_compute. reflexivity. Qed.
Lemma m343_write (v: mword 32) : write_CSR (Ox"343") v = (write_reg mtval v >> (read_reg mtval >>= fun w => returnM (Ok w))).
Proof. vm_compute. reflexivity. Qed.

Lemma m341_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"341") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m341_ext (acc: CSRAccessType) : ext_check_CSR (Ox"341") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m341_lookup : Spec.CSR.lookupCSR 833 = Spec.CSR.MEPC.
Proof. vm_compute. reflexivity. Qed.
Lemma m341_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 833 8 10)))
    (andb (Z.eqb (bitSlice 833 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 833)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m341_n344 : eq_vec (Ox"341" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m341_n144 : eq_vec (Ox"341" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m341_wcb (st: sstate) v : run (csr_id_write_callback (Ox"341") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m341_rcb (st: sstate) v : run (csr_id_read_callback (Ox"341") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Lemma m342_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"342") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m342_ext (acc: CSRAccessType) : ext_check_CSR (Ox"342") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m342_lookup : Spec.CSR.lookupCSR 834 = Spec.CSR.MCause.
Proof. vm_compute. reflexivity. Qed.
Lemma m342_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 834 8 10)))
    (andb (Z.eqb (bitSlice 834 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 834)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m342_n344 : eq_vec (Ox"342" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m342_n144 : eq_vec (Ox"342" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m342_wcb (st: sstate) v : run (csr_id_write_callback (Ox"342") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m342_rcb (st: sstate) v : run (csr_id_read_callback (Ox"342") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Definition wr_cause (cs: PrivRegs) (v: Z) : PrivRegs := set_mci (set_mcc cs (bitSlice v 0 31)) (bitSlice v 31 32).

Lemma run_read_mcause1 (st: sstate) : run (read_reg mcause) st = Some (st mcause, st). Proof. reflexivity. Qed.

Lemma run_read_mtval1 (st: sstate) : run (read_reg mtval) st = Some (st mtval, st). Proof. reflexivity. Qed.

Section Inst.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma ef_getCSRField_MTVal (s: MPrivMachine) : exec_free (getCSRField MTVal) s = ONormal (r_mtval s.(mpcsrs)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma ef_setCSRField_MTVal (v: Z) (s: MPrivMachine) :
    exec_free (setCSRField MTVal v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mtval s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma ef_getCSRField_MEPC (s: MPrivMachine) : exec_free (getCSRField MEPC) s = ONormal (r_mepc s.(mpcsrs)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma ef_setCSRField_MEPC (v: Z) (s: MPrivMachine) :
    exec_free (setCSRField MEPC v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mepc s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  (** [mscratch] *)
  Lemma m340_hW (st: sstate) cs (v: mword 32) : csr_rel csr_tblN st cs ->
    csr_rel csr_tblN (supd st mscratch v) (set_mscratch cs (uint v)).
  Proof.
    intros H e [<-|[<-|[<-|[<-|[]]]]]; cbn.
    - rewrite supd_same. reflexivity.
    - rewrite supd_other by discriminate. exact (H e_mtval (or_intror (or_introl eq_refl))).
    - rewrite supd_other by discriminate. exact (H e_mepc (or_intror (or_intror (or_introl eq_refl)))).
    - rewrite supd_other by discriminate. exact (H e_mcause (or_intror (or_intror (or_intror (or_introl eq_refl))))).
  Qed.

  Lemma m340_hWx (st: sstate) (v: mword 32) :
    (forall i, 1 <= i < 32 -> supd st mscratch v (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i)))
    /\ supd st mscratch v PC = st PC.
  Proof.
    split.
    - intros i Hi. apply supd_other. apply not_eq_sym, xreg_ne_mscratch. exact Hi.
    - apply supd_other. discriminate.
  Qed.

  Lemma m340_hTbl : forall e, In e csr_tblN -> forall (st: sstate) n (v: mword 32), 0 <= n < 32 -> fst e (sset st n v) = fst e st.
  Proof.
    intros e [<-|[<-|[<-|[<-|[]]]]] st n v Hn; cbn; unfold sset; destruct (Z.eqb_spec n 0) as [->|Hn0]; try reflexivity.
    - rewrite supd_other; [reflexivity|]. apply xreg_ne_mscratch. lia.
    - rewrite supd_other; [reflexivity|]. apply xreg_ne_mtval. lia.
    - rewrite supd_other; [reflexivity|]. apply xreg_ne_mepc. lia.
    - rewrite supd_other; [reflexivity|]. apply xreg_ne_mcause. lia.
  Qed.

  Lemma m340_hRead (st: sstate) : run (read_CSR (Ox"340")) st = Some ((fun st : sstate => st mscratch) st, st).
  Proof. rewrite csr340_read. apply run_read_mscratch1. Qed.

  Lemma m340_hWrite (st: sstate) (v: mword 32) :
    run (write_CSR (Ox"340") v) st = Some (Ok ((fun (_: sstate) (v: mword 32) => v) st v), (fun (st: sstate) (v: mword 32) => supd st mscratch v) st v).
  Proof.
    rewrite csr340_write, run_write_reg_bind0, run_bind.
    rewrite (run_read_mscratch1 (supd st mscratch v)), supd_same. cbv iota beta. rewrite run_ret. reflexivity.
  Qed.

  Lemma m340_hR (st: sstate) cs : csr_rel csr_tblN st cs -> uint ((fun st : sstate => st mscratch) st) = r_mscratch cs.
  Proof. intros H. exact (H e_mscratch (or_introl eq_refl)). Qed.

  Lemma m340_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MScratch) s = ONormal (r_mscratch s.(mpcsrs)) s.
  Proof. exact (ef_getCSRField_MScratch s). Qed.

  Lemma m340_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MScratch v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mscratch s.(mpcsrs) v) s.(mpmode)).
  Proof. exact (ef_setCSRField_MScratch v s). Qed.

  Theorem equiv_CSR_340_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblN st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"340") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 832))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblN st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm. exact (equiv_CSR_reg csr_tblN (fun st : sstate => st mscratch) (fun (st: sstate) (v: mword 32) => supd st mscratch v)
      r_mscratch set_mscratch (fun _ : mword 32 => True) m340_hR (fun st cs v H _ => m340_hW st cs v H) m340_hWx m340_hTbl (Ox"340") (fun (_: sstate) (v: mword 32) => v)
      m340_hRead (fun st v _ => m340_hWrite st v) m340_check m340_ext csr340_write_cb' csr340_read_cb' e340_344 e340_144
      832 Spec.CSR.MScratch m340_lookup m340_hGet m340_hSet m340_perm op rs1 rd st s Hr Hc Hp Hm (fun _ => I)).
  Qed.

  Theorem equiv_CSR_340_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblN st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"340") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 832))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblN st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm. exact (equiv_CSR_imm csr_tblN (fun st : sstate => st mscratch) (fun (st: sstate) (v: mword 32) => supd st mscratch v)
      r_mscratch set_mscratch (fun _ : mword 32 => True) m340_hR (fun st cs v H _ => m340_hW st cs v H) m340_hWx m340_hTbl (Ox"340") (fun (_: sstate) (v: mword 32) => v)
      m340_hRead (fun st v _ => m340_hWrite st v) m340_check m340_ext csr340_write_cb' csr340_read_cb' e340_344 e340_144
      832 Spec.CSR.MScratch m340_lookup m340_hGet m340_hSet m340_perm op imm rd st s Hr Hc Hp Hm (fun _ => I)).
  Qed.

  (** [mtval] *)
  Lemma m343_hW (st: sstate) cs (v: mword 32) : csr_rel csr_tblN st cs ->
    csr_rel csr_tblN (supd st mtval v) (set_mtval cs (uint v)).
  Proof.
    intros H e [<-|[<-|[<-|[<-|[]]]]]; cbn.
    - rewrite supd_other by discriminate. exact (H e_mscratch (or_introl eq_refl)).
    - rewrite supd_same. reflexivity.
    - rewrite supd_other by discriminate. exact (H e_mepc (or_intror (or_intror (or_introl eq_refl)))).
    - rewrite supd_other by discriminate. exact (H e_mcause (or_intror (or_intror (or_intror (or_introl eq_refl))))).
  Qed.

  Lemma m343_hWx (st: sstate) (v: mword 32) :
    (forall i, 1 <= i < 32 -> supd st mtval v (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i)))
    /\ supd st mtval v PC = st PC.
  Proof.
    split.
    - intros i Hi. apply supd_other. apply not_eq_sym, xreg_ne_mtval. exact Hi.
    - apply supd_other. discriminate.
  Qed.

  Lemma m343_hRead (st: sstate) : run (read_CSR (Ox"343")) st = Some ((fun st : sstate => st mtval) st, st).
  Proof. rewrite m343_read. apply run_read_mtval1. Qed.

  Lemma m343_hWrite (st: sstate) (v: mword 32) :
    run (write_CSR (Ox"343") v) st = Some (Ok ((fun (_: sstate) (v: mword 32) => v) st v), (fun (st: sstate) (v: mword 32) => supd st mtval v) st v).
  Proof.
    rewrite m343_write, run_write_reg_bind0, run_bind.
    rewrite (run_read_mtval1 (supd st mtval v)), supd_same. cbv iota beta. rewrite run_ret. reflexivity.
  Qed.

  Lemma m343_hR (st: sstate) cs : csr_rel csr_tblN st cs -> uint ((fun st : sstate => st mtval) st) = r_mtval cs.
  Proof. intros H. exact (H e_mtval (or_intror (or_introl eq_refl))). Qed.

  Lemma m343_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MTVal) s = ONormal (r_mtval s.(mpcsrs)) s.
  Proof. exact (ef_getCSRField_MTVal s). Qed.

  Lemma m343_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MTVal v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mtval s.(mpcsrs) v) s.(mpmode)).
  Proof. exact (ef_setCSRField_MTVal v s). Qed.

  Theorem equiv_CSR_343_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblN st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"343") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 835))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblN st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm. exact (equiv_CSR_reg csr_tblN (fun st : sstate => st mtval) (fun (st: sstate) (v: mword 32) => supd st mtval v)
      r_mtval set_mtval (fun _ : mword 32 => True) m343_hR (fun st cs v H _ => m343_hW st cs v H) m343_hWx m340_hTbl (Ox"343") (fun (_: sstate) (v: mword 32) => v)
      m343_hRead (fun st v _ => m343_hWrite st v) m343_check m343_ext m343_wcb m343_rcb m343_n344 m343_n144
      835 Spec.CSR.MTVal m343_lookup m343_hGet m343_hSet m343_perm op rs1 rd st s Hr Hc Hp Hm (fun _ => I)).
  Qed.

  Theorem equiv_CSR_343_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblN st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"343") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 835))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblN st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm. exact (equiv_CSR_imm csr_tblN (fun st : sstate => st mtval) (fun (st: sstate) (v: mword 32) => supd st mtval v)
      r_mtval set_mtval (fun _ : mword 32 => True) m343_hR (fun st cs v H _ => m343_hW st cs v H) m343_hWx m340_hTbl (Ox"343") (fun (_: sstate) (v: mword 32) => v)
      m343_hRead (fun st v _ => m343_hWrite st v) m343_check m343_ext m343_wcb m343_rcb m343_n344 m343_n144
      835 Spec.CSR.MTVal m343_lookup m343_hGet m343_hSet m343_perm op imm rd st s Hr Hc Hp Hm (fun _ => I)).
  Qed.

  (** [mepc] : lecture alignée, écriture légalisée ([apc] côté Sail, [Z.land v (-4)] côté spécification) *)
  Lemma m341_hW (st: sstate) cs (v: mword 32) : csr_rel csr_tblN st cs ->
    csr_rel csr_tblN (supd st mepc (apc v)) (set_mepc cs (uint v)).
  Proof.
    intros H e [<-|[<-|[<-|[<-|[]]]]]; cbn -[apc].
    - rewrite supd_other by discriminate. exact (H e_mscratch (or_introl eq_refl)).
    - rewrite supd_other by discriminate. exact (H e_mtval (or_intror (or_introl eq_refl))).
    - rewrite supd_same, apc_idem, uint_apc. reflexivity.
    - rewrite supd_other by discriminate. exact (H e_mcause (or_intror (or_intror (or_intror (or_introl eq_refl))))).
  Qed.

  Lemma m341_hWx (st: sstate) (v: mword 32) :
    (forall i, 1 <= i < 32 -> supd st mepc (apc v) (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i)))
    /\ supd st mepc (apc v) PC = st PC.
  Proof.
    split.
    - intros i Hi. apply supd_other. apply not_eq_sym, xreg_ne_mepc. exact Hi.
    - apply supd_other. discriminate.
  Qed.

  Lemma m341_hRead (st: sstate) : run (read_CSR (Ox"341")) st = Some ((fun st : sstate => apc (st mepc)) st, st).
  Proof. rewrite m341_read. apply run_get_xepc. Qed.

  Lemma m341_hWrite (st: sstate) (v: mword 32) :
    run (write_CSR (Ox"341") v) st = Some (Ok ((fun (_: sstate) (v: mword 32) => apc v) st v), (fun (st: sstate) (v: mword 32) => supd st mepc (apc v)) st v).
  Proof. rewrite m341_write. apply run_set_xepc. Qed.

  Lemma m341_hR (st: sstate) cs : csr_rel csr_tblN st cs -> uint ((fun st : sstate => apc (st mepc)) st) = r_mepc cs.
  Proof. intros H. exact (H e_mepc (or_intror (or_intror (or_introl eq_refl)))). Qed.

  Lemma m341_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MEPC) s = ONormal (r_mepc s.(mpcsrs)) s.
  Proof. exact (ef_getCSRField_MEPC s). Qed.

  Lemma m341_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MEPC v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mepc s.(mpcsrs) v) s.(mpmode)).
  Proof. exact (ef_setCSRField_MEPC v s). Qed.

  Theorem equiv_CSR_341_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblN st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"341") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 833))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblN st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm. exact (equiv_CSR_reg csr_tblN (fun st : sstate => apc (st mepc)) (fun (st: sstate) (v: mword 32) => supd st mepc (apc v))
      r_mepc set_mepc (fun _ : mword 32 => True) m341_hR (fun st cs v H _ => m341_hW st cs v H) m341_hWx m340_hTbl (Ox"341") (fun (_: sstate) (v: mword 32) => apc v)
      m341_hRead (fun st v _ => m341_hWrite st v) m341_check m341_ext m341_wcb m341_rcb m341_n344 m341_n144
      833 Spec.CSR.MEPC m341_lookup m341_hGet m341_hSet m341_perm op rs1 rd st s Hr Hc Hp Hm (fun _ => I)).
  Qed.

  Theorem equiv_CSR_341_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblN st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"341") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 833))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblN st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm. exact (equiv_CSR_imm csr_tblN (fun st : sstate => apc (st mepc)) (fun (st: sstate) (v: mword 32) => supd st mepc (apc v))
      r_mepc set_mepc (fun _ : mword 32 => True) m341_hR (fun st cs v H _ => m341_hW st cs v H) m341_hWx m340_hTbl (Ox"341") (fun (_: sstate) (v: mword 32) => apc v)
      m341_hRead (fun st v _ => m341_hWrite st v) m341_check m341_ext m341_wcb m341_rcb m341_n344 m341_n144
      833 Spec.CSR.MEPC m341_lookup m341_hGet m341_hSet m341_perm op imm rd st s Hr Hc Hp Hm (fun _ => I)).
  Qed.

  (** [mcause] : équivalence sous la précondition « [legalize_cause] accepte la valeur écrite » ([okw_cause]) *)
  Lemma ef_getCSR_MCause (s: MPrivMachine) :
    exec_free (CSRGetSet.getCSR Spec.CSR.MCause) s = ONormal (Z.lor (Z.shiftl (r_mci s.(mpcsrs)) 31) (r_mcc s.(mpcsrs))) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma ef_getXLEN (s: MPrivMachine) : exec_free getXLEN s = ONormal 32 s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma ef_setCSRField_MCC (x: Z) (s: MPrivMachine) :
    exec_free (setCSRField MCauseCode x) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mcc s.(mpcsrs) x) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma ef_setCSRField_MCI (x: Z) (s: MPrivMachine) :
    exec_free (setCSRField MCauseInterrupt x) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mci s.(mpcsrs) x) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma ef_setCSR_MCause (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MCause v) s = ONormal tt (mkMPrivMachine s.(mpbase) (wr_cause s.(mpcsrs) v) s.(mpmode)).
  Proof.
    unfold CSRGetSet.setCSR. cbv iota. rewrite exec_free_bind, ef_getXLEN. cbv iota beta.
    rewrite exec_free_bind, ef_setCSRField_MCC. cbv iota beta. rewrite ef_setCSRField_MCI. cbn [mpbase mpcsrs mpmode].
    reflexivity.
  Qed.

  Lemma m342_hW (st: sstate) cs (v: mword 32) : csr_rel csr_tblN st cs -> okw_cause v ->
    csr_rel csr_tblN (supd st mcause v) (wr_cause cs (uint v)).
  Proof.
    intros H Hv e [<-|[<-|[<-|[<-|[]]]]]; cbn.
    - rewrite supd_other by discriminate. exact (H e_mscratch (or_introl eq_refl)).
    - rewrite supd_other by discriminate. exact (H e_mtval (or_intror (or_introl eq_refl))).
    - rewrite supd_other by discriminate. exact (H e_mepc (or_intror (or_intror (or_introl eq_refl)))).
    - rewrite supd_same. unfold okw_cause, cause_codes in Hv.
      repeat (destruct Hv as [E|Hv]; [rewrite <- E; vm_compute; reflexivity|]). contradiction.
  Qed.

  Lemma m342_hWx (st: sstate) (v: mword 32) :
    (forall i, 1 <= i < 32 -> supd st mcause v (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i)))
    /\ supd st mcause v PC = st PC.
  Proof.
    split.
    - intros i Hi. apply supd_other. apply not_eq_sym, xreg_ne_mcause. exact Hi.
    - apply supd_other. discriminate.
  Qed.

  Lemma m342_hRead (st: sstate) : run (read_CSR (Ox"342")) st = Some ((fun st : sstate => st mcause) st, st).
  Proof. rewrite m342_read. apply run_read_mcause1. Qed.

  Lemma m342_hWrite (st: sstate) (v: mword 32) : okw_cause v ->
    run (write_CSR (Ox"342") v) st = Some (Ok ((fun (_: sstate) (v: mword 32) => v) st v), (fun (st: sstate) (v: mword 32) => supd st mcause v) st v).
  Proof. intros H. exact (run_write_cause v st H). Qed.

  Lemma m342_hR (st: sstate) cs : csr_rel csr_tblN st cs -> uint ((fun st : sstate => st mcause) st) = Z.lor (Z.shiftl (r_mci cs) 31) (r_mcc cs).
  Proof. intros H. exact (H e_mcause (or_intror (or_intror (or_intror (or_introl eq_refl))))). Qed.

  Theorem equiv_CSR_342_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblN st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> okw_cause (csr_nv op (st mcause) (sget st (ridx rs1)))) ->
    exists st' s', run (execute_CSRReg (Ox"342") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 834))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblN st' s'.(mpcsrs).
  Proof.
    exact (equiv_CSR_reg csr_tblN (fun st : sstate => st mcause) (fun (st: sstate) (v: mword 32) => supd st mcause v)
      (fun cs => Z.lor (Z.shiftl (r_mci cs) 31) (r_mcc cs)) wr_cause okw_cause m342_hR m342_hW m342_hWx m340_hTbl (Ox"342")
      (fun (_: sstate) (v: mword 32) => v)
      m342_hRead m342_hWrite m342_check m342_ext m342_wcb m342_rcb m342_n344 m342_n144
      834 Spec.CSR.MCause m342_lookup ef_getCSR_MCause ef_setCSR_MCause m342_perm op rs1 rd st s).
  Qed.

  Theorem equiv_CSR_342_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblN st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> okw_cause (csr_nv op (st mcause) (zero_extend' 32 imm))) ->
    exists st' s', run (execute_CSRImm (Ox"342") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 834))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblN st' s'.(mpcsrs).
  Proof.
    exact (equiv_CSR_imm csr_tblN (fun st : sstate => st mcause) (fun (st: sstate) (v: mword 32) => supd st mcause v)
      (fun cs => Z.lor (Z.shiftl (r_mci cs) 31) (r_mcc cs)) wr_cause okw_cause m342_hR m342_hW m342_hWx m340_hTbl (Ox"342")
      (fun (_: sstate) (v: mword 32) => v)
      m342_hRead m342_hWrite m342_check m342_ext m342_wcb m342_rcb m342_n344 m342_n144
      834 Spec.CSR.MCause m342_lookup ef_getCSR_MCause ef_setCSR_MCause m342_perm op imm rd st s).
  Qed.
End Inst.
