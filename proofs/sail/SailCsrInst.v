(** * CSR : instances de l'équivalence générale pour [mscratch] (0x340) et [mtval] (0x343)

    [equiv_CSR_340_reg] et [equiv_CSR_340_imm] ([mscratch]), [equiv_CSR_343_reg] et [equiv_CSR_343_imm] ([mtval]) : les
    six instructions ([CSRRW], [CSRRS], [CSRRC] et leurs formes immédiates), en privilège Machine des deux côtés, avec
    [rel] et [csr_rel] ([csr_tblA], deux entrées) conservées.  Chaque CSR de plus est une instance de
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
  Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrCause Aizelin.Sail.SailCsrPmp Aizelin.Sail.SailCsrPmpAddr Aizelin.Sail.SailCsrPmpLock Aizelin.Sail.SailVecLemmas.
Import Defs.
Local Open Scope Z_scope.

Definition e_mtval : csr_entry := (fun st : sstate => uint (st mtval), r_mtval).
Definition e_mepc : csr_entry := (fun st : sstate => uint (apc (st mepc)), r_mepc).
Definition e_mcause : csr_entry := (fun st : sstate => uint (st mcause), fun cs => Z.lor (Z.shiftl (r_mci cs) 31) (r_mcc cs)).
Definition csr_tblA : list csr_entry :=
  e_mscratch :: e_mtval :: e_mepc :: e_mcause ::
  e_pcfg 0 :: e_pcfg 1 :: e_pcfg 2 :: e_pcfg 3 :: e_paddr 0 :: e_paddr 1 :: e_paddr 2 :: e_paddr 3 :: e_plegal :: e_pl4 :: e_prange :: nil.

Ltac in_list := repeat first [left; reflexivity | right].

(** Les entrées PMP ne dépendent que de [pmpcfg_n], [pmpaddr_n] et des champs PMP de la spécification : une écriture
    d'un autre CSR ne les change pas. *)
Ltac other_entry H :=
  cbn -[apc]; try rewrite supd_other by discriminate;
  first [ exact (H (e_pcfg 0) ltac:(in_list)) | exact (H (e_pcfg 1) ltac:(in_list))
        | exact (H (e_pcfg 2) ltac:(in_list)) | exact (H (e_pcfg 3) ltac:(in_list))
        | exact (H (e_paddr 0) ltac:(in_list)) | exact (H (e_paddr 1) ltac:(in_list))
        | exact (H (e_paddr 2) ltac:(in_list)) | exact (H (e_paddr 3) ltac:(in_list))
        | exact (H e_plegal ltac:(in_list)) | exact (H e_pl4 ltac:(in_list)) | exact (H e_prange ltac:(in_list)) ].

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


Lemma mA0_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3B0") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mA0_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3B0") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mA0_lookup : Spec.CSR.lookupCSR 944 = Spec.CSR.PMPAddr0.
Proof. vm_compute. reflexivity. Qed.
Lemma mA0_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 944 8 10)))
    (andb (Z.eqb (bitSlice 944 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 944)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mA0_n344 : eq_vec (Ox"3B0" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mA0_n144 : eq_vec (Ox"3B0" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mA0_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3B0") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mA0_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3B0") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mA0_read : read_CSR (Ox"3B0") = pmpReadAddrReg 0.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mA0_write (v: mword 32) : write_CSR (Ox"3B0") v = (pmpWriteAddrReg 0 v >> (pmpReadAddrReg 0 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.

Lemma mA1_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3B1") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mA1_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3B1") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mA1_lookup : Spec.CSR.lookupCSR 945 = Spec.CSR.PMPAddr1.
Proof. vm_compute. reflexivity. Qed.
Lemma mA1_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 945 8 10)))
    (andb (Z.eqb (bitSlice 945 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 945)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mA1_n344 : eq_vec (Ox"3B1" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mA1_n144 : eq_vec (Ox"3B1" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mA1_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3B1") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mA1_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3B1") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mA1_read : read_CSR (Ox"3B1") = pmpReadAddrReg 1.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mA1_write (v: mword 32) : write_CSR (Ox"3B1") v = (pmpWriteAddrReg 1 v >> (pmpReadAddrReg 1 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.

Lemma mA2_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3B2") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mA2_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3B2") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mA2_lookup : Spec.CSR.lookupCSR 946 = Spec.CSR.PMPAddr2.
Proof. vm_compute. reflexivity. Qed.
Lemma mA2_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 946 8 10)))
    (andb (Z.eqb (bitSlice 946 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 946)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mA2_n344 : eq_vec (Ox"3B2" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mA2_n144 : eq_vec (Ox"3B2" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mA2_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3B2") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mA2_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3B2") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mA2_read : read_CSR (Ox"3B2") = pmpReadAddrReg 2.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mA2_write (v: mword 32) : write_CSR (Ox"3B2") v = (pmpWriteAddrReg 2 v >> (pmpReadAddrReg 2 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.

Lemma mA3_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3B3") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mA3_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3B3") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mA3_lookup : Spec.CSR.lookupCSR 947 = Spec.CSR.PMPAddr3.
Proof. vm_compute. reflexivity. Qed.
Lemma mA3_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 947 8 10)))
    (andb (Z.eqb (bitSlice 947 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 947)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mA3_n344 : eq_vec (Ox"3B3" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mA3_n144 : eq_vec (Ox"3B3" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mA3_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3B3") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mA3_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3B3") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mA3_read : read_CSR (Ox"3B3") = pmpReadAddrReg 3.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mA3_write (v: mword 32) : write_CSR (Ox"3B3") v = (pmpWriteAddrReg 3 v >> (pmpReadAddrReg 3 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.

Section Inst.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma rel_P_of_A (st: sstate) cs : csr_rel csr_tblA st cs -> csr_rel csr_tblP st cs.
  Proof.
    intros H e He. apply H.
    destruct He as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]; in_list.
  Qed.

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
  Lemma m340_hW (st: sstate) cs (v: mword 32) : csr_rel csr_tblA st cs ->
    csr_rel csr_tblA (supd st mscratch v) (set_mscratch cs (uint v)).
  Proof.
    intros H e [<-|[<-|[<-|[<-|He]]]]; cbn.
    - rewrite supd_same. reflexivity.
    - rewrite supd_other by discriminate. exact (H e_mtval (or_intror (or_introl eq_refl))).
    - rewrite supd_other by discriminate. exact (H e_mepc (or_intror (or_intror (or_introl eq_refl)))).
    - rewrite supd_other by discriminate. exact (H e_mcause (or_intror (or_intror (or_intror (or_introl eq_refl))))).
    - destruct He as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]; other_entry H.
  Qed.

  Lemma m340_hWx (st: sstate) (v: mword 32) :
    (forall i, 1 <= i < 32 -> supd st mscratch v (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i)))
    /\ supd st mscratch v PC = st PC.
  Proof.
    split.
    - intros i Hi. apply supd_other. apply not_eq_sym, xreg_ne_mscratch. exact Hi.
    - apply supd_other. discriminate.
  Qed.

  Lemma m340_hTbl : forall e, In e csr_tblA -> forall (st: sstate) n (v: mword 32), 0 <= n < 32 -> fst e (sset st n v) = fst e st.
  Proof.
    intros e He st n v Hn. destruct He as [<-|[<-|[<-|[<-|He]]]]; cbn; unfold sset; destruct (Z.eqb_spec n 0) as [->|Hn0]; try reflexivity.
    - rewrite supd_other; [reflexivity|]. apply xreg_ne_mscratch. lia.
    - rewrite supd_other; [reflexivity|]. apply xreg_ne_mtval. lia.
    - rewrite supd_other; [reflexivity|]. apply xreg_ne_mepc. lia.
    - rewrite supd_other; [reflexivity|]. apply xreg_ne_mcause. lia.
    - destruct He as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]; cbn; unfold sset;
        replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hn0);
        try (rewrite supd_other by discriminate); reflexivity.
  Qed.

  Lemma m340_hRead (st: sstate) : run (read_CSR (Ox"340")) st = Some ((fun st : sstate => st mscratch) st, st).
  Proof. rewrite csr340_read. apply run_read_mscratch1. Qed.

  Lemma m340_hWrite (st: sstate) (v: mword 32) :
    run (write_CSR (Ox"340") v) st = Some (Ok ((fun (_: sstate) (v: mword 32) => v) st v), (fun (st: sstate) (v: mword 32) => supd st mscratch v) st v).
  Proof.
    rewrite csr340_write, run_write_reg_bind0, run_bind.
    rewrite (run_read_mscratch1 (supd st mscratch v)), supd_same. cbv iota beta. rewrite run_ret. reflexivity.
  Qed.

  Lemma m340_hR (st: sstate) cs : csr_rel csr_tblA st cs -> uint ((fun st : sstate => st mscratch) st) = r_mscratch cs.
  Proof. intros H. exact (H e_mscratch (or_introl eq_refl)). Qed.

  Lemma m340_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MScratch) s = ONormal (r_mscratch s.(mpcsrs)) s.
  Proof. exact (ef_getCSRField_MScratch s). Qed.

  Lemma m340_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MScratch v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mscratch s.(mpcsrs) v) s.(mpmode)).
  Proof. exact (ef_setCSRField_MScratch v s). Qed.

  Theorem equiv_CSR_340_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"340") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 832))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm. exact (equiv_CSR_reg csr_tblA (fun st : sstate => st mscratch) (fun (st: sstate) (v: mword 32) => supd st mscratch v)
      r_mscratch set_mscratch (fun _ _ => True) m340_hR (fun st cs v H _ => m340_hW st cs v H) m340_hWx m340_hTbl (Ox"340") (fun (_: sstate) (v: mword 32) => v)
      m340_hRead (fun st v _ => m340_hWrite st v) m340_check m340_ext csr340_write_cb' csr340_read_cb' e340_344 e340_144
      832 Spec.CSR.MScratch m340_lookup m340_hGet m340_hSet m340_perm op rs1 rd st s Hr Hc Hp Hm (fun _ => I)).
  Qed.

  Theorem equiv_CSR_340_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"340") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 832))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm. exact (equiv_CSR_imm csr_tblA (fun st : sstate => st mscratch) (fun (st: sstate) (v: mword 32) => supd st mscratch v)
      r_mscratch set_mscratch (fun _ _ => True) m340_hR (fun st cs v H _ => m340_hW st cs v H) m340_hWx m340_hTbl (Ox"340") (fun (_: sstate) (v: mword 32) => v)
      m340_hRead (fun st v _ => m340_hWrite st v) m340_check m340_ext csr340_write_cb' csr340_read_cb' e340_344 e340_144
      832 Spec.CSR.MScratch m340_lookup m340_hGet m340_hSet m340_perm op imm rd st s Hr Hc Hp Hm (fun _ => I)).
  Qed.

  (** [mtval] *)
  Lemma m343_hW (st: sstate) cs (v: mword 32) : csr_rel csr_tblA st cs ->
    csr_rel csr_tblA (supd st mtval v) (set_mtval cs (uint v)).
  Proof.
    intros H e [<-|[<-|[<-|[<-|He]]]]; cbn.
    - rewrite supd_other by discriminate. exact (H e_mscratch (or_introl eq_refl)).
    - rewrite supd_same. reflexivity.
    - rewrite supd_other by discriminate. exact (H e_mepc (or_intror (or_intror (or_introl eq_refl)))).
    - rewrite supd_other by discriminate. exact (H e_mcause (or_intror (or_intror (or_intror (or_introl eq_refl))))).
    - destruct He as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]; other_entry H.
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

  Lemma m343_hR (st: sstate) cs : csr_rel csr_tblA st cs -> uint ((fun st : sstate => st mtval) st) = r_mtval cs.
  Proof. intros H. exact (H e_mtval (or_intror (or_introl eq_refl))). Qed.

  Lemma m343_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MTVal) s = ONormal (r_mtval s.(mpcsrs)) s.
  Proof. exact (ef_getCSRField_MTVal s). Qed.

  Lemma m343_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MTVal v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mtval s.(mpcsrs) v) s.(mpmode)).
  Proof. exact (ef_setCSRField_MTVal v s). Qed.

  Theorem equiv_CSR_343_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"343") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 835))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm. exact (equiv_CSR_reg csr_tblA (fun st : sstate => st mtval) (fun (st: sstate) (v: mword 32) => supd st mtval v)
      r_mtval set_mtval (fun _ _ => True) m343_hR (fun st cs v H _ => m343_hW st cs v H) m343_hWx m340_hTbl (Ox"343") (fun (_: sstate) (v: mword 32) => v)
      m343_hRead (fun st v _ => m343_hWrite st v) m343_check m343_ext m343_wcb m343_rcb m343_n344 m343_n144
      835 Spec.CSR.MTVal m343_lookup m343_hGet m343_hSet m343_perm op rs1 rd st s Hr Hc Hp Hm (fun _ => I)).
  Qed.

  Theorem equiv_CSR_343_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"343") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 835))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm. exact (equiv_CSR_imm csr_tblA (fun st : sstate => st mtval) (fun (st: sstate) (v: mword 32) => supd st mtval v)
      r_mtval set_mtval (fun _ _ => True) m343_hR (fun st cs v H _ => m343_hW st cs v H) m343_hWx m340_hTbl (Ox"343") (fun (_: sstate) (v: mword 32) => v)
      m343_hRead (fun st v _ => m343_hWrite st v) m343_check m343_ext m343_wcb m343_rcb m343_n344 m343_n144
      835 Spec.CSR.MTVal m343_lookup m343_hGet m343_hSet m343_perm op imm rd st s Hr Hc Hp Hm (fun _ => I)).
  Qed.

  (** [mepc] : lecture alignée, écriture légalisée ([apc] côté Sail, [Z.land v (-4)] côté spécification) *)
  Lemma m341_hW (st: sstate) cs (v: mword 32) : csr_rel csr_tblA st cs ->
    csr_rel csr_tblA (supd st mepc (apc v)) (set_mepc cs (uint v)).
  Proof.
    intros H e [<-|[<-|[<-|[<-|He]]]]; cbn -[apc].
    - rewrite supd_other by discriminate. exact (H e_mscratch (or_introl eq_refl)).
    - rewrite supd_other by discriminate. exact (H e_mtval (or_intror (or_introl eq_refl))).
    - rewrite supd_same, apc_idem, uint_apc. reflexivity.
    - rewrite supd_other by discriminate. exact (H e_mcause (or_intror (or_intror (or_intror (or_introl eq_refl))))).
    - destruct He as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]; other_entry H.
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

  Lemma m341_hR (st: sstate) cs : csr_rel csr_tblA st cs -> uint ((fun st : sstate => apc (st mepc)) st) = r_mepc cs.
  Proof. intros H. exact (H e_mepc (or_intror (or_intror (or_introl eq_refl)))). Qed.

  Lemma m341_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MEPC) s = ONormal (r_mepc s.(mpcsrs)) s.
  Proof. exact (ef_getCSRField_MEPC s). Qed.

  Lemma m341_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MEPC v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mepc s.(mpcsrs) v) s.(mpmode)).
  Proof. exact (ef_setCSRField_MEPC v s). Qed.

  Theorem equiv_CSR_341_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"341") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 833))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm. exact (equiv_CSR_reg csr_tblA (fun st : sstate => apc (st mepc)) (fun (st: sstate) (v: mword 32) => supd st mepc (apc v))
      r_mepc set_mepc (fun _ _ => True) m341_hR (fun st cs v H _ => m341_hW st cs v H) m341_hWx m340_hTbl (Ox"341") (fun (_: sstate) (v: mword 32) => apc v)
      m341_hRead (fun st v _ => m341_hWrite st v) m341_check m341_ext m341_wcb m341_rcb m341_n344 m341_n144
      833 Spec.CSR.MEPC m341_lookup m341_hGet m341_hSet m341_perm op rs1 rd st s Hr Hc Hp Hm (fun _ => I)).
  Qed.

  Theorem equiv_CSR_341_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"341") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 833))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm. exact (equiv_CSR_imm csr_tblA (fun st : sstate => apc (st mepc)) (fun (st: sstate) (v: mword 32) => supd st mepc (apc v))
      r_mepc set_mepc (fun _ _ => True) m341_hR (fun st cs v H _ => m341_hW st cs v H) m341_hWx m340_hTbl (Ox"341") (fun (_: sstate) (v: mword 32) => apc v)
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

  Lemma m342_hW (st: sstate) cs (v: mword 32) : csr_rel csr_tblA st cs -> okw_cause v ->
    csr_rel csr_tblA (supd st mcause v) (wr_cause cs (uint v)).
  Proof.
    intros H Hv e [<-|[<-|[<-|[<-|He]]]]; cbn.
    - rewrite supd_other by discriminate. exact (H e_mscratch (or_introl eq_refl)).
    - rewrite supd_other by discriminate. exact (H e_mtval (or_intror (or_introl eq_refl))).
    - rewrite supd_other by discriminate. exact (H e_mepc (or_intror (or_intror (or_introl eq_refl)))).
    - rewrite supd_same. unfold okw_cause, cause_codes in Hv.
      repeat (destruct Hv as [E|Hv]; [rewrite <- E; vm_compute; reflexivity|]). contradiction.
    - destruct He as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]; other_entry H.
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

  Lemma m342_hR (st: sstate) cs : csr_rel csr_tblA st cs -> uint ((fun st : sstate => st mcause) st) = Z.lor (Z.shiftl (r_mci cs) 31) (r_mcc cs).
  Proof. intros H. exact (H e_mcause (or_intror (or_intror (or_intror (or_introl eq_refl))))). Qed.

  Theorem equiv_CSR_342_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> okw_cause (csr_nv op (st mcause) (sget st (ridx rs1)))) ->
    exists st' s', run (execute_CSRReg (Ox"342") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 834))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    exact (equiv_CSR_reg csr_tblA (fun st : sstate => st mcause) (fun (st: sstate) (v: mword 32) => supd st mcause v)
      (fun cs => Z.lor (Z.shiftl (r_mci cs) 31) (r_mcc cs)) wr_cause (fun _ v => okw_cause v) m342_hR m342_hW m342_hWx m340_hTbl (Ox"342")
      (fun (_: sstate) (v: mword 32) => v)
      m342_hRead m342_hWrite m342_check m342_ext m342_wcb m342_rcb m342_n344 m342_n144
      834 Spec.CSR.MCause m342_lookup ef_getCSR_MCause ef_setCSR_MCause m342_perm op rs1 rd st s).
  Qed.

  Theorem equiv_CSR_342_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> okw_cause (csr_nv op (st mcause) (zero_extend' 32 imm))) ->
    exists st' s', run (execute_CSRImm (Ox"342") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 834))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    exact (equiv_CSR_imm csr_tblA (fun st : sstate => st mcause) (fun (st: sstate) (v: mword 32) => supd st mcause v)
      (fun cs => Z.lor (Z.shiftl (r_mci cs) 31) (r_mcc cs)) wr_cause (fun _ v => okw_cause v) m342_hR m342_hW m342_hWx m340_hTbl (Ox"342")
      (fun (_: sstate) (v: mword 32) => v)
      m342_hRead m342_hWrite m342_check m342_ext m342_wcb m342_rcb m342_n344 m342_n144
      834 Spec.CSR.MCause m342_lookup ef_getCSR_MCause ef_setCSR_MCause m342_perm op imm rd st s).
  Qed.

  (** [pmpaddr0] : écriture sous « entrée non verrouillée » et [uint v < 2^30] *)
  Lemma ef_getCSRField_PA0 (s: MPrivMachine) : exec_free (getCSRField PMPAddr0) s = ONormal (r_pmpaddr0 s.(mpcsrs)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma ef_setCSRField_PA0 (v: Z) (s: MPrivMachine) :
    exec_free (setCSRField PMPAddr0 v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_pmpaddr0 s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Definition okwA0 (st: sstate) (v: mword 32) : Prop := uint v < 2 ^ 30 /\ lockfree 0 st.

  Lemma mA0_hW (st: sstate) cs (v: mword 32) : csr_rel csr_tblA st cs -> okwA0 st v ->
    csr_rel csr_tblA (supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 0 v)) (set_pmpaddr0 cs (uint v)).
  Proof.
    intros H Hok e He.
    destruct He as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]]].
    all: cbn -[apc vec_update_dec].
    all: try (try rewrite supd_other by discriminate; first [ exact (H e_mscratch ltac:(in_list)) | exact (H e_mtval ltac:(in_list))
         | exact (H e_mepc ltac:(in_list)) | exact (H e_mcause ltac:(in_list))
         | exact (H (e_pcfg 0) ltac:(in_list)) | exact (H (e_pcfg 1) ltac:(in_list)) | exact (H (e_pcfg 2) ltac:(in_list)) | exact (H (e_pcfg 3) ltac:(in_list))
         | exact (H e_plegal ltac:(in_list)) | exact (H e_pl4 ltac:(in_list)) | exact (H e_prange ltac:(in_list)) ]).
    all: try (rewrite supd_same, vec_access_update_dec by (cbn; lia);
              cbn [Z.eqb Z.of_nat Pos.of_succ_nat Pos.eqb]; first [ reflexivity | exact (H (e_paddr 0) ltac:(in_list)) | exact (H (e_paddr 1) ltac:(in_list))
                | exact (H (e_paddr 2) ltac:(in_list)) | exact (H (e_paddr 3) ltac:(in_list)) ]).
  Qed.

  Lemma mA0_hWx (st: sstate) (v: mword 32) :
    (forall i, 1 <= i < 32 -> supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 0 v) (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i)))
    /\ supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 0 v) PC = st PC.
  Proof. split; [intros i Hi|]; apply supd_other; discriminate. Qed.

  Lemma mA0_hRead (st: sstate) : run (read_CSR (Ox"3B0")) st = Some ((fun st : sstate => vec_access_dec (st pmpaddr_n) 0) st, st).
  Proof. rewrite mA0_read. apply run_pmpReadAddrReg. Qed.

  Lemma mA0_hWrite (st: sstate) (v: mword 32) : okwA0 st v ->
    run (write_CSR (Ox"3B0") v) st = Some (Ok ((fun (_: sstate) (v: mword 32) => v) st v),
      (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 0 v)) st v).
  Proof.
    intros [Hv [HL1 HL2]]. rewrite mA0_write, run_bind0, (run_pmpWriteAddrReg 0 v st ltac:(lia) Hv HL1 HL2).
    rewrite run_bind, run_pmpReadAddrReg, supd_same, vec_access_update_dec by (cbn; lia).
    cbn [Z.eqb Pos.eqb]. cbv iota beta. rewrite run_ret. reflexivity.
  Qed.

  Lemma mA0_hR (st: sstate) cs : csr_rel csr_tblA st cs -> uint ((fun st : sstate => vec_access_dec (st pmpaddr_n) 0) st) = r_pmpaddr0 cs.
  Proof. intros H. exact (H (e_paddr 0) ltac:(in_list)). Qed.

  Lemma mA0_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.PMPAddr0) s = ONormal (r_pmpaddr0 s.(mpcsrs)) s.
  Proof. exact (ef_getCSRField_PA0 s). Qed.

  Lemma mA0_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.PMPAddr0 v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_pmpaddr0 s.(mpcsrs) v) s.(mpmode)).
  Proof. exact (ef_setCSRField_PA0 v s). Qed.

  Theorem equiv_CSR_3B0_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 0) (sget st (ridx rs1))) < 2 ^ 30) ->
    exists st' s', run (execute_CSRReg (Ox"3B0") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 944))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm Hlt.
    exact (equiv_CSR_reg csr_tblA (fun st : sstate => vec_access_dec (st pmpaddr_n) 0) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 0 v))
      r_pmpaddr0 set_pmpaddr0 okwA0 mA0_hR mA0_hW mA0_hWx m340_hTbl (Ox"3B0") (fun (_: sstate) (v: mword 32) => v)
      mA0_hRead mA0_hWrite mA0_check mA0_ext mA0_wcb mA0_rcb mA0_n344 mA0_n144
      944 Spec.CSR.PMPAddr0 mA0_lookup mA0_hGet mA0_hSet mA0_perm op rs1 rd st s Hr Hc Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 0 st _ ltac:(lia) (rel_P_of_A st _ Hc)))).
  Qed.

  Theorem equiv_CSR_3B0_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 0) (zero_extend' 32 imm)) < 2 ^ 30) ->
    exists st' s', run (execute_CSRImm (Ox"3B0") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 944))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm Hlt.
    exact (equiv_CSR_imm csr_tblA (fun st : sstate => vec_access_dec (st pmpaddr_n) 0) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 0 v))
      r_pmpaddr0 set_pmpaddr0 okwA0 mA0_hR mA0_hW mA0_hWx m340_hTbl (Ox"3B0") (fun (_: sstate) (v: mword 32) => v)
      mA0_hRead mA0_hWrite mA0_check mA0_ext mA0_wcb mA0_rcb mA0_n344 mA0_n144
      944 Spec.CSR.PMPAddr0 mA0_lookup mA0_hGet mA0_hSet mA0_perm op imm rd st s Hr Hc Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 0 st _ ltac:(lia) (rel_P_of_A st _ Hc)))).
  Qed.

  (** [pmpaddr1] : écriture sous « entrée non verrouillée » et [uint v < 2^30] *)
  Lemma ef_getCSRField_PA1 (s: MPrivMachine) : exec_free (getCSRField PMPAddr1) s = ONormal (r_pmpaddr1 s.(mpcsrs)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma ef_setCSRField_PA1 (v: Z) (s: MPrivMachine) :
    exec_free (setCSRField PMPAddr1 v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_pmpaddr1 s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Definition okwA1 (st: sstate) (v: mword 32) : Prop := uint v < 2 ^ 30 /\ lockfree 1 st.

  Lemma mA1_hW (st: sstate) cs (v: mword 32) : csr_rel csr_tblA st cs -> okwA1 st v ->
    csr_rel csr_tblA (supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 1 v)) (set_pmpaddr1 cs (uint v)).
  Proof.
    intros H Hok e He.
    destruct He as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]]].
    all: cbn -[apc vec_update_dec].
    all: try (try rewrite supd_other by discriminate; first [ exact (H e_mscratch ltac:(in_list)) | exact (H e_mtval ltac:(in_list))
         | exact (H e_mepc ltac:(in_list)) | exact (H e_mcause ltac:(in_list))
         | exact (H (e_pcfg 0) ltac:(in_list)) | exact (H (e_pcfg 1) ltac:(in_list)) | exact (H (e_pcfg 2) ltac:(in_list)) | exact (H (e_pcfg 3) ltac:(in_list))
         | exact (H e_plegal ltac:(in_list)) | exact (H e_pl4 ltac:(in_list)) | exact (H e_prange ltac:(in_list)) ]).
    all: try (rewrite supd_same, vec_access_update_dec by (cbn; lia);
              cbn [Z.eqb Z.of_nat Pos.of_succ_nat Pos.eqb]; first [ reflexivity | exact (H (e_paddr 0) ltac:(in_list)) | exact (H (e_paddr 1) ltac:(in_list))
                | exact (H (e_paddr 2) ltac:(in_list)) | exact (H (e_paddr 3) ltac:(in_list)) ]).
  Qed.

  Lemma mA1_hWx (st: sstate) (v: mword 32) :
    (forall i, 1 <= i < 32 -> supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 1 v) (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i)))
    /\ supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 1 v) PC = st PC.
  Proof. split; [intros i Hi|]; apply supd_other; discriminate. Qed.

  Lemma mA1_hRead (st: sstate) : run (read_CSR (Ox"3B1")) st = Some ((fun st : sstate => vec_access_dec (st pmpaddr_n) 1) st, st).
  Proof. rewrite mA1_read. apply run_pmpReadAddrReg. Qed.

  Lemma mA1_hWrite (st: sstate) (v: mword 32) : okwA1 st v ->
    run (write_CSR (Ox"3B1") v) st = Some (Ok ((fun (_: sstate) (v: mword 32) => v) st v),
      (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 1 v)) st v).
  Proof.
    intros [Hv [HL1 HL2]]. rewrite mA1_write, run_bind0, (run_pmpWriteAddrReg 1 v st ltac:(lia) Hv HL1 HL2).
    rewrite run_bind, run_pmpReadAddrReg, supd_same, vec_access_update_dec by (cbn; lia).
    cbn [Z.eqb Pos.eqb]. cbv iota beta. rewrite run_ret. reflexivity.
  Qed.

  Lemma mA1_hR (st: sstate) cs : csr_rel csr_tblA st cs -> uint ((fun st : sstate => vec_access_dec (st pmpaddr_n) 1) st) = r_pmpaddr1 cs.
  Proof. intros H. exact (H (e_paddr 1) ltac:(in_list)). Qed.

  Lemma mA1_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.PMPAddr1) s = ONormal (r_pmpaddr1 s.(mpcsrs)) s.
  Proof. exact (ef_getCSRField_PA1 s). Qed.

  Lemma mA1_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.PMPAddr1 v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_pmpaddr1 s.(mpcsrs) v) s.(mpmode)).
  Proof. exact (ef_setCSRField_PA1 v s). Qed.

  Theorem equiv_CSR_3B1_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 1) (sget st (ridx rs1))) < 2 ^ 30) ->
    exists st' s', run (execute_CSRReg (Ox"3B1") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 945))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm Hlt.
    exact (equiv_CSR_reg csr_tblA (fun st : sstate => vec_access_dec (st pmpaddr_n) 1) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 1 v))
      r_pmpaddr1 set_pmpaddr1 okwA1 mA1_hR mA1_hW mA1_hWx m340_hTbl (Ox"3B1") (fun (_: sstate) (v: mword 32) => v)
      mA1_hRead mA1_hWrite mA1_check mA1_ext mA1_wcb mA1_rcb mA1_n344 mA1_n144
      945 Spec.CSR.PMPAddr1 mA1_lookup mA1_hGet mA1_hSet mA1_perm op rs1 rd st s Hr Hc Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 1 st _ ltac:(lia) (rel_P_of_A st _ Hc)))).
  Qed.

  Theorem equiv_CSR_3B1_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 1) (zero_extend' 32 imm)) < 2 ^ 30) ->
    exists st' s', run (execute_CSRImm (Ox"3B1") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 945))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm Hlt.
    exact (equiv_CSR_imm csr_tblA (fun st : sstate => vec_access_dec (st pmpaddr_n) 1) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 1 v))
      r_pmpaddr1 set_pmpaddr1 okwA1 mA1_hR mA1_hW mA1_hWx m340_hTbl (Ox"3B1") (fun (_: sstate) (v: mword 32) => v)
      mA1_hRead mA1_hWrite mA1_check mA1_ext mA1_wcb mA1_rcb mA1_n344 mA1_n144
      945 Spec.CSR.PMPAddr1 mA1_lookup mA1_hGet mA1_hSet mA1_perm op imm rd st s Hr Hc Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 1 st _ ltac:(lia) (rel_P_of_A st _ Hc)))).
  Qed.

  (** [pmpaddr2] : écriture sous « entrée non verrouillée » et [uint v < 2^30] *)
  Lemma ef_getCSRField_PA2 (s: MPrivMachine) : exec_free (getCSRField PMPAddr2) s = ONormal (r_pmpaddr2 s.(mpcsrs)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma ef_setCSRField_PA2 (v: Z) (s: MPrivMachine) :
    exec_free (setCSRField PMPAddr2 v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_pmpaddr2 s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Definition okwA2 (st: sstate) (v: mword 32) : Prop := uint v < 2 ^ 30 /\ lockfree 2 st.

  Lemma mA2_hW (st: sstate) cs (v: mword 32) : csr_rel csr_tblA st cs -> okwA2 st v ->
    csr_rel csr_tblA (supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 2 v)) (set_pmpaddr2 cs (uint v)).
  Proof.
    intros H Hok e He.
    destruct He as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]]].
    all: cbn -[apc vec_update_dec].
    all: try (try rewrite supd_other by discriminate; first [ exact (H e_mscratch ltac:(in_list)) | exact (H e_mtval ltac:(in_list))
         | exact (H e_mepc ltac:(in_list)) | exact (H e_mcause ltac:(in_list))
         | exact (H (e_pcfg 0) ltac:(in_list)) | exact (H (e_pcfg 1) ltac:(in_list)) | exact (H (e_pcfg 2) ltac:(in_list)) | exact (H (e_pcfg 3) ltac:(in_list))
         | exact (H e_plegal ltac:(in_list)) | exact (H e_pl4 ltac:(in_list)) | exact (H e_prange ltac:(in_list)) ]).
    all: try (rewrite supd_same, vec_access_update_dec by (cbn; lia);
              cbn [Z.eqb Z.of_nat Pos.of_succ_nat Pos.eqb]; first [ reflexivity | exact (H (e_paddr 0) ltac:(in_list)) | exact (H (e_paddr 1) ltac:(in_list))
                | exact (H (e_paddr 2) ltac:(in_list)) | exact (H (e_paddr 3) ltac:(in_list)) ]).
  Qed.

  Lemma mA2_hWx (st: sstate) (v: mword 32) :
    (forall i, 1 <= i < 32 -> supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 2 v) (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i)))
    /\ supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 2 v) PC = st PC.
  Proof. split; [intros i Hi|]; apply supd_other; discriminate. Qed.

  Lemma mA2_hRead (st: sstate) : run (read_CSR (Ox"3B2")) st = Some ((fun st : sstate => vec_access_dec (st pmpaddr_n) 2) st, st).
  Proof. rewrite mA2_read. apply run_pmpReadAddrReg. Qed.

  Lemma mA2_hWrite (st: sstate) (v: mword 32) : okwA2 st v ->
    run (write_CSR (Ox"3B2") v) st = Some (Ok ((fun (_: sstate) (v: mword 32) => v) st v),
      (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 2 v)) st v).
  Proof.
    intros [Hv [HL1 HL2]]. rewrite mA2_write, run_bind0, (run_pmpWriteAddrReg 2 v st ltac:(lia) Hv HL1 HL2).
    rewrite run_bind, run_pmpReadAddrReg, supd_same, vec_access_update_dec by (cbn; lia).
    cbn [Z.eqb Pos.eqb]. cbv iota beta. rewrite run_ret. reflexivity.
  Qed.

  Lemma mA2_hR (st: sstate) cs : csr_rel csr_tblA st cs -> uint ((fun st : sstate => vec_access_dec (st pmpaddr_n) 2) st) = r_pmpaddr2 cs.
  Proof. intros H. exact (H (e_paddr 2) ltac:(in_list)). Qed.

  Lemma mA2_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.PMPAddr2) s = ONormal (r_pmpaddr2 s.(mpcsrs)) s.
  Proof. exact (ef_getCSRField_PA2 s). Qed.

  Lemma mA2_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.PMPAddr2 v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_pmpaddr2 s.(mpcsrs) v) s.(mpmode)).
  Proof. exact (ef_setCSRField_PA2 v s). Qed.

  Theorem equiv_CSR_3B2_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 2) (sget st (ridx rs1))) < 2 ^ 30) ->
    exists st' s', run (execute_CSRReg (Ox"3B2") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 946))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm Hlt.
    exact (equiv_CSR_reg csr_tblA (fun st : sstate => vec_access_dec (st pmpaddr_n) 2) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 2 v))
      r_pmpaddr2 set_pmpaddr2 okwA2 mA2_hR mA2_hW mA2_hWx m340_hTbl (Ox"3B2") (fun (_: sstate) (v: mword 32) => v)
      mA2_hRead mA2_hWrite mA2_check mA2_ext mA2_wcb mA2_rcb mA2_n344 mA2_n144
      946 Spec.CSR.PMPAddr2 mA2_lookup mA2_hGet mA2_hSet mA2_perm op rs1 rd st s Hr Hc Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 2 st _ ltac:(lia) (rel_P_of_A st _ Hc)))).
  Qed.

  Theorem equiv_CSR_3B2_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 2) (zero_extend' 32 imm)) < 2 ^ 30) ->
    exists st' s', run (execute_CSRImm (Ox"3B2") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 946))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm Hlt.
    exact (equiv_CSR_imm csr_tblA (fun st : sstate => vec_access_dec (st pmpaddr_n) 2) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 2 v))
      r_pmpaddr2 set_pmpaddr2 okwA2 mA2_hR mA2_hW mA2_hWx m340_hTbl (Ox"3B2") (fun (_: sstate) (v: mword 32) => v)
      mA2_hRead mA2_hWrite mA2_check mA2_ext mA2_wcb mA2_rcb mA2_n344 mA2_n144
      946 Spec.CSR.PMPAddr2 mA2_lookup mA2_hGet mA2_hSet mA2_perm op imm rd st s Hr Hc Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 2 st _ ltac:(lia) (rel_P_of_A st _ Hc)))).
  Qed.

  (** [pmpaddr3] : écriture sous « entrée non verrouillée » et [uint v < 2^30] *)
  Lemma ef_getCSRField_PA3 (s: MPrivMachine) : exec_free (getCSRField PMPAddr3) s = ONormal (r_pmpaddr3 s.(mpcsrs)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma ef_setCSRField_PA3 (v: Z) (s: MPrivMachine) :
    exec_free (setCSRField PMPAddr3 v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_pmpaddr3 s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Definition okwA3 (st: sstate) (v: mword 32) : Prop := uint v < 2 ^ 30 /\ lockfree 3 st.

  Lemma mA3_hW (st: sstate) cs (v: mword 32) : csr_rel csr_tblA st cs -> okwA3 st v ->
    csr_rel csr_tblA (supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 3 v)) (set_pmpaddr3 cs (uint v)).
  Proof.
    intros H Hok e He.
    destruct He as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]]].
    all: cbn -[apc vec_update_dec].
    all: try (try rewrite supd_other by discriminate; first [ exact (H e_mscratch ltac:(in_list)) | exact (H e_mtval ltac:(in_list))
         | exact (H e_mepc ltac:(in_list)) | exact (H e_mcause ltac:(in_list))
         | exact (H (e_pcfg 0) ltac:(in_list)) | exact (H (e_pcfg 1) ltac:(in_list)) | exact (H (e_pcfg 2) ltac:(in_list)) | exact (H (e_pcfg 3) ltac:(in_list))
         | exact (H e_plegal ltac:(in_list)) | exact (H e_pl4 ltac:(in_list)) | exact (H e_prange ltac:(in_list)) ]).
    all: try (rewrite supd_same, vec_access_update_dec by (cbn; lia);
              cbn [Z.eqb Z.of_nat Pos.of_succ_nat Pos.eqb]; first [ reflexivity | exact (H (e_paddr 0) ltac:(in_list)) | exact (H (e_paddr 1) ltac:(in_list))
                | exact (H (e_paddr 2) ltac:(in_list)) | exact (H (e_paddr 3) ltac:(in_list)) ]).
  Qed.

  Lemma mA3_hWx (st: sstate) (v: mword 32) :
    (forall i, 1 <= i < 32 -> supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 3 v) (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i)))
    /\ supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 3 v) PC = st PC.
  Proof. split; [intros i Hi|]; apply supd_other; discriminate. Qed.

  Lemma mA3_hRead (st: sstate) : run (read_CSR (Ox"3B3")) st = Some ((fun st : sstate => vec_access_dec (st pmpaddr_n) 3) st, st).
  Proof. rewrite mA3_read. apply run_pmpReadAddrReg. Qed.

  Lemma mA3_hWrite (st: sstate) (v: mword 32) : okwA3 st v ->
    run (write_CSR (Ox"3B3") v) st = Some (Ok ((fun (_: sstate) (v: mword 32) => v) st v),
      (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 3 v)) st v).
  Proof.
    intros [Hv [HL1 HL2]]. rewrite mA3_write, run_bind0, (run_pmpWriteAddrReg 3 v st ltac:(lia) Hv HL1 HL2).
    rewrite run_bind, run_pmpReadAddrReg, supd_same, vec_access_update_dec by (cbn; lia).
    cbn [Z.eqb Pos.eqb]. cbv iota beta. rewrite run_ret. reflexivity.
  Qed.

  Lemma mA3_hR (st: sstate) cs : csr_rel csr_tblA st cs -> uint ((fun st : sstate => vec_access_dec (st pmpaddr_n) 3) st) = r_pmpaddr3 cs.
  Proof. intros H. exact (H (e_paddr 3) ltac:(in_list)). Qed.

  Lemma mA3_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.PMPAddr3) s = ONormal (r_pmpaddr3 s.(mpcsrs)) s.
  Proof. exact (ef_getCSRField_PA3 s). Qed.

  Lemma mA3_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.PMPAddr3 v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_pmpaddr3 s.(mpcsrs) v) s.(mpmode)).
  Proof. exact (ef_setCSRField_PA3 v s). Qed.

  Theorem equiv_CSR_3B3_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 3) (sget st (ridx rs1))) < 2 ^ 30) ->
    exists st' s', run (execute_CSRReg (Ox"3B3") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 947))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm Hlt.
    exact (equiv_CSR_reg csr_tblA (fun st : sstate => vec_access_dec (st pmpaddr_n) 3) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 3 v))
      r_pmpaddr3 set_pmpaddr3 okwA3 mA3_hR mA3_hW mA3_hWx m340_hTbl (Ox"3B3") (fun (_: sstate) (v: mword 32) => v)
      mA3_hRead mA3_hWrite mA3_check mA3_ext mA3_wcb mA3_rcb mA3_n344 mA3_n144
      947 Spec.CSR.PMPAddr3 mA3_lookup mA3_hGet mA3_hSet mA3_perm op rs1 rd st s Hr Hc Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 3 st _ ltac:(lia) (rel_P_of_A st _ Hc)))).
  Qed.

  Theorem equiv_CSR_3B3_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 3) (zero_extend' 32 imm)) < 2 ^ 30) ->
    exists st' s', run (execute_CSRImm (Ox"3B3") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 947))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm Hlt.
    exact (equiv_CSR_imm csr_tblA (fun st : sstate => vec_access_dec (st pmpaddr_n) 3) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 3 v))
      r_pmpaddr3 set_pmpaddr3 okwA3 mA3_hR mA3_hW mA3_hWx m340_hTbl (Ox"3B3") (fun (_: sstate) (v: mword 32) => v)
      mA3_hRead mA3_hWrite mA3_check mA3_ext mA3_wcb mA3_rcb mA3_n344 mA3_n144
      947 Spec.CSR.PMPAddr3 mA3_lookup mA3_hGet mA3_hSet mA3_perm op imm rd st s Hr Hc Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 3 st _ ltac:(lia) (rel_P_of_A st _ Hc)))).
  Qed.
End Inst.
