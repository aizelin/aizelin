(** * Conservation de [InvM] par les Zicsr sur mhpmcounter, mhpmcounterh et mhpmevent (fichier engendré)

    Numéros 0xB03..0xB1F (mhpmcounter3..31), 0xB83..0xB9F (mhpmcounterh3..31) et 0x323..0x33F (mhpmevent3..31) : 87 CSR.
    Sail : [sys_writable_hpm_counters] est nul, donc [write_mhpmcounter] et [write_mhpmevent] ne changent aucun registre ; la lecture rend le champ du
    vecteur de registres [mhpmcounter] ou [mhpmevent] (que [InvM] ne protège pas) et l'écriture rend [Ok] de la valeur relue.  La spécification lit 0 et
    ignore l'écriture.  Instances [InvM_CSR_<hex>_{reg,imm}] du théorème général [SailInvCnt.InvM_cnt_reg] / [InvM_cnt_imm].
    Fichier engendré par [scripts/sail-gen-inv-hpm.py].

    Axiomes : ceux de [SailInvCnt]. *)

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
  Aizelin.Sail.SailBytes Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec
  Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrInst Aizelin.Sail.SailDecode Aizelin.Sail.SailMret Aizelin.Sail.SailFrame Aizelin.Sail.SailInv
  Aizelin.Sail.SailMretBits Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailInvTbl Aizelin.Sail.SailInvMisa Aizelin.Sail.SailInvNop Aizelin.Sail.SailInvCnt.
Import Defs.
Local Open Scope Z_scope.

Definition mB03_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 3) 31 0.

(** CSR 0xB03 : mhpmcounter3 bits 31..0 *)
Lemma mB03_read : read_CSR (Ox"B03") = (hpmidx_from_bits (('b"00011") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB03_hRead (st: sstate) : run (read_CSR (Ox"B03")) st = Some (mB03_rdv st, st).
Proof. rewrite mB03_read. reflexivity. Qed.
Lemma mB03_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B03") v) st = Some (Ok (mB03_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB03_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B03") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB03_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B03") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB03_lookup : Spec.CSR.lookupCSR 2819 = Spec.CSR.MHPMCounter3.
Proof. vm_compute. reflexivity. Qed.
Lemma mB03_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2819 8 10)))
    (andb (Z.eqb (bitSlice 2819 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2819)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB03_n344 : eq_vec (Ox"B03" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB03_n144 : eq_vec (Ox"B03" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB03_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B03") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB03_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B03") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB03.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB03_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter3) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB03_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter3 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B03_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B03") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2819))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B03") 2819 Spec.CSR.MHPMCounter3 mB03_rdv (fun (st: sstate) (_: mword 32) => mB03_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB03_hRead mB03_hWrite mB03_check mB03_ext mB03_wcb mB03_rcb mB03_n344 mB03_n144 mB03_lookup mB03_hGet mB03_hSet mB03_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B03_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B03") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2819))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B03") 2819 Spec.CSR.MHPMCounter3 mB03_rdv (fun (st: sstate) (_: mword 32) => mB03_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB03_hRead mB03_hWrite mB03_check mB03_ext mB03_wcb mB03_rcb mB03_n344 mB03_n144 mB03_lookup mB03_hGet mB03_hSet mB03_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB03.


Definition mB83_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 3) 63 32.

(** CSR 0xB83 : mhpmcounter3 bits 63..32 (mhpmcounterh3) *)
Lemma mB83_read : read_CSR (Ox"B83") = (hpmidx_from_bits (('b"00011") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB83_hRead (st: sstate) : run (read_CSR (Ox"B83")) st = Some (mB83_rdv st, st).
Proof. rewrite mB83_read. reflexivity. Qed.
Lemma mB83_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B83") v) st = Some (Ok (mB83_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB83_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B83") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB83_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B83") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB83_lookup : Spec.CSR.lookupCSR 2947 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB83_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2947 8 10)))
    (andb (Z.eqb (bitSlice 2947 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2947)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB83_n344 : eq_vec (Ox"B83" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB83_n144 : eq_vec (Ox"B83" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB83_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B83") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB83_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B83") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB83.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB83_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB83_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B83_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B83") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2947))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B83") 2947 Spec.CSR.InvalidCSR mB83_rdv (fun (st: sstate) (_: mword 32) => mB83_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB83_hRead mB83_hWrite mB83_check mB83_ext mB83_wcb mB83_rcb mB83_n344 mB83_n144 mB83_lookup mB83_hGet mB83_hSet mB83_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B83_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B83") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2947))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B83") 2947 Spec.CSR.InvalidCSR mB83_rdv (fun (st: sstate) (_: mword 32) => mB83_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB83_hRead mB83_hWrite mB83_check mB83_ext mB83_wcb mB83_rcb mB83_n344 mB83_n144 mB83_lookup mB83_hGet mB83_hSet mB83_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB83.


Definition m323_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 3) 31 0.

(** CSR 0x323 : mhpmevent3 bits 31..0 *)
Lemma m323_read : read_CSR (Ox"323") = (hpmidx_from_bits (('b"00011") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m323_hRead (st: sstate) : run (read_CSR (Ox"323")) st = Some (m323_rdv st, st).
Proof. rewrite m323_read. reflexivity. Qed.
Lemma m323_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"323") v) st = Some (Ok (m323_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m323_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"323") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m323_ext (acc: CSRAccessType) : ext_check_CSR (Ox"323") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m323_lookup : Spec.CSR.lookupCSR 803 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m323_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 803 8 10)))
    (andb (Z.eqb (bitSlice 803 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 803)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m323_n344 : eq_vec (Ox"323" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m323_n144 : eq_vec (Ox"323" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m323_wcb (st: sstate) v : run (csr_id_write_callback (Ox"323") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m323_rcb (st: sstate) v : run (csr_id_read_callback (Ox"323") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I323.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m323_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m323_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_323_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"323") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 803))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"323") 803 Spec.CSR.InvalidCSR m323_rdv (fun (st: sstate) (_: mword 32) => m323_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m323_hRead m323_hWrite m323_check m323_ext m323_wcb m323_rcb m323_n344 m323_n144 m323_lookup m323_hGet m323_hSet m323_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_323_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"323") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 803))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"323") 803 Spec.CSR.InvalidCSR m323_rdv (fun (st: sstate) (_: mword 32) => m323_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m323_hRead m323_hWrite m323_check m323_ext m323_wcb m323_rcb m323_n344 m323_n144 m323_lookup m323_hGet m323_hSet m323_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I323.


Definition mB04_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 4) 31 0.

(** CSR 0xB04 : mhpmcounter4 bits 31..0 *)
Lemma mB04_read : read_CSR (Ox"B04") = (hpmidx_from_bits (('b"00100") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB04_hRead (st: sstate) : run (read_CSR (Ox"B04")) st = Some (mB04_rdv st, st).
Proof. rewrite mB04_read. reflexivity. Qed.
Lemma mB04_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B04") v) st = Some (Ok (mB04_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB04_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B04") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB04_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B04") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB04_lookup : Spec.CSR.lookupCSR 2820 = Spec.CSR.MHPMCounter4.
Proof. vm_compute. reflexivity. Qed.
Lemma mB04_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2820 8 10)))
    (andb (Z.eqb (bitSlice 2820 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2820)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB04_n344 : eq_vec (Ox"B04" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB04_n144 : eq_vec (Ox"B04" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB04_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B04") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB04_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B04") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB04.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB04_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter4) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB04_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter4 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B04_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B04") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2820))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B04") 2820 Spec.CSR.MHPMCounter4 mB04_rdv (fun (st: sstate) (_: mword 32) => mB04_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB04_hRead mB04_hWrite mB04_check mB04_ext mB04_wcb mB04_rcb mB04_n344 mB04_n144 mB04_lookup mB04_hGet mB04_hSet mB04_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B04_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B04") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2820))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B04") 2820 Spec.CSR.MHPMCounter4 mB04_rdv (fun (st: sstate) (_: mword 32) => mB04_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB04_hRead mB04_hWrite mB04_check mB04_ext mB04_wcb mB04_rcb mB04_n344 mB04_n144 mB04_lookup mB04_hGet mB04_hSet mB04_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB04.


Definition mB84_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 4) 63 32.

(** CSR 0xB84 : mhpmcounter4 bits 63..32 (mhpmcounterh4) *)
Lemma mB84_read : read_CSR (Ox"B84") = (hpmidx_from_bits (('b"00100") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB84_hRead (st: sstate) : run (read_CSR (Ox"B84")) st = Some (mB84_rdv st, st).
Proof. rewrite mB84_read. reflexivity. Qed.
Lemma mB84_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B84") v) st = Some (Ok (mB84_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB84_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B84") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB84_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B84") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB84_lookup : Spec.CSR.lookupCSR 2948 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB84_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2948 8 10)))
    (andb (Z.eqb (bitSlice 2948 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2948)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB84_n344 : eq_vec (Ox"B84" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB84_n144 : eq_vec (Ox"B84" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB84_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B84") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB84_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B84") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB84.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB84_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB84_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B84_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B84") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2948))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B84") 2948 Spec.CSR.InvalidCSR mB84_rdv (fun (st: sstate) (_: mword 32) => mB84_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB84_hRead mB84_hWrite mB84_check mB84_ext mB84_wcb mB84_rcb mB84_n344 mB84_n144 mB84_lookup mB84_hGet mB84_hSet mB84_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B84_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B84") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2948))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B84") 2948 Spec.CSR.InvalidCSR mB84_rdv (fun (st: sstate) (_: mword 32) => mB84_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB84_hRead mB84_hWrite mB84_check mB84_ext mB84_wcb mB84_rcb mB84_n344 mB84_n144 mB84_lookup mB84_hGet mB84_hSet mB84_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB84.


Definition m324_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 4) 31 0.

(** CSR 0x324 : mhpmevent4 bits 31..0 *)
Lemma m324_read : read_CSR (Ox"324") = (hpmidx_from_bits (('b"00100") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m324_hRead (st: sstate) : run (read_CSR (Ox"324")) st = Some (m324_rdv st, st).
Proof. rewrite m324_read. reflexivity. Qed.
Lemma m324_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"324") v) st = Some (Ok (m324_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m324_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"324") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m324_ext (acc: CSRAccessType) : ext_check_CSR (Ox"324") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m324_lookup : Spec.CSR.lookupCSR 804 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m324_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 804 8 10)))
    (andb (Z.eqb (bitSlice 804 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 804)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m324_n344 : eq_vec (Ox"324" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m324_n144 : eq_vec (Ox"324" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m324_wcb (st: sstate) v : run (csr_id_write_callback (Ox"324") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m324_rcb (st: sstate) v : run (csr_id_read_callback (Ox"324") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I324.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m324_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m324_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_324_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"324") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 804))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"324") 804 Spec.CSR.InvalidCSR m324_rdv (fun (st: sstate) (_: mword 32) => m324_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m324_hRead m324_hWrite m324_check m324_ext m324_wcb m324_rcb m324_n344 m324_n144 m324_lookup m324_hGet m324_hSet m324_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_324_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"324") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 804))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"324") 804 Spec.CSR.InvalidCSR m324_rdv (fun (st: sstate) (_: mword 32) => m324_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m324_hRead m324_hWrite m324_check m324_ext m324_wcb m324_rcb m324_n344 m324_n144 m324_lookup m324_hGet m324_hSet m324_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I324.


Definition mB05_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 5) 31 0.

(** CSR 0xB05 : mhpmcounter5 bits 31..0 *)
Lemma mB05_read : read_CSR (Ox"B05") = (hpmidx_from_bits (('b"00101") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB05_hRead (st: sstate) : run (read_CSR (Ox"B05")) st = Some (mB05_rdv st, st).
Proof. rewrite mB05_read. reflexivity. Qed.
Lemma mB05_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B05") v) st = Some (Ok (mB05_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB05_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B05") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB05_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B05") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB05_lookup : Spec.CSR.lookupCSR 2821 = Spec.CSR.MHPMCounter5.
Proof. vm_compute. reflexivity. Qed.
Lemma mB05_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2821 8 10)))
    (andb (Z.eqb (bitSlice 2821 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2821)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB05_n344 : eq_vec (Ox"B05" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB05_n144 : eq_vec (Ox"B05" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB05_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B05") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB05_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B05") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB05.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB05_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter5) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB05_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter5 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B05_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B05") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2821))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B05") 2821 Spec.CSR.MHPMCounter5 mB05_rdv (fun (st: sstate) (_: mword 32) => mB05_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB05_hRead mB05_hWrite mB05_check mB05_ext mB05_wcb mB05_rcb mB05_n344 mB05_n144 mB05_lookup mB05_hGet mB05_hSet mB05_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B05_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B05") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2821))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B05") 2821 Spec.CSR.MHPMCounter5 mB05_rdv (fun (st: sstate) (_: mword 32) => mB05_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB05_hRead mB05_hWrite mB05_check mB05_ext mB05_wcb mB05_rcb mB05_n344 mB05_n144 mB05_lookup mB05_hGet mB05_hSet mB05_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB05.


Definition mB85_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 5) 63 32.

(** CSR 0xB85 : mhpmcounter5 bits 63..32 (mhpmcounterh5) *)
Lemma mB85_read : read_CSR (Ox"B85") = (hpmidx_from_bits (('b"00101") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB85_hRead (st: sstate) : run (read_CSR (Ox"B85")) st = Some (mB85_rdv st, st).
Proof. rewrite mB85_read. reflexivity. Qed.
Lemma mB85_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B85") v) st = Some (Ok (mB85_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB85_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B85") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB85_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B85") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB85_lookup : Spec.CSR.lookupCSR 2949 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB85_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2949 8 10)))
    (andb (Z.eqb (bitSlice 2949 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2949)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB85_n344 : eq_vec (Ox"B85" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB85_n144 : eq_vec (Ox"B85" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB85_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B85") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB85_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B85") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB85.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB85_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB85_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B85_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B85") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2949))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B85") 2949 Spec.CSR.InvalidCSR mB85_rdv (fun (st: sstate) (_: mword 32) => mB85_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB85_hRead mB85_hWrite mB85_check mB85_ext mB85_wcb mB85_rcb mB85_n344 mB85_n144 mB85_lookup mB85_hGet mB85_hSet mB85_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B85_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B85") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2949))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B85") 2949 Spec.CSR.InvalidCSR mB85_rdv (fun (st: sstate) (_: mword 32) => mB85_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB85_hRead mB85_hWrite mB85_check mB85_ext mB85_wcb mB85_rcb mB85_n344 mB85_n144 mB85_lookup mB85_hGet mB85_hSet mB85_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB85.


Definition m325_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 5) 31 0.

(** CSR 0x325 : mhpmevent5 bits 31..0 *)
Lemma m325_read : read_CSR (Ox"325") = (hpmidx_from_bits (('b"00101") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m325_hRead (st: sstate) : run (read_CSR (Ox"325")) st = Some (m325_rdv st, st).
Proof. rewrite m325_read. reflexivity. Qed.
Lemma m325_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"325") v) st = Some (Ok (m325_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m325_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"325") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m325_ext (acc: CSRAccessType) : ext_check_CSR (Ox"325") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m325_lookup : Spec.CSR.lookupCSR 805 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m325_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 805 8 10)))
    (andb (Z.eqb (bitSlice 805 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 805)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m325_n344 : eq_vec (Ox"325" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m325_n144 : eq_vec (Ox"325" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m325_wcb (st: sstate) v : run (csr_id_write_callback (Ox"325") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m325_rcb (st: sstate) v : run (csr_id_read_callback (Ox"325") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I325.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m325_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m325_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_325_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"325") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 805))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"325") 805 Spec.CSR.InvalidCSR m325_rdv (fun (st: sstate) (_: mword 32) => m325_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m325_hRead m325_hWrite m325_check m325_ext m325_wcb m325_rcb m325_n344 m325_n144 m325_lookup m325_hGet m325_hSet m325_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_325_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"325") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 805))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"325") 805 Spec.CSR.InvalidCSR m325_rdv (fun (st: sstate) (_: mword 32) => m325_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m325_hRead m325_hWrite m325_check m325_ext m325_wcb m325_rcb m325_n344 m325_n144 m325_lookup m325_hGet m325_hSet m325_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I325.


Definition mB06_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 6) 31 0.

(** CSR 0xB06 : mhpmcounter6 bits 31..0 *)
Lemma mB06_read : read_CSR (Ox"B06") = (hpmidx_from_bits (('b"00110") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB06_hRead (st: sstate) : run (read_CSR (Ox"B06")) st = Some (mB06_rdv st, st).
Proof. rewrite mB06_read. reflexivity. Qed.
Lemma mB06_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B06") v) st = Some (Ok (mB06_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB06_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B06") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB06_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B06") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB06_lookup : Spec.CSR.lookupCSR 2822 = Spec.CSR.MHPMCounter6.
Proof. vm_compute. reflexivity. Qed.
Lemma mB06_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2822 8 10)))
    (andb (Z.eqb (bitSlice 2822 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2822)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB06_n344 : eq_vec (Ox"B06" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB06_n144 : eq_vec (Ox"B06" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB06_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B06") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB06_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B06") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB06.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB06_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter6) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB06_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter6 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B06_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B06") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2822))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B06") 2822 Spec.CSR.MHPMCounter6 mB06_rdv (fun (st: sstate) (_: mword 32) => mB06_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB06_hRead mB06_hWrite mB06_check mB06_ext mB06_wcb mB06_rcb mB06_n344 mB06_n144 mB06_lookup mB06_hGet mB06_hSet mB06_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B06_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B06") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2822))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B06") 2822 Spec.CSR.MHPMCounter6 mB06_rdv (fun (st: sstate) (_: mword 32) => mB06_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB06_hRead mB06_hWrite mB06_check mB06_ext mB06_wcb mB06_rcb mB06_n344 mB06_n144 mB06_lookup mB06_hGet mB06_hSet mB06_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB06.


Definition mB86_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 6) 63 32.

(** CSR 0xB86 : mhpmcounter6 bits 63..32 (mhpmcounterh6) *)
Lemma mB86_read : read_CSR (Ox"B86") = (hpmidx_from_bits (('b"00110") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB86_hRead (st: sstate) : run (read_CSR (Ox"B86")) st = Some (mB86_rdv st, st).
Proof. rewrite mB86_read. reflexivity. Qed.
Lemma mB86_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B86") v) st = Some (Ok (mB86_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB86_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B86") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB86_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B86") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB86_lookup : Spec.CSR.lookupCSR 2950 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB86_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2950 8 10)))
    (andb (Z.eqb (bitSlice 2950 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2950)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB86_n344 : eq_vec (Ox"B86" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB86_n144 : eq_vec (Ox"B86" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB86_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B86") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB86_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B86") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB86.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB86_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB86_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B86_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B86") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2950))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B86") 2950 Spec.CSR.InvalidCSR mB86_rdv (fun (st: sstate) (_: mword 32) => mB86_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB86_hRead mB86_hWrite mB86_check mB86_ext mB86_wcb mB86_rcb mB86_n344 mB86_n144 mB86_lookup mB86_hGet mB86_hSet mB86_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B86_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B86") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2950))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B86") 2950 Spec.CSR.InvalidCSR mB86_rdv (fun (st: sstate) (_: mword 32) => mB86_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB86_hRead mB86_hWrite mB86_check mB86_ext mB86_wcb mB86_rcb mB86_n344 mB86_n144 mB86_lookup mB86_hGet mB86_hSet mB86_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB86.


Definition m326_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 6) 31 0.

(** CSR 0x326 : mhpmevent6 bits 31..0 *)
Lemma m326_read : read_CSR (Ox"326") = (hpmidx_from_bits (('b"00110") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m326_hRead (st: sstate) : run (read_CSR (Ox"326")) st = Some (m326_rdv st, st).
Proof. rewrite m326_read. reflexivity. Qed.
Lemma m326_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"326") v) st = Some (Ok (m326_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m326_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"326") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m326_ext (acc: CSRAccessType) : ext_check_CSR (Ox"326") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m326_lookup : Spec.CSR.lookupCSR 806 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m326_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 806 8 10)))
    (andb (Z.eqb (bitSlice 806 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 806)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m326_n344 : eq_vec (Ox"326" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m326_n144 : eq_vec (Ox"326" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m326_wcb (st: sstate) v : run (csr_id_write_callback (Ox"326") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m326_rcb (st: sstate) v : run (csr_id_read_callback (Ox"326") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I326.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m326_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m326_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_326_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"326") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 806))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"326") 806 Spec.CSR.InvalidCSR m326_rdv (fun (st: sstate) (_: mword 32) => m326_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m326_hRead m326_hWrite m326_check m326_ext m326_wcb m326_rcb m326_n344 m326_n144 m326_lookup m326_hGet m326_hSet m326_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_326_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"326") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 806))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"326") 806 Spec.CSR.InvalidCSR m326_rdv (fun (st: sstate) (_: mword 32) => m326_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m326_hRead m326_hWrite m326_check m326_ext m326_wcb m326_rcb m326_n344 m326_n144 m326_lookup m326_hGet m326_hSet m326_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I326.


Definition mB07_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 7) 31 0.

(** CSR 0xB07 : mhpmcounter7 bits 31..0 *)
Lemma mB07_read : read_CSR (Ox"B07") = (hpmidx_from_bits (('b"00111") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB07_hRead (st: sstate) : run (read_CSR (Ox"B07")) st = Some (mB07_rdv st, st).
Proof. rewrite mB07_read. reflexivity. Qed.
Lemma mB07_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B07") v) st = Some (Ok (mB07_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB07_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B07") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB07_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B07") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB07_lookup : Spec.CSR.lookupCSR 2823 = Spec.CSR.MHPMCounter7.
Proof. vm_compute. reflexivity. Qed.
Lemma mB07_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2823 8 10)))
    (andb (Z.eqb (bitSlice 2823 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2823)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB07_n344 : eq_vec (Ox"B07" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB07_n144 : eq_vec (Ox"B07" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB07_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B07") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB07_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B07") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB07.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB07_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter7) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB07_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter7 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B07_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B07") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2823))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B07") 2823 Spec.CSR.MHPMCounter7 mB07_rdv (fun (st: sstate) (_: mword 32) => mB07_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB07_hRead mB07_hWrite mB07_check mB07_ext mB07_wcb mB07_rcb mB07_n344 mB07_n144 mB07_lookup mB07_hGet mB07_hSet mB07_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B07_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B07") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2823))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B07") 2823 Spec.CSR.MHPMCounter7 mB07_rdv (fun (st: sstate) (_: mword 32) => mB07_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB07_hRead mB07_hWrite mB07_check mB07_ext mB07_wcb mB07_rcb mB07_n344 mB07_n144 mB07_lookup mB07_hGet mB07_hSet mB07_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB07.


Definition mB87_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 7) 63 32.

(** CSR 0xB87 : mhpmcounter7 bits 63..32 (mhpmcounterh7) *)
Lemma mB87_read : read_CSR (Ox"B87") = (hpmidx_from_bits (('b"00111") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB87_hRead (st: sstate) : run (read_CSR (Ox"B87")) st = Some (mB87_rdv st, st).
Proof. rewrite mB87_read. reflexivity. Qed.
Lemma mB87_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B87") v) st = Some (Ok (mB87_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB87_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B87") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB87_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B87") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB87_lookup : Spec.CSR.lookupCSR 2951 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB87_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2951 8 10)))
    (andb (Z.eqb (bitSlice 2951 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2951)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB87_n344 : eq_vec (Ox"B87" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB87_n144 : eq_vec (Ox"B87" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB87_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B87") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB87_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B87") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB87.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB87_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB87_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B87_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B87") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2951))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B87") 2951 Spec.CSR.InvalidCSR mB87_rdv (fun (st: sstate) (_: mword 32) => mB87_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB87_hRead mB87_hWrite mB87_check mB87_ext mB87_wcb mB87_rcb mB87_n344 mB87_n144 mB87_lookup mB87_hGet mB87_hSet mB87_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B87_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B87") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2951))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B87") 2951 Spec.CSR.InvalidCSR mB87_rdv (fun (st: sstate) (_: mword 32) => mB87_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB87_hRead mB87_hWrite mB87_check mB87_ext mB87_wcb mB87_rcb mB87_n344 mB87_n144 mB87_lookup mB87_hGet mB87_hSet mB87_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB87.


Definition m327_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 7) 31 0.

(** CSR 0x327 : mhpmevent7 bits 31..0 *)
Lemma m327_read : read_CSR (Ox"327") = (hpmidx_from_bits (('b"00111") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m327_hRead (st: sstate) : run (read_CSR (Ox"327")) st = Some (m327_rdv st, st).
Proof. rewrite m327_read. reflexivity. Qed.
Lemma m327_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"327") v) st = Some (Ok (m327_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m327_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"327") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m327_ext (acc: CSRAccessType) : ext_check_CSR (Ox"327") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m327_lookup : Spec.CSR.lookupCSR 807 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m327_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 807 8 10)))
    (andb (Z.eqb (bitSlice 807 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 807)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m327_n344 : eq_vec (Ox"327" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m327_n144 : eq_vec (Ox"327" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m327_wcb (st: sstate) v : run (csr_id_write_callback (Ox"327") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m327_rcb (st: sstate) v : run (csr_id_read_callback (Ox"327") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I327.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m327_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m327_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_327_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"327") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 807))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"327") 807 Spec.CSR.InvalidCSR m327_rdv (fun (st: sstate) (_: mword 32) => m327_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m327_hRead m327_hWrite m327_check m327_ext m327_wcb m327_rcb m327_n344 m327_n144 m327_lookup m327_hGet m327_hSet m327_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_327_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"327") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 807))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"327") 807 Spec.CSR.InvalidCSR m327_rdv (fun (st: sstate) (_: mword 32) => m327_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m327_hRead m327_hWrite m327_check m327_ext m327_wcb m327_rcb m327_n344 m327_n144 m327_lookup m327_hGet m327_hSet m327_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I327.


Definition mB08_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 8) 31 0.

(** CSR 0xB08 : mhpmcounter8 bits 31..0 *)
Lemma mB08_read : read_CSR (Ox"B08") = (hpmidx_from_bits (('b"01000") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB08_hRead (st: sstate) : run (read_CSR (Ox"B08")) st = Some (mB08_rdv st, st).
Proof. rewrite mB08_read. reflexivity. Qed.
Lemma mB08_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B08") v) st = Some (Ok (mB08_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB08_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B08") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB08_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B08") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB08_lookup : Spec.CSR.lookupCSR 2824 = Spec.CSR.MHPMCounter8.
Proof. vm_compute. reflexivity. Qed.
Lemma mB08_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2824 8 10)))
    (andb (Z.eqb (bitSlice 2824 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2824)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB08_n344 : eq_vec (Ox"B08" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB08_n144 : eq_vec (Ox"B08" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB08_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B08") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB08_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B08") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB08.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB08_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter8) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB08_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter8 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B08_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B08") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2824))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B08") 2824 Spec.CSR.MHPMCounter8 mB08_rdv (fun (st: sstate) (_: mword 32) => mB08_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB08_hRead mB08_hWrite mB08_check mB08_ext mB08_wcb mB08_rcb mB08_n344 mB08_n144 mB08_lookup mB08_hGet mB08_hSet mB08_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B08_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B08") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2824))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B08") 2824 Spec.CSR.MHPMCounter8 mB08_rdv (fun (st: sstate) (_: mword 32) => mB08_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB08_hRead mB08_hWrite mB08_check mB08_ext mB08_wcb mB08_rcb mB08_n344 mB08_n144 mB08_lookup mB08_hGet mB08_hSet mB08_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB08.


Definition mB88_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 8) 63 32.

(** CSR 0xB88 : mhpmcounter8 bits 63..32 (mhpmcounterh8) *)
Lemma mB88_read : read_CSR (Ox"B88") = (hpmidx_from_bits (('b"01000") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB88_hRead (st: sstate) : run (read_CSR (Ox"B88")) st = Some (mB88_rdv st, st).
Proof. rewrite mB88_read. reflexivity. Qed.
Lemma mB88_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B88") v) st = Some (Ok (mB88_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB88_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B88") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB88_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B88") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB88_lookup : Spec.CSR.lookupCSR 2952 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB88_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2952 8 10)))
    (andb (Z.eqb (bitSlice 2952 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2952)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB88_n344 : eq_vec (Ox"B88" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB88_n144 : eq_vec (Ox"B88" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB88_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B88") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB88_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B88") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB88.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB88_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB88_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B88_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B88") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2952))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B88") 2952 Spec.CSR.InvalidCSR mB88_rdv (fun (st: sstate) (_: mword 32) => mB88_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB88_hRead mB88_hWrite mB88_check mB88_ext mB88_wcb mB88_rcb mB88_n344 mB88_n144 mB88_lookup mB88_hGet mB88_hSet mB88_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B88_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B88") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2952))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B88") 2952 Spec.CSR.InvalidCSR mB88_rdv (fun (st: sstate) (_: mword 32) => mB88_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB88_hRead mB88_hWrite mB88_check mB88_ext mB88_wcb mB88_rcb mB88_n344 mB88_n144 mB88_lookup mB88_hGet mB88_hSet mB88_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB88.


Definition m328_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 8) 31 0.

(** CSR 0x328 : mhpmevent8 bits 31..0 *)
Lemma m328_read : read_CSR (Ox"328") = (hpmidx_from_bits (('b"01000") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m328_hRead (st: sstate) : run (read_CSR (Ox"328")) st = Some (m328_rdv st, st).
Proof. rewrite m328_read. reflexivity. Qed.
Lemma m328_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"328") v) st = Some (Ok (m328_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m328_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"328") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m328_ext (acc: CSRAccessType) : ext_check_CSR (Ox"328") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m328_lookup : Spec.CSR.lookupCSR 808 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m328_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 808 8 10)))
    (andb (Z.eqb (bitSlice 808 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 808)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m328_n344 : eq_vec (Ox"328" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m328_n144 : eq_vec (Ox"328" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m328_wcb (st: sstate) v : run (csr_id_write_callback (Ox"328") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m328_rcb (st: sstate) v : run (csr_id_read_callback (Ox"328") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I328.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m328_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m328_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_328_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"328") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 808))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"328") 808 Spec.CSR.InvalidCSR m328_rdv (fun (st: sstate) (_: mword 32) => m328_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m328_hRead m328_hWrite m328_check m328_ext m328_wcb m328_rcb m328_n344 m328_n144 m328_lookup m328_hGet m328_hSet m328_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_328_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"328") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 808))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"328") 808 Spec.CSR.InvalidCSR m328_rdv (fun (st: sstate) (_: mword 32) => m328_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m328_hRead m328_hWrite m328_check m328_ext m328_wcb m328_rcb m328_n344 m328_n144 m328_lookup m328_hGet m328_hSet m328_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I328.


Definition mB09_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 9) 31 0.

(** CSR 0xB09 : mhpmcounter9 bits 31..0 *)
Lemma mB09_read : read_CSR (Ox"B09") = (hpmidx_from_bits (('b"01001") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB09_hRead (st: sstate) : run (read_CSR (Ox"B09")) st = Some (mB09_rdv st, st).
Proof. rewrite mB09_read. reflexivity. Qed.
Lemma mB09_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B09") v) st = Some (Ok (mB09_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB09_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B09") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB09_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B09") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB09_lookup : Spec.CSR.lookupCSR 2825 = Spec.CSR.MHPMCounter9.
Proof. vm_compute. reflexivity. Qed.
Lemma mB09_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2825 8 10)))
    (andb (Z.eqb (bitSlice 2825 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2825)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB09_n344 : eq_vec (Ox"B09" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB09_n144 : eq_vec (Ox"B09" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB09_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B09") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB09_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B09") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB09.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB09_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter9) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB09_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter9 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B09_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B09") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2825))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B09") 2825 Spec.CSR.MHPMCounter9 mB09_rdv (fun (st: sstate) (_: mword 32) => mB09_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB09_hRead mB09_hWrite mB09_check mB09_ext mB09_wcb mB09_rcb mB09_n344 mB09_n144 mB09_lookup mB09_hGet mB09_hSet mB09_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B09_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B09") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2825))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B09") 2825 Spec.CSR.MHPMCounter9 mB09_rdv (fun (st: sstate) (_: mword 32) => mB09_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB09_hRead mB09_hWrite mB09_check mB09_ext mB09_wcb mB09_rcb mB09_n344 mB09_n144 mB09_lookup mB09_hGet mB09_hSet mB09_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB09.


Definition mB89_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 9) 63 32.

(** CSR 0xB89 : mhpmcounter9 bits 63..32 (mhpmcounterh9) *)
Lemma mB89_read : read_CSR (Ox"B89") = (hpmidx_from_bits (('b"01001") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB89_hRead (st: sstate) : run (read_CSR (Ox"B89")) st = Some (mB89_rdv st, st).
Proof. rewrite mB89_read. reflexivity. Qed.
Lemma mB89_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B89") v) st = Some (Ok (mB89_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB89_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B89") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB89_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B89") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB89_lookup : Spec.CSR.lookupCSR 2953 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB89_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2953 8 10)))
    (andb (Z.eqb (bitSlice 2953 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2953)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB89_n344 : eq_vec (Ox"B89" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB89_n144 : eq_vec (Ox"B89" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB89_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B89") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB89_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B89") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB89.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB89_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB89_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B89_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B89") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2953))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B89") 2953 Spec.CSR.InvalidCSR mB89_rdv (fun (st: sstate) (_: mword 32) => mB89_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB89_hRead mB89_hWrite mB89_check mB89_ext mB89_wcb mB89_rcb mB89_n344 mB89_n144 mB89_lookup mB89_hGet mB89_hSet mB89_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B89_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B89") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2953))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B89") 2953 Spec.CSR.InvalidCSR mB89_rdv (fun (st: sstate) (_: mword 32) => mB89_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB89_hRead mB89_hWrite mB89_check mB89_ext mB89_wcb mB89_rcb mB89_n344 mB89_n144 mB89_lookup mB89_hGet mB89_hSet mB89_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB89.


Definition m329_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 9) 31 0.

(** CSR 0x329 : mhpmevent9 bits 31..0 *)
Lemma m329_read : read_CSR (Ox"329") = (hpmidx_from_bits (('b"01001") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m329_hRead (st: sstate) : run (read_CSR (Ox"329")) st = Some (m329_rdv st, st).
Proof. rewrite m329_read. reflexivity. Qed.
Lemma m329_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"329") v) st = Some (Ok (m329_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m329_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"329") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m329_ext (acc: CSRAccessType) : ext_check_CSR (Ox"329") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m329_lookup : Spec.CSR.lookupCSR 809 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m329_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 809 8 10)))
    (andb (Z.eqb (bitSlice 809 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 809)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m329_n344 : eq_vec (Ox"329" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m329_n144 : eq_vec (Ox"329" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m329_wcb (st: sstate) v : run (csr_id_write_callback (Ox"329") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m329_rcb (st: sstate) v : run (csr_id_read_callback (Ox"329") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I329.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m329_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m329_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_329_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"329") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 809))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"329") 809 Spec.CSR.InvalidCSR m329_rdv (fun (st: sstate) (_: mword 32) => m329_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m329_hRead m329_hWrite m329_check m329_ext m329_wcb m329_rcb m329_n344 m329_n144 m329_lookup m329_hGet m329_hSet m329_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_329_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"329") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 809))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"329") 809 Spec.CSR.InvalidCSR m329_rdv (fun (st: sstate) (_: mword 32) => m329_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m329_hRead m329_hWrite m329_check m329_ext m329_wcb m329_rcb m329_n344 m329_n144 m329_lookup m329_hGet m329_hSet m329_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I329.


Definition mB0A_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 10) 31 0.

(** CSR 0xB0A : mhpmcounter10 bits 31..0 *)
Lemma mB0A_read : read_CSR (Ox"B0A") = (hpmidx_from_bits (('b"01010") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB0A_hRead (st: sstate) : run (read_CSR (Ox"B0A")) st = Some (mB0A_rdv st, st).
Proof. rewrite mB0A_read. reflexivity. Qed.
Lemma mB0A_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B0A") v) st = Some (Ok (mB0A_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB0A_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B0A") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB0A_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B0A") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB0A_lookup : Spec.CSR.lookupCSR 2826 = Spec.CSR.MHPMCounter10.
Proof. vm_compute. reflexivity. Qed.
Lemma mB0A_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2826 8 10)))
    (andb (Z.eqb (bitSlice 2826 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2826)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB0A_n344 : eq_vec (Ox"B0A" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB0A_n144 : eq_vec (Ox"B0A" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB0A_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B0A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB0A_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B0A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB0A.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB0A_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter10) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB0A_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter10 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B0A_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B0A") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2826))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B0A") 2826 Spec.CSR.MHPMCounter10 mB0A_rdv (fun (st: sstate) (_: mword 32) => mB0A_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB0A_hRead mB0A_hWrite mB0A_check mB0A_ext mB0A_wcb mB0A_rcb mB0A_n344 mB0A_n144 mB0A_lookup mB0A_hGet mB0A_hSet mB0A_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B0A_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B0A") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2826))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B0A") 2826 Spec.CSR.MHPMCounter10 mB0A_rdv (fun (st: sstate) (_: mword 32) => mB0A_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB0A_hRead mB0A_hWrite mB0A_check mB0A_ext mB0A_wcb mB0A_rcb mB0A_n344 mB0A_n144 mB0A_lookup mB0A_hGet mB0A_hSet mB0A_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB0A.


Definition mB8A_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 10) 63 32.

(** CSR 0xB8A : mhpmcounter10 bits 63..32 (mhpmcounterh10) *)
Lemma mB8A_read : read_CSR (Ox"B8A") = (hpmidx_from_bits (('b"01010") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB8A_hRead (st: sstate) : run (read_CSR (Ox"B8A")) st = Some (mB8A_rdv st, st).
Proof. rewrite mB8A_read. reflexivity. Qed.
Lemma mB8A_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B8A") v) st = Some (Ok (mB8A_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB8A_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B8A") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB8A_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B8A") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB8A_lookup : Spec.CSR.lookupCSR 2954 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB8A_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2954 8 10)))
    (andb (Z.eqb (bitSlice 2954 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2954)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB8A_n344 : eq_vec (Ox"B8A" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB8A_n144 : eq_vec (Ox"B8A" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB8A_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B8A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB8A_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B8A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB8A.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB8A_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB8A_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B8A_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B8A") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2954))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B8A") 2954 Spec.CSR.InvalidCSR mB8A_rdv (fun (st: sstate) (_: mword 32) => mB8A_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB8A_hRead mB8A_hWrite mB8A_check mB8A_ext mB8A_wcb mB8A_rcb mB8A_n344 mB8A_n144 mB8A_lookup mB8A_hGet mB8A_hSet mB8A_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B8A_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B8A") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2954))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B8A") 2954 Spec.CSR.InvalidCSR mB8A_rdv (fun (st: sstate) (_: mword 32) => mB8A_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB8A_hRead mB8A_hWrite mB8A_check mB8A_ext mB8A_wcb mB8A_rcb mB8A_n344 mB8A_n144 mB8A_lookup mB8A_hGet mB8A_hSet mB8A_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB8A.


Definition m32A_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 10) 31 0.

(** CSR 0x32A : mhpmevent10 bits 31..0 *)
Lemma m32A_read : read_CSR (Ox"32A") = (hpmidx_from_bits (('b"01010") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m32A_hRead (st: sstate) : run (read_CSR (Ox"32A")) st = Some (m32A_rdv st, st).
Proof. rewrite m32A_read. reflexivity. Qed.
Lemma m32A_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"32A") v) st = Some (Ok (m32A_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m32A_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"32A") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m32A_ext (acc: CSRAccessType) : ext_check_CSR (Ox"32A") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m32A_lookup : Spec.CSR.lookupCSR 810 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m32A_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 810 8 10)))
    (andb (Z.eqb (bitSlice 810 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 810)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m32A_n344 : eq_vec (Ox"32A" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m32A_n144 : eq_vec (Ox"32A" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m32A_wcb (st: sstate) v : run (csr_id_write_callback (Ox"32A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m32A_rcb (st: sstate) v : run (csr_id_read_callback (Ox"32A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I32A.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m32A_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m32A_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_32A_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"32A") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 810))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"32A") 810 Spec.CSR.InvalidCSR m32A_rdv (fun (st: sstate) (_: mword 32) => m32A_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m32A_hRead m32A_hWrite m32A_check m32A_ext m32A_wcb m32A_rcb m32A_n344 m32A_n144 m32A_lookup m32A_hGet m32A_hSet m32A_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_32A_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"32A") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 810))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"32A") 810 Spec.CSR.InvalidCSR m32A_rdv (fun (st: sstate) (_: mword 32) => m32A_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m32A_hRead m32A_hWrite m32A_check m32A_ext m32A_wcb m32A_rcb m32A_n344 m32A_n144 m32A_lookup m32A_hGet m32A_hSet m32A_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I32A.


Definition mB0B_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 11) 31 0.

(** CSR 0xB0B : mhpmcounter11 bits 31..0 *)
Lemma mB0B_read : read_CSR (Ox"B0B") = (hpmidx_from_bits (('b"01011") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB0B_hRead (st: sstate) : run (read_CSR (Ox"B0B")) st = Some (mB0B_rdv st, st).
Proof. rewrite mB0B_read. reflexivity. Qed.
Lemma mB0B_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B0B") v) st = Some (Ok (mB0B_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB0B_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B0B") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB0B_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B0B") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB0B_lookup : Spec.CSR.lookupCSR 2827 = Spec.CSR.MHPMCounter11.
Proof. vm_compute. reflexivity. Qed.
Lemma mB0B_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2827 8 10)))
    (andb (Z.eqb (bitSlice 2827 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2827)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB0B_n344 : eq_vec (Ox"B0B" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB0B_n144 : eq_vec (Ox"B0B" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB0B_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B0B") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB0B_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B0B") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB0B.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB0B_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter11) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB0B_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter11 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B0B_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B0B") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2827))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B0B") 2827 Spec.CSR.MHPMCounter11 mB0B_rdv (fun (st: sstate) (_: mword 32) => mB0B_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB0B_hRead mB0B_hWrite mB0B_check mB0B_ext mB0B_wcb mB0B_rcb mB0B_n344 mB0B_n144 mB0B_lookup mB0B_hGet mB0B_hSet mB0B_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B0B_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B0B") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2827))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B0B") 2827 Spec.CSR.MHPMCounter11 mB0B_rdv (fun (st: sstate) (_: mword 32) => mB0B_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB0B_hRead mB0B_hWrite mB0B_check mB0B_ext mB0B_wcb mB0B_rcb mB0B_n344 mB0B_n144 mB0B_lookup mB0B_hGet mB0B_hSet mB0B_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB0B.


Definition mB8B_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 11) 63 32.

(** CSR 0xB8B : mhpmcounter11 bits 63..32 (mhpmcounterh11) *)
Lemma mB8B_read : read_CSR (Ox"B8B") = (hpmidx_from_bits (('b"01011") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB8B_hRead (st: sstate) : run (read_CSR (Ox"B8B")) st = Some (mB8B_rdv st, st).
Proof. rewrite mB8B_read. reflexivity. Qed.
Lemma mB8B_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B8B") v) st = Some (Ok (mB8B_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB8B_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B8B") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB8B_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B8B") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB8B_lookup : Spec.CSR.lookupCSR 2955 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB8B_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2955 8 10)))
    (andb (Z.eqb (bitSlice 2955 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2955)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB8B_n344 : eq_vec (Ox"B8B" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB8B_n144 : eq_vec (Ox"B8B" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB8B_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B8B") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB8B_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B8B") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB8B.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB8B_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB8B_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B8B_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B8B") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2955))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B8B") 2955 Spec.CSR.InvalidCSR mB8B_rdv (fun (st: sstate) (_: mword 32) => mB8B_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB8B_hRead mB8B_hWrite mB8B_check mB8B_ext mB8B_wcb mB8B_rcb mB8B_n344 mB8B_n144 mB8B_lookup mB8B_hGet mB8B_hSet mB8B_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B8B_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B8B") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2955))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B8B") 2955 Spec.CSR.InvalidCSR mB8B_rdv (fun (st: sstate) (_: mword 32) => mB8B_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB8B_hRead mB8B_hWrite mB8B_check mB8B_ext mB8B_wcb mB8B_rcb mB8B_n344 mB8B_n144 mB8B_lookup mB8B_hGet mB8B_hSet mB8B_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB8B.


Definition m32B_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 11) 31 0.

(** CSR 0x32B : mhpmevent11 bits 31..0 *)
Lemma m32B_read : read_CSR (Ox"32B") = (hpmidx_from_bits (('b"01011") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m32B_hRead (st: sstate) : run (read_CSR (Ox"32B")) st = Some (m32B_rdv st, st).
Proof. rewrite m32B_read. reflexivity. Qed.
Lemma m32B_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"32B") v) st = Some (Ok (m32B_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m32B_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"32B") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m32B_ext (acc: CSRAccessType) : ext_check_CSR (Ox"32B") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m32B_lookup : Spec.CSR.lookupCSR 811 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m32B_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 811 8 10)))
    (andb (Z.eqb (bitSlice 811 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 811)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m32B_n344 : eq_vec (Ox"32B" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m32B_n144 : eq_vec (Ox"32B" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m32B_wcb (st: sstate) v : run (csr_id_write_callback (Ox"32B") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m32B_rcb (st: sstate) v : run (csr_id_read_callback (Ox"32B") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I32B.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m32B_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m32B_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_32B_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"32B") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 811))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"32B") 811 Spec.CSR.InvalidCSR m32B_rdv (fun (st: sstate) (_: mword 32) => m32B_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m32B_hRead m32B_hWrite m32B_check m32B_ext m32B_wcb m32B_rcb m32B_n344 m32B_n144 m32B_lookup m32B_hGet m32B_hSet m32B_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_32B_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"32B") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 811))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"32B") 811 Spec.CSR.InvalidCSR m32B_rdv (fun (st: sstate) (_: mword 32) => m32B_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m32B_hRead m32B_hWrite m32B_check m32B_ext m32B_wcb m32B_rcb m32B_n344 m32B_n144 m32B_lookup m32B_hGet m32B_hSet m32B_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I32B.


Definition mB0C_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 12) 31 0.

(** CSR 0xB0C : mhpmcounter12 bits 31..0 *)
Lemma mB0C_read : read_CSR (Ox"B0C") = (hpmidx_from_bits (('b"01100") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB0C_hRead (st: sstate) : run (read_CSR (Ox"B0C")) st = Some (mB0C_rdv st, st).
Proof. rewrite mB0C_read. reflexivity. Qed.
Lemma mB0C_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B0C") v) st = Some (Ok (mB0C_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB0C_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B0C") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB0C_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B0C") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB0C_lookup : Spec.CSR.lookupCSR 2828 = Spec.CSR.MHPMCounter12.
Proof. vm_compute. reflexivity. Qed.
Lemma mB0C_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2828 8 10)))
    (andb (Z.eqb (bitSlice 2828 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2828)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB0C_n344 : eq_vec (Ox"B0C" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB0C_n144 : eq_vec (Ox"B0C" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB0C_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B0C") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB0C_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B0C") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB0C.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB0C_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter12) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB0C_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter12 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B0C_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B0C") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2828))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B0C") 2828 Spec.CSR.MHPMCounter12 mB0C_rdv (fun (st: sstate) (_: mword 32) => mB0C_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB0C_hRead mB0C_hWrite mB0C_check mB0C_ext mB0C_wcb mB0C_rcb mB0C_n344 mB0C_n144 mB0C_lookup mB0C_hGet mB0C_hSet mB0C_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B0C_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B0C") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2828))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B0C") 2828 Spec.CSR.MHPMCounter12 mB0C_rdv (fun (st: sstate) (_: mword 32) => mB0C_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB0C_hRead mB0C_hWrite mB0C_check mB0C_ext mB0C_wcb mB0C_rcb mB0C_n344 mB0C_n144 mB0C_lookup mB0C_hGet mB0C_hSet mB0C_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB0C.


Definition mB8C_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 12) 63 32.

(** CSR 0xB8C : mhpmcounter12 bits 63..32 (mhpmcounterh12) *)
Lemma mB8C_read : read_CSR (Ox"B8C") = (hpmidx_from_bits (('b"01100") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB8C_hRead (st: sstate) : run (read_CSR (Ox"B8C")) st = Some (mB8C_rdv st, st).
Proof. rewrite mB8C_read. reflexivity. Qed.
Lemma mB8C_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B8C") v) st = Some (Ok (mB8C_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB8C_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B8C") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB8C_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B8C") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB8C_lookup : Spec.CSR.lookupCSR 2956 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB8C_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2956 8 10)))
    (andb (Z.eqb (bitSlice 2956 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2956)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB8C_n344 : eq_vec (Ox"B8C" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB8C_n144 : eq_vec (Ox"B8C" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB8C_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B8C") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB8C_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B8C") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB8C.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB8C_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB8C_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B8C_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B8C") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2956))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B8C") 2956 Spec.CSR.InvalidCSR mB8C_rdv (fun (st: sstate) (_: mword 32) => mB8C_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB8C_hRead mB8C_hWrite mB8C_check mB8C_ext mB8C_wcb mB8C_rcb mB8C_n344 mB8C_n144 mB8C_lookup mB8C_hGet mB8C_hSet mB8C_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B8C_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B8C") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2956))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B8C") 2956 Spec.CSR.InvalidCSR mB8C_rdv (fun (st: sstate) (_: mword 32) => mB8C_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB8C_hRead mB8C_hWrite mB8C_check mB8C_ext mB8C_wcb mB8C_rcb mB8C_n344 mB8C_n144 mB8C_lookup mB8C_hGet mB8C_hSet mB8C_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB8C.


Definition m32C_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 12) 31 0.

(** CSR 0x32C : mhpmevent12 bits 31..0 *)
Lemma m32C_read : read_CSR (Ox"32C") = (hpmidx_from_bits (('b"01100") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m32C_hRead (st: sstate) : run (read_CSR (Ox"32C")) st = Some (m32C_rdv st, st).
Proof. rewrite m32C_read. reflexivity. Qed.
Lemma m32C_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"32C") v) st = Some (Ok (m32C_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m32C_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"32C") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m32C_ext (acc: CSRAccessType) : ext_check_CSR (Ox"32C") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m32C_lookup : Spec.CSR.lookupCSR 812 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m32C_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 812 8 10)))
    (andb (Z.eqb (bitSlice 812 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 812)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m32C_n344 : eq_vec (Ox"32C" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m32C_n144 : eq_vec (Ox"32C" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m32C_wcb (st: sstate) v : run (csr_id_write_callback (Ox"32C") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m32C_rcb (st: sstate) v : run (csr_id_read_callback (Ox"32C") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I32C.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m32C_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m32C_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_32C_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"32C") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 812))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"32C") 812 Spec.CSR.InvalidCSR m32C_rdv (fun (st: sstate) (_: mword 32) => m32C_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m32C_hRead m32C_hWrite m32C_check m32C_ext m32C_wcb m32C_rcb m32C_n344 m32C_n144 m32C_lookup m32C_hGet m32C_hSet m32C_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_32C_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"32C") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 812))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"32C") 812 Spec.CSR.InvalidCSR m32C_rdv (fun (st: sstate) (_: mword 32) => m32C_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m32C_hRead m32C_hWrite m32C_check m32C_ext m32C_wcb m32C_rcb m32C_n344 m32C_n144 m32C_lookup m32C_hGet m32C_hSet m32C_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I32C.


Definition mB0D_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 13) 31 0.

(** CSR 0xB0D : mhpmcounter13 bits 31..0 *)
Lemma mB0D_read : read_CSR (Ox"B0D") = (hpmidx_from_bits (('b"01101") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB0D_hRead (st: sstate) : run (read_CSR (Ox"B0D")) st = Some (mB0D_rdv st, st).
Proof. rewrite mB0D_read. reflexivity. Qed.
Lemma mB0D_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B0D") v) st = Some (Ok (mB0D_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB0D_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B0D") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB0D_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B0D") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB0D_lookup : Spec.CSR.lookupCSR 2829 = Spec.CSR.MHPMCounter13.
Proof. vm_compute. reflexivity. Qed.
Lemma mB0D_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2829 8 10)))
    (andb (Z.eqb (bitSlice 2829 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2829)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB0D_n344 : eq_vec (Ox"B0D" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB0D_n144 : eq_vec (Ox"B0D" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB0D_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B0D") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB0D_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B0D") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB0D.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB0D_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter13) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB0D_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter13 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B0D_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B0D") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2829))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B0D") 2829 Spec.CSR.MHPMCounter13 mB0D_rdv (fun (st: sstate) (_: mword 32) => mB0D_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB0D_hRead mB0D_hWrite mB0D_check mB0D_ext mB0D_wcb mB0D_rcb mB0D_n344 mB0D_n144 mB0D_lookup mB0D_hGet mB0D_hSet mB0D_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B0D_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B0D") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2829))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B0D") 2829 Spec.CSR.MHPMCounter13 mB0D_rdv (fun (st: sstate) (_: mword 32) => mB0D_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB0D_hRead mB0D_hWrite mB0D_check mB0D_ext mB0D_wcb mB0D_rcb mB0D_n344 mB0D_n144 mB0D_lookup mB0D_hGet mB0D_hSet mB0D_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB0D.


Definition mB8D_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 13) 63 32.

(** CSR 0xB8D : mhpmcounter13 bits 63..32 (mhpmcounterh13) *)
Lemma mB8D_read : read_CSR (Ox"B8D") = (hpmidx_from_bits (('b"01101") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB8D_hRead (st: sstate) : run (read_CSR (Ox"B8D")) st = Some (mB8D_rdv st, st).
Proof. rewrite mB8D_read. reflexivity. Qed.
Lemma mB8D_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B8D") v) st = Some (Ok (mB8D_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB8D_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B8D") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB8D_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B8D") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB8D_lookup : Spec.CSR.lookupCSR 2957 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB8D_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2957 8 10)))
    (andb (Z.eqb (bitSlice 2957 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2957)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB8D_n344 : eq_vec (Ox"B8D" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB8D_n144 : eq_vec (Ox"B8D" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB8D_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B8D") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB8D_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B8D") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB8D.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB8D_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB8D_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B8D_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B8D") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2957))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B8D") 2957 Spec.CSR.InvalidCSR mB8D_rdv (fun (st: sstate) (_: mword 32) => mB8D_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB8D_hRead mB8D_hWrite mB8D_check mB8D_ext mB8D_wcb mB8D_rcb mB8D_n344 mB8D_n144 mB8D_lookup mB8D_hGet mB8D_hSet mB8D_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B8D_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B8D") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2957))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B8D") 2957 Spec.CSR.InvalidCSR mB8D_rdv (fun (st: sstate) (_: mword 32) => mB8D_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB8D_hRead mB8D_hWrite mB8D_check mB8D_ext mB8D_wcb mB8D_rcb mB8D_n344 mB8D_n144 mB8D_lookup mB8D_hGet mB8D_hSet mB8D_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB8D.


Definition m32D_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 13) 31 0.

(** CSR 0x32D : mhpmevent13 bits 31..0 *)
Lemma m32D_read : read_CSR (Ox"32D") = (hpmidx_from_bits (('b"01101") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m32D_hRead (st: sstate) : run (read_CSR (Ox"32D")) st = Some (m32D_rdv st, st).
Proof. rewrite m32D_read. reflexivity. Qed.
Lemma m32D_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"32D") v) st = Some (Ok (m32D_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m32D_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"32D") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m32D_ext (acc: CSRAccessType) : ext_check_CSR (Ox"32D") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m32D_lookup : Spec.CSR.lookupCSR 813 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m32D_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 813 8 10)))
    (andb (Z.eqb (bitSlice 813 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 813)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m32D_n344 : eq_vec (Ox"32D" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m32D_n144 : eq_vec (Ox"32D" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m32D_wcb (st: sstate) v : run (csr_id_write_callback (Ox"32D") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m32D_rcb (st: sstate) v : run (csr_id_read_callback (Ox"32D") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I32D.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m32D_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m32D_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_32D_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"32D") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 813))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"32D") 813 Spec.CSR.InvalidCSR m32D_rdv (fun (st: sstate) (_: mword 32) => m32D_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m32D_hRead m32D_hWrite m32D_check m32D_ext m32D_wcb m32D_rcb m32D_n344 m32D_n144 m32D_lookup m32D_hGet m32D_hSet m32D_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_32D_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"32D") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 813))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"32D") 813 Spec.CSR.InvalidCSR m32D_rdv (fun (st: sstate) (_: mword 32) => m32D_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m32D_hRead m32D_hWrite m32D_check m32D_ext m32D_wcb m32D_rcb m32D_n344 m32D_n144 m32D_lookup m32D_hGet m32D_hSet m32D_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I32D.


Definition mB0E_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 14) 31 0.

(** CSR 0xB0E : mhpmcounter14 bits 31..0 *)
Lemma mB0E_read : read_CSR (Ox"B0E") = (hpmidx_from_bits (('b"01110") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB0E_hRead (st: sstate) : run (read_CSR (Ox"B0E")) st = Some (mB0E_rdv st, st).
Proof. rewrite mB0E_read. reflexivity. Qed.
Lemma mB0E_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B0E") v) st = Some (Ok (mB0E_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB0E_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B0E") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB0E_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B0E") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB0E_lookup : Spec.CSR.lookupCSR 2830 = Spec.CSR.MHPMCounter14.
Proof. vm_compute. reflexivity. Qed.
Lemma mB0E_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2830 8 10)))
    (andb (Z.eqb (bitSlice 2830 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2830)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB0E_n344 : eq_vec (Ox"B0E" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB0E_n144 : eq_vec (Ox"B0E" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB0E_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B0E") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB0E_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B0E") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB0E.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB0E_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter14) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB0E_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter14 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B0E_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B0E") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2830))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B0E") 2830 Spec.CSR.MHPMCounter14 mB0E_rdv (fun (st: sstate) (_: mword 32) => mB0E_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB0E_hRead mB0E_hWrite mB0E_check mB0E_ext mB0E_wcb mB0E_rcb mB0E_n344 mB0E_n144 mB0E_lookup mB0E_hGet mB0E_hSet mB0E_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B0E_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B0E") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2830))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B0E") 2830 Spec.CSR.MHPMCounter14 mB0E_rdv (fun (st: sstate) (_: mword 32) => mB0E_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB0E_hRead mB0E_hWrite mB0E_check mB0E_ext mB0E_wcb mB0E_rcb mB0E_n344 mB0E_n144 mB0E_lookup mB0E_hGet mB0E_hSet mB0E_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB0E.


Definition mB8E_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 14) 63 32.

(** CSR 0xB8E : mhpmcounter14 bits 63..32 (mhpmcounterh14) *)
Lemma mB8E_read : read_CSR (Ox"B8E") = (hpmidx_from_bits (('b"01110") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB8E_hRead (st: sstate) : run (read_CSR (Ox"B8E")) st = Some (mB8E_rdv st, st).
Proof. rewrite mB8E_read. reflexivity. Qed.
Lemma mB8E_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B8E") v) st = Some (Ok (mB8E_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB8E_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B8E") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB8E_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B8E") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB8E_lookup : Spec.CSR.lookupCSR 2958 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB8E_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2958 8 10)))
    (andb (Z.eqb (bitSlice 2958 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2958)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB8E_n344 : eq_vec (Ox"B8E" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB8E_n144 : eq_vec (Ox"B8E" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB8E_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B8E") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB8E_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B8E") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB8E.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB8E_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB8E_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B8E_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B8E") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2958))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B8E") 2958 Spec.CSR.InvalidCSR mB8E_rdv (fun (st: sstate) (_: mword 32) => mB8E_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB8E_hRead mB8E_hWrite mB8E_check mB8E_ext mB8E_wcb mB8E_rcb mB8E_n344 mB8E_n144 mB8E_lookup mB8E_hGet mB8E_hSet mB8E_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B8E_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B8E") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2958))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B8E") 2958 Spec.CSR.InvalidCSR mB8E_rdv (fun (st: sstate) (_: mword 32) => mB8E_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB8E_hRead mB8E_hWrite mB8E_check mB8E_ext mB8E_wcb mB8E_rcb mB8E_n344 mB8E_n144 mB8E_lookup mB8E_hGet mB8E_hSet mB8E_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB8E.


Definition m32E_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 14) 31 0.

(** CSR 0x32E : mhpmevent14 bits 31..0 *)
Lemma m32E_read : read_CSR (Ox"32E") = (hpmidx_from_bits (('b"01110") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m32E_hRead (st: sstate) : run (read_CSR (Ox"32E")) st = Some (m32E_rdv st, st).
Proof. rewrite m32E_read. reflexivity. Qed.
Lemma m32E_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"32E") v) st = Some (Ok (m32E_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m32E_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"32E") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m32E_ext (acc: CSRAccessType) : ext_check_CSR (Ox"32E") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m32E_lookup : Spec.CSR.lookupCSR 814 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m32E_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 814 8 10)))
    (andb (Z.eqb (bitSlice 814 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 814)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m32E_n344 : eq_vec (Ox"32E" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m32E_n144 : eq_vec (Ox"32E" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m32E_wcb (st: sstate) v : run (csr_id_write_callback (Ox"32E") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m32E_rcb (st: sstate) v : run (csr_id_read_callback (Ox"32E") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I32E.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m32E_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m32E_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_32E_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"32E") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 814))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"32E") 814 Spec.CSR.InvalidCSR m32E_rdv (fun (st: sstate) (_: mword 32) => m32E_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m32E_hRead m32E_hWrite m32E_check m32E_ext m32E_wcb m32E_rcb m32E_n344 m32E_n144 m32E_lookup m32E_hGet m32E_hSet m32E_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_32E_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"32E") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 814))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"32E") 814 Spec.CSR.InvalidCSR m32E_rdv (fun (st: sstate) (_: mword 32) => m32E_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m32E_hRead m32E_hWrite m32E_check m32E_ext m32E_wcb m32E_rcb m32E_n344 m32E_n144 m32E_lookup m32E_hGet m32E_hSet m32E_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I32E.


Definition mB0F_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 15) 31 0.

(** CSR 0xB0F : mhpmcounter15 bits 31..0 *)
Lemma mB0F_read : read_CSR (Ox"B0F") = (hpmidx_from_bits (('b"01111") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB0F_hRead (st: sstate) : run (read_CSR (Ox"B0F")) st = Some (mB0F_rdv st, st).
Proof. rewrite mB0F_read. reflexivity. Qed.
Lemma mB0F_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B0F") v) st = Some (Ok (mB0F_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB0F_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B0F") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB0F_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B0F") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB0F_lookup : Spec.CSR.lookupCSR 2831 = Spec.CSR.MHPMCounter15.
Proof. vm_compute. reflexivity. Qed.
Lemma mB0F_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2831 8 10)))
    (andb (Z.eqb (bitSlice 2831 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2831)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB0F_n344 : eq_vec (Ox"B0F" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB0F_n144 : eq_vec (Ox"B0F" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB0F_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B0F") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB0F_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B0F") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB0F.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB0F_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter15) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB0F_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter15 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B0F_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B0F") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2831))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B0F") 2831 Spec.CSR.MHPMCounter15 mB0F_rdv (fun (st: sstate) (_: mword 32) => mB0F_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB0F_hRead mB0F_hWrite mB0F_check mB0F_ext mB0F_wcb mB0F_rcb mB0F_n344 mB0F_n144 mB0F_lookup mB0F_hGet mB0F_hSet mB0F_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B0F_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B0F") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2831))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B0F") 2831 Spec.CSR.MHPMCounter15 mB0F_rdv (fun (st: sstate) (_: mword 32) => mB0F_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB0F_hRead mB0F_hWrite mB0F_check mB0F_ext mB0F_wcb mB0F_rcb mB0F_n344 mB0F_n144 mB0F_lookup mB0F_hGet mB0F_hSet mB0F_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB0F.


Definition mB8F_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 15) 63 32.

(** CSR 0xB8F : mhpmcounter15 bits 63..32 (mhpmcounterh15) *)
Lemma mB8F_read : read_CSR (Ox"B8F") = (hpmidx_from_bits (('b"01111") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB8F_hRead (st: sstate) : run (read_CSR (Ox"B8F")) st = Some (mB8F_rdv st, st).
Proof. rewrite mB8F_read. reflexivity. Qed.
Lemma mB8F_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B8F") v) st = Some (Ok (mB8F_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB8F_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B8F") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB8F_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B8F") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB8F_lookup : Spec.CSR.lookupCSR 2959 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB8F_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2959 8 10)))
    (andb (Z.eqb (bitSlice 2959 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2959)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB8F_n344 : eq_vec (Ox"B8F" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB8F_n144 : eq_vec (Ox"B8F" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB8F_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B8F") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB8F_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B8F") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB8F.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB8F_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB8F_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B8F_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B8F") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2959))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B8F") 2959 Spec.CSR.InvalidCSR mB8F_rdv (fun (st: sstate) (_: mword 32) => mB8F_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB8F_hRead mB8F_hWrite mB8F_check mB8F_ext mB8F_wcb mB8F_rcb mB8F_n344 mB8F_n144 mB8F_lookup mB8F_hGet mB8F_hSet mB8F_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B8F_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B8F") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2959))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B8F") 2959 Spec.CSR.InvalidCSR mB8F_rdv (fun (st: sstate) (_: mword 32) => mB8F_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB8F_hRead mB8F_hWrite mB8F_check mB8F_ext mB8F_wcb mB8F_rcb mB8F_n344 mB8F_n144 mB8F_lookup mB8F_hGet mB8F_hSet mB8F_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB8F.


Definition m32F_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 15) 31 0.

(** CSR 0x32F : mhpmevent15 bits 31..0 *)
Lemma m32F_read : read_CSR (Ox"32F") = (hpmidx_from_bits (('b"01111") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m32F_hRead (st: sstate) : run (read_CSR (Ox"32F")) st = Some (m32F_rdv st, st).
Proof. rewrite m32F_read. reflexivity. Qed.
Lemma m32F_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"32F") v) st = Some (Ok (m32F_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m32F_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"32F") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m32F_ext (acc: CSRAccessType) : ext_check_CSR (Ox"32F") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m32F_lookup : Spec.CSR.lookupCSR 815 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m32F_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 815 8 10)))
    (andb (Z.eqb (bitSlice 815 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 815)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m32F_n344 : eq_vec (Ox"32F" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m32F_n144 : eq_vec (Ox"32F" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m32F_wcb (st: sstate) v : run (csr_id_write_callback (Ox"32F") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m32F_rcb (st: sstate) v : run (csr_id_read_callback (Ox"32F") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I32F.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m32F_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m32F_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_32F_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"32F") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 815))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"32F") 815 Spec.CSR.InvalidCSR m32F_rdv (fun (st: sstate) (_: mword 32) => m32F_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m32F_hRead m32F_hWrite m32F_check m32F_ext m32F_wcb m32F_rcb m32F_n344 m32F_n144 m32F_lookup m32F_hGet m32F_hSet m32F_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_32F_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"32F") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 815))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"32F") 815 Spec.CSR.InvalidCSR m32F_rdv (fun (st: sstate) (_: mword 32) => m32F_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m32F_hRead m32F_hWrite m32F_check m32F_ext m32F_wcb m32F_rcb m32F_n344 m32F_n144 m32F_lookup m32F_hGet m32F_hSet m32F_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I32F.


Definition mB10_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 16) 31 0.

(** CSR 0xB10 : mhpmcounter16 bits 31..0 *)
Lemma mB10_read : read_CSR (Ox"B10") = (hpmidx_from_bits (('b"10000") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB10_hRead (st: sstate) : run (read_CSR (Ox"B10")) st = Some (mB10_rdv st, st).
Proof. rewrite mB10_read. reflexivity. Qed.
Lemma mB10_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B10") v) st = Some (Ok (mB10_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB10_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B10") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB10_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B10") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB10_lookup : Spec.CSR.lookupCSR 2832 = Spec.CSR.MHPMCounter16.
Proof. vm_compute. reflexivity. Qed.
Lemma mB10_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2832 8 10)))
    (andb (Z.eqb (bitSlice 2832 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2832)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB10_n344 : eq_vec (Ox"B10" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB10_n144 : eq_vec (Ox"B10" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB10_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B10") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB10_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B10") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB10.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB10_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter16) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB10_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter16 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B10_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B10") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2832))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B10") 2832 Spec.CSR.MHPMCounter16 mB10_rdv (fun (st: sstate) (_: mword 32) => mB10_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB10_hRead mB10_hWrite mB10_check mB10_ext mB10_wcb mB10_rcb mB10_n344 mB10_n144 mB10_lookup mB10_hGet mB10_hSet mB10_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B10_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B10") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2832))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B10") 2832 Spec.CSR.MHPMCounter16 mB10_rdv (fun (st: sstate) (_: mword 32) => mB10_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB10_hRead mB10_hWrite mB10_check mB10_ext mB10_wcb mB10_rcb mB10_n344 mB10_n144 mB10_lookup mB10_hGet mB10_hSet mB10_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB10.


Definition mB90_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 16) 63 32.

(** CSR 0xB90 : mhpmcounter16 bits 63..32 (mhpmcounterh16) *)
Lemma mB90_read : read_CSR (Ox"B90") = (hpmidx_from_bits (('b"10000") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB90_hRead (st: sstate) : run (read_CSR (Ox"B90")) st = Some (mB90_rdv st, st).
Proof. rewrite mB90_read. reflexivity. Qed.
Lemma mB90_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B90") v) st = Some (Ok (mB90_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB90_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B90") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB90_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B90") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB90_lookup : Spec.CSR.lookupCSR 2960 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB90_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2960 8 10)))
    (andb (Z.eqb (bitSlice 2960 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2960)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB90_n344 : eq_vec (Ox"B90" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB90_n144 : eq_vec (Ox"B90" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB90_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B90") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB90_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B90") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB90.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB90_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB90_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B90_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B90") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2960))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B90") 2960 Spec.CSR.InvalidCSR mB90_rdv (fun (st: sstate) (_: mword 32) => mB90_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB90_hRead mB90_hWrite mB90_check mB90_ext mB90_wcb mB90_rcb mB90_n344 mB90_n144 mB90_lookup mB90_hGet mB90_hSet mB90_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B90_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B90") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2960))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B90") 2960 Spec.CSR.InvalidCSR mB90_rdv (fun (st: sstate) (_: mword 32) => mB90_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB90_hRead mB90_hWrite mB90_check mB90_ext mB90_wcb mB90_rcb mB90_n344 mB90_n144 mB90_lookup mB90_hGet mB90_hSet mB90_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB90.


Definition m330_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 16) 31 0.

(** CSR 0x330 : mhpmevent16 bits 31..0 *)
Lemma m330_read : read_CSR (Ox"330") = (hpmidx_from_bits (('b"10000") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m330_hRead (st: sstate) : run (read_CSR (Ox"330")) st = Some (m330_rdv st, st).
Proof. rewrite m330_read. reflexivity. Qed.
Lemma m330_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"330") v) st = Some (Ok (m330_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m330_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"330") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m330_ext (acc: CSRAccessType) : ext_check_CSR (Ox"330") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m330_lookup : Spec.CSR.lookupCSR 816 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m330_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 816 8 10)))
    (andb (Z.eqb (bitSlice 816 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 816)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m330_n344 : eq_vec (Ox"330" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m330_n144 : eq_vec (Ox"330" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m330_wcb (st: sstate) v : run (csr_id_write_callback (Ox"330") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m330_rcb (st: sstate) v : run (csr_id_read_callback (Ox"330") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I330.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m330_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m330_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_330_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"330") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 816))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"330") 816 Spec.CSR.InvalidCSR m330_rdv (fun (st: sstate) (_: mword 32) => m330_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m330_hRead m330_hWrite m330_check m330_ext m330_wcb m330_rcb m330_n344 m330_n144 m330_lookup m330_hGet m330_hSet m330_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_330_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"330") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 816))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"330") 816 Spec.CSR.InvalidCSR m330_rdv (fun (st: sstate) (_: mword 32) => m330_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m330_hRead m330_hWrite m330_check m330_ext m330_wcb m330_rcb m330_n344 m330_n144 m330_lookup m330_hGet m330_hSet m330_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I330.


Definition mB11_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 17) 31 0.

(** CSR 0xB11 : mhpmcounter17 bits 31..0 *)
Lemma mB11_read : read_CSR (Ox"B11") = (hpmidx_from_bits (('b"10001") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB11_hRead (st: sstate) : run (read_CSR (Ox"B11")) st = Some (mB11_rdv st, st).
Proof. rewrite mB11_read. reflexivity. Qed.
Lemma mB11_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B11") v) st = Some (Ok (mB11_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB11_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B11") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB11_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B11") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB11_lookup : Spec.CSR.lookupCSR 2833 = Spec.CSR.MHPMCounter17.
Proof. vm_compute. reflexivity. Qed.
Lemma mB11_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2833 8 10)))
    (andb (Z.eqb (bitSlice 2833 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2833)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB11_n344 : eq_vec (Ox"B11" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB11_n144 : eq_vec (Ox"B11" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB11_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B11") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB11_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B11") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB11.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB11_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter17) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB11_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter17 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B11_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B11") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2833))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B11") 2833 Spec.CSR.MHPMCounter17 mB11_rdv (fun (st: sstate) (_: mword 32) => mB11_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB11_hRead mB11_hWrite mB11_check mB11_ext mB11_wcb mB11_rcb mB11_n344 mB11_n144 mB11_lookup mB11_hGet mB11_hSet mB11_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B11_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B11") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2833))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B11") 2833 Spec.CSR.MHPMCounter17 mB11_rdv (fun (st: sstate) (_: mword 32) => mB11_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB11_hRead mB11_hWrite mB11_check mB11_ext mB11_wcb mB11_rcb mB11_n344 mB11_n144 mB11_lookup mB11_hGet mB11_hSet mB11_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB11.


Definition mB91_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 17) 63 32.

(** CSR 0xB91 : mhpmcounter17 bits 63..32 (mhpmcounterh17) *)
Lemma mB91_read : read_CSR (Ox"B91") = (hpmidx_from_bits (('b"10001") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB91_hRead (st: sstate) : run (read_CSR (Ox"B91")) st = Some (mB91_rdv st, st).
Proof. rewrite mB91_read. reflexivity. Qed.
Lemma mB91_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B91") v) st = Some (Ok (mB91_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB91_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B91") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB91_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B91") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB91_lookup : Spec.CSR.lookupCSR 2961 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB91_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2961 8 10)))
    (andb (Z.eqb (bitSlice 2961 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2961)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB91_n344 : eq_vec (Ox"B91" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB91_n144 : eq_vec (Ox"B91" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB91_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B91") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB91_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B91") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB91.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB91_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB91_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B91_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B91") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2961))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B91") 2961 Spec.CSR.InvalidCSR mB91_rdv (fun (st: sstate) (_: mword 32) => mB91_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB91_hRead mB91_hWrite mB91_check mB91_ext mB91_wcb mB91_rcb mB91_n344 mB91_n144 mB91_lookup mB91_hGet mB91_hSet mB91_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B91_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B91") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2961))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B91") 2961 Spec.CSR.InvalidCSR mB91_rdv (fun (st: sstate) (_: mword 32) => mB91_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB91_hRead mB91_hWrite mB91_check mB91_ext mB91_wcb mB91_rcb mB91_n344 mB91_n144 mB91_lookup mB91_hGet mB91_hSet mB91_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB91.


Definition m331_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 17) 31 0.

(** CSR 0x331 : mhpmevent17 bits 31..0 *)
Lemma m331_read : read_CSR (Ox"331") = (hpmidx_from_bits (('b"10001") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m331_hRead (st: sstate) : run (read_CSR (Ox"331")) st = Some (m331_rdv st, st).
Proof. rewrite m331_read. reflexivity. Qed.
Lemma m331_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"331") v) st = Some (Ok (m331_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m331_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"331") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m331_ext (acc: CSRAccessType) : ext_check_CSR (Ox"331") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m331_lookup : Spec.CSR.lookupCSR 817 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m331_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 817 8 10)))
    (andb (Z.eqb (bitSlice 817 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 817)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m331_n344 : eq_vec (Ox"331" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m331_n144 : eq_vec (Ox"331" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m331_wcb (st: sstate) v : run (csr_id_write_callback (Ox"331") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m331_rcb (st: sstate) v : run (csr_id_read_callback (Ox"331") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I331.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m331_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m331_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_331_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"331") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 817))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"331") 817 Spec.CSR.InvalidCSR m331_rdv (fun (st: sstate) (_: mword 32) => m331_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m331_hRead m331_hWrite m331_check m331_ext m331_wcb m331_rcb m331_n344 m331_n144 m331_lookup m331_hGet m331_hSet m331_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_331_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"331") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 817))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"331") 817 Spec.CSR.InvalidCSR m331_rdv (fun (st: sstate) (_: mword 32) => m331_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m331_hRead m331_hWrite m331_check m331_ext m331_wcb m331_rcb m331_n344 m331_n144 m331_lookup m331_hGet m331_hSet m331_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I331.


Definition mB12_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 18) 31 0.

(** CSR 0xB12 : mhpmcounter18 bits 31..0 *)
Lemma mB12_read : read_CSR (Ox"B12") = (hpmidx_from_bits (('b"10010") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB12_hRead (st: sstate) : run (read_CSR (Ox"B12")) st = Some (mB12_rdv st, st).
Proof. rewrite mB12_read. reflexivity. Qed.
Lemma mB12_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B12") v) st = Some (Ok (mB12_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB12_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B12") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB12_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B12") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB12_lookup : Spec.CSR.lookupCSR 2834 = Spec.CSR.MHPMCounter18.
Proof. vm_compute. reflexivity. Qed.
Lemma mB12_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2834 8 10)))
    (andb (Z.eqb (bitSlice 2834 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2834)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB12_n344 : eq_vec (Ox"B12" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB12_n144 : eq_vec (Ox"B12" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB12_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B12") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB12_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B12") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB12.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB12_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter18) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB12_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter18 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B12_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B12") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2834))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B12") 2834 Spec.CSR.MHPMCounter18 mB12_rdv (fun (st: sstate) (_: mword 32) => mB12_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB12_hRead mB12_hWrite mB12_check mB12_ext mB12_wcb mB12_rcb mB12_n344 mB12_n144 mB12_lookup mB12_hGet mB12_hSet mB12_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B12_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B12") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2834))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B12") 2834 Spec.CSR.MHPMCounter18 mB12_rdv (fun (st: sstate) (_: mword 32) => mB12_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB12_hRead mB12_hWrite mB12_check mB12_ext mB12_wcb mB12_rcb mB12_n344 mB12_n144 mB12_lookup mB12_hGet mB12_hSet mB12_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB12.


Definition mB92_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 18) 63 32.

(** CSR 0xB92 : mhpmcounter18 bits 63..32 (mhpmcounterh18) *)
Lemma mB92_read : read_CSR (Ox"B92") = (hpmidx_from_bits (('b"10010") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB92_hRead (st: sstate) : run (read_CSR (Ox"B92")) st = Some (mB92_rdv st, st).
Proof. rewrite mB92_read. reflexivity. Qed.
Lemma mB92_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B92") v) st = Some (Ok (mB92_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB92_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B92") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB92_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B92") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB92_lookup : Spec.CSR.lookupCSR 2962 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB92_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2962 8 10)))
    (andb (Z.eqb (bitSlice 2962 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2962)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB92_n344 : eq_vec (Ox"B92" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB92_n144 : eq_vec (Ox"B92" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB92_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B92") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB92_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B92") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB92.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB92_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB92_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B92_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B92") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2962))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B92") 2962 Spec.CSR.InvalidCSR mB92_rdv (fun (st: sstate) (_: mword 32) => mB92_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB92_hRead mB92_hWrite mB92_check mB92_ext mB92_wcb mB92_rcb mB92_n344 mB92_n144 mB92_lookup mB92_hGet mB92_hSet mB92_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B92_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B92") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2962))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B92") 2962 Spec.CSR.InvalidCSR mB92_rdv (fun (st: sstate) (_: mword 32) => mB92_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB92_hRead mB92_hWrite mB92_check mB92_ext mB92_wcb mB92_rcb mB92_n344 mB92_n144 mB92_lookup mB92_hGet mB92_hSet mB92_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB92.


Definition m332_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 18) 31 0.

(** CSR 0x332 : mhpmevent18 bits 31..0 *)
Lemma m332_read : read_CSR (Ox"332") = (hpmidx_from_bits (('b"10010") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m332_hRead (st: sstate) : run (read_CSR (Ox"332")) st = Some (m332_rdv st, st).
Proof. rewrite m332_read. reflexivity. Qed.
Lemma m332_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"332") v) st = Some (Ok (m332_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m332_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"332") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m332_ext (acc: CSRAccessType) : ext_check_CSR (Ox"332") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m332_lookup : Spec.CSR.lookupCSR 818 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m332_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 818 8 10)))
    (andb (Z.eqb (bitSlice 818 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 818)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m332_n344 : eq_vec (Ox"332" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m332_n144 : eq_vec (Ox"332" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m332_wcb (st: sstate) v : run (csr_id_write_callback (Ox"332") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m332_rcb (st: sstate) v : run (csr_id_read_callback (Ox"332") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I332.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m332_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m332_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_332_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"332") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 818))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"332") 818 Spec.CSR.InvalidCSR m332_rdv (fun (st: sstate) (_: mword 32) => m332_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m332_hRead m332_hWrite m332_check m332_ext m332_wcb m332_rcb m332_n344 m332_n144 m332_lookup m332_hGet m332_hSet m332_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_332_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"332") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 818))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"332") 818 Spec.CSR.InvalidCSR m332_rdv (fun (st: sstate) (_: mword 32) => m332_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m332_hRead m332_hWrite m332_check m332_ext m332_wcb m332_rcb m332_n344 m332_n144 m332_lookup m332_hGet m332_hSet m332_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I332.


Definition mB13_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 19) 31 0.

(** CSR 0xB13 : mhpmcounter19 bits 31..0 *)
Lemma mB13_read : read_CSR (Ox"B13") = (hpmidx_from_bits (('b"10011") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB13_hRead (st: sstate) : run (read_CSR (Ox"B13")) st = Some (mB13_rdv st, st).
Proof. rewrite mB13_read. reflexivity. Qed.
Lemma mB13_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B13") v) st = Some (Ok (mB13_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB13_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B13") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB13_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B13") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB13_lookup : Spec.CSR.lookupCSR 2835 = Spec.CSR.MHPMCounter19.
Proof. vm_compute. reflexivity. Qed.
Lemma mB13_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2835 8 10)))
    (andb (Z.eqb (bitSlice 2835 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2835)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB13_n344 : eq_vec (Ox"B13" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB13_n144 : eq_vec (Ox"B13" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB13_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B13") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB13_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B13") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB13.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB13_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter19) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB13_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter19 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B13_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B13") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2835))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B13") 2835 Spec.CSR.MHPMCounter19 mB13_rdv (fun (st: sstate) (_: mword 32) => mB13_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB13_hRead mB13_hWrite mB13_check mB13_ext mB13_wcb mB13_rcb mB13_n344 mB13_n144 mB13_lookup mB13_hGet mB13_hSet mB13_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B13_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B13") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2835))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B13") 2835 Spec.CSR.MHPMCounter19 mB13_rdv (fun (st: sstate) (_: mword 32) => mB13_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB13_hRead mB13_hWrite mB13_check mB13_ext mB13_wcb mB13_rcb mB13_n344 mB13_n144 mB13_lookup mB13_hGet mB13_hSet mB13_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB13.


Definition mB93_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 19) 63 32.

(** CSR 0xB93 : mhpmcounter19 bits 63..32 (mhpmcounterh19) *)
Lemma mB93_read : read_CSR (Ox"B93") = (hpmidx_from_bits (('b"10011") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB93_hRead (st: sstate) : run (read_CSR (Ox"B93")) st = Some (mB93_rdv st, st).
Proof. rewrite mB93_read. reflexivity. Qed.
Lemma mB93_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B93") v) st = Some (Ok (mB93_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB93_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B93") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB93_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B93") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB93_lookup : Spec.CSR.lookupCSR 2963 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB93_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2963 8 10)))
    (andb (Z.eqb (bitSlice 2963 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2963)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB93_n344 : eq_vec (Ox"B93" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB93_n144 : eq_vec (Ox"B93" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB93_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B93") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB93_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B93") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB93.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB93_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB93_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B93_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B93") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2963))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B93") 2963 Spec.CSR.InvalidCSR mB93_rdv (fun (st: sstate) (_: mword 32) => mB93_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB93_hRead mB93_hWrite mB93_check mB93_ext mB93_wcb mB93_rcb mB93_n344 mB93_n144 mB93_lookup mB93_hGet mB93_hSet mB93_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B93_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B93") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2963))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B93") 2963 Spec.CSR.InvalidCSR mB93_rdv (fun (st: sstate) (_: mword 32) => mB93_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB93_hRead mB93_hWrite mB93_check mB93_ext mB93_wcb mB93_rcb mB93_n344 mB93_n144 mB93_lookup mB93_hGet mB93_hSet mB93_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB93.


Definition m333_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 19) 31 0.

(** CSR 0x333 : mhpmevent19 bits 31..0 *)
Lemma m333_read : read_CSR (Ox"333") = (hpmidx_from_bits (('b"10011") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m333_hRead (st: sstate) : run (read_CSR (Ox"333")) st = Some (m333_rdv st, st).
Proof. rewrite m333_read. reflexivity. Qed.
Lemma m333_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"333") v) st = Some (Ok (m333_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m333_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"333") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m333_ext (acc: CSRAccessType) : ext_check_CSR (Ox"333") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m333_lookup : Spec.CSR.lookupCSR 819 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m333_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 819 8 10)))
    (andb (Z.eqb (bitSlice 819 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 819)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m333_n344 : eq_vec (Ox"333" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m333_n144 : eq_vec (Ox"333" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m333_wcb (st: sstate) v : run (csr_id_write_callback (Ox"333") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m333_rcb (st: sstate) v : run (csr_id_read_callback (Ox"333") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I333.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m333_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m333_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_333_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"333") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 819))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"333") 819 Spec.CSR.InvalidCSR m333_rdv (fun (st: sstate) (_: mword 32) => m333_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m333_hRead m333_hWrite m333_check m333_ext m333_wcb m333_rcb m333_n344 m333_n144 m333_lookup m333_hGet m333_hSet m333_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_333_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"333") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 819))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"333") 819 Spec.CSR.InvalidCSR m333_rdv (fun (st: sstate) (_: mword 32) => m333_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m333_hRead m333_hWrite m333_check m333_ext m333_wcb m333_rcb m333_n344 m333_n144 m333_lookup m333_hGet m333_hSet m333_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I333.


Definition mB14_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 20) 31 0.

(** CSR 0xB14 : mhpmcounter20 bits 31..0 *)
Lemma mB14_read : read_CSR (Ox"B14") = (hpmidx_from_bits (('b"10100") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB14_hRead (st: sstate) : run (read_CSR (Ox"B14")) st = Some (mB14_rdv st, st).
Proof. rewrite mB14_read. reflexivity. Qed.
Lemma mB14_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B14") v) st = Some (Ok (mB14_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB14_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B14") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB14_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B14") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB14_lookup : Spec.CSR.lookupCSR 2836 = Spec.CSR.MHPMCounter20.
Proof. vm_compute. reflexivity. Qed.
Lemma mB14_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2836 8 10)))
    (andb (Z.eqb (bitSlice 2836 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2836)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB14_n344 : eq_vec (Ox"B14" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB14_n144 : eq_vec (Ox"B14" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB14_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B14") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB14_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B14") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB14.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB14_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter20) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB14_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter20 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B14_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B14") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2836))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B14") 2836 Spec.CSR.MHPMCounter20 mB14_rdv (fun (st: sstate) (_: mword 32) => mB14_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB14_hRead mB14_hWrite mB14_check mB14_ext mB14_wcb mB14_rcb mB14_n344 mB14_n144 mB14_lookup mB14_hGet mB14_hSet mB14_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B14_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B14") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2836))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B14") 2836 Spec.CSR.MHPMCounter20 mB14_rdv (fun (st: sstate) (_: mword 32) => mB14_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB14_hRead mB14_hWrite mB14_check mB14_ext mB14_wcb mB14_rcb mB14_n344 mB14_n144 mB14_lookup mB14_hGet mB14_hSet mB14_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB14.


Definition mB94_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 20) 63 32.

(** CSR 0xB94 : mhpmcounter20 bits 63..32 (mhpmcounterh20) *)
Lemma mB94_read : read_CSR (Ox"B94") = (hpmidx_from_bits (('b"10100") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB94_hRead (st: sstate) : run (read_CSR (Ox"B94")) st = Some (mB94_rdv st, st).
Proof. rewrite mB94_read. reflexivity. Qed.
Lemma mB94_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B94") v) st = Some (Ok (mB94_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB94_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B94") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB94_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B94") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB94_lookup : Spec.CSR.lookupCSR 2964 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB94_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2964 8 10)))
    (andb (Z.eqb (bitSlice 2964 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2964)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB94_n344 : eq_vec (Ox"B94" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB94_n144 : eq_vec (Ox"B94" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB94_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B94") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB94_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B94") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB94.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB94_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB94_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B94_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B94") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2964))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B94") 2964 Spec.CSR.InvalidCSR mB94_rdv (fun (st: sstate) (_: mword 32) => mB94_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB94_hRead mB94_hWrite mB94_check mB94_ext mB94_wcb mB94_rcb mB94_n344 mB94_n144 mB94_lookup mB94_hGet mB94_hSet mB94_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B94_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B94") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2964))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B94") 2964 Spec.CSR.InvalidCSR mB94_rdv (fun (st: sstate) (_: mword 32) => mB94_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB94_hRead mB94_hWrite mB94_check mB94_ext mB94_wcb mB94_rcb mB94_n344 mB94_n144 mB94_lookup mB94_hGet mB94_hSet mB94_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB94.


Definition m334_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 20) 31 0.

(** CSR 0x334 : mhpmevent20 bits 31..0 *)
Lemma m334_read : read_CSR (Ox"334") = (hpmidx_from_bits (('b"10100") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m334_hRead (st: sstate) : run (read_CSR (Ox"334")) st = Some (m334_rdv st, st).
Proof. rewrite m334_read. reflexivity. Qed.
Lemma m334_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"334") v) st = Some (Ok (m334_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m334_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"334") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m334_ext (acc: CSRAccessType) : ext_check_CSR (Ox"334") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m334_lookup : Spec.CSR.lookupCSR 820 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m334_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 820 8 10)))
    (andb (Z.eqb (bitSlice 820 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 820)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m334_n344 : eq_vec (Ox"334" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m334_n144 : eq_vec (Ox"334" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m334_wcb (st: sstate) v : run (csr_id_write_callback (Ox"334") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m334_rcb (st: sstate) v : run (csr_id_read_callback (Ox"334") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I334.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m334_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m334_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_334_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"334") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 820))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"334") 820 Spec.CSR.InvalidCSR m334_rdv (fun (st: sstate) (_: mword 32) => m334_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m334_hRead m334_hWrite m334_check m334_ext m334_wcb m334_rcb m334_n344 m334_n144 m334_lookup m334_hGet m334_hSet m334_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_334_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"334") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 820))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"334") 820 Spec.CSR.InvalidCSR m334_rdv (fun (st: sstate) (_: mword 32) => m334_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m334_hRead m334_hWrite m334_check m334_ext m334_wcb m334_rcb m334_n344 m334_n144 m334_lookup m334_hGet m334_hSet m334_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I334.


Definition mB15_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 21) 31 0.

(** CSR 0xB15 : mhpmcounter21 bits 31..0 *)
Lemma mB15_read : read_CSR (Ox"B15") = (hpmidx_from_bits (('b"10101") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB15_hRead (st: sstate) : run (read_CSR (Ox"B15")) st = Some (mB15_rdv st, st).
Proof. rewrite mB15_read. reflexivity. Qed.
Lemma mB15_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B15") v) st = Some (Ok (mB15_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB15_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B15") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB15_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B15") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB15_lookup : Spec.CSR.lookupCSR 2837 = Spec.CSR.MHPMCounter21.
Proof. vm_compute. reflexivity. Qed.
Lemma mB15_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2837 8 10)))
    (andb (Z.eqb (bitSlice 2837 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2837)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB15_n344 : eq_vec (Ox"B15" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB15_n144 : eq_vec (Ox"B15" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB15_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B15") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB15_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B15") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB15.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB15_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter21) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB15_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter21 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B15_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B15") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2837))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B15") 2837 Spec.CSR.MHPMCounter21 mB15_rdv (fun (st: sstate) (_: mword 32) => mB15_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB15_hRead mB15_hWrite mB15_check mB15_ext mB15_wcb mB15_rcb mB15_n344 mB15_n144 mB15_lookup mB15_hGet mB15_hSet mB15_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B15_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B15") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2837))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B15") 2837 Spec.CSR.MHPMCounter21 mB15_rdv (fun (st: sstate) (_: mword 32) => mB15_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB15_hRead mB15_hWrite mB15_check mB15_ext mB15_wcb mB15_rcb mB15_n344 mB15_n144 mB15_lookup mB15_hGet mB15_hSet mB15_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB15.


Definition mB95_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 21) 63 32.

(** CSR 0xB95 : mhpmcounter21 bits 63..32 (mhpmcounterh21) *)
Lemma mB95_read : read_CSR (Ox"B95") = (hpmidx_from_bits (('b"10101") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB95_hRead (st: sstate) : run (read_CSR (Ox"B95")) st = Some (mB95_rdv st, st).
Proof. rewrite mB95_read. reflexivity. Qed.
Lemma mB95_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B95") v) st = Some (Ok (mB95_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB95_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B95") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB95_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B95") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB95_lookup : Spec.CSR.lookupCSR 2965 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB95_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2965 8 10)))
    (andb (Z.eqb (bitSlice 2965 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2965)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB95_n344 : eq_vec (Ox"B95" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB95_n144 : eq_vec (Ox"B95" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB95_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B95") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB95_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B95") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB95.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB95_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB95_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B95_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B95") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2965))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B95") 2965 Spec.CSR.InvalidCSR mB95_rdv (fun (st: sstate) (_: mword 32) => mB95_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB95_hRead mB95_hWrite mB95_check mB95_ext mB95_wcb mB95_rcb mB95_n344 mB95_n144 mB95_lookup mB95_hGet mB95_hSet mB95_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B95_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B95") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2965))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B95") 2965 Spec.CSR.InvalidCSR mB95_rdv (fun (st: sstate) (_: mword 32) => mB95_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB95_hRead mB95_hWrite mB95_check mB95_ext mB95_wcb mB95_rcb mB95_n344 mB95_n144 mB95_lookup mB95_hGet mB95_hSet mB95_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB95.


Definition m335_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 21) 31 0.

(** CSR 0x335 : mhpmevent21 bits 31..0 *)
Lemma m335_read : read_CSR (Ox"335") = (hpmidx_from_bits (('b"10101") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m335_hRead (st: sstate) : run (read_CSR (Ox"335")) st = Some (m335_rdv st, st).
Proof. rewrite m335_read. reflexivity. Qed.
Lemma m335_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"335") v) st = Some (Ok (m335_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m335_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"335") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m335_ext (acc: CSRAccessType) : ext_check_CSR (Ox"335") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m335_lookup : Spec.CSR.lookupCSR 821 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m335_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 821 8 10)))
    (andb (Z.eqb (bitSlice 821 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 821)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m335_n344 : eq_vec (Ox"335" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m335_n144 : eq_vec (Ox"335" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m335_wcb (st: sstate) v : run (csr_id_write_callback (Ox"335") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m335_rcb (st: sstate) v : run (csr_id_read_callback (Ox"335") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I335.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m335_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m335_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_335_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"335") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 821))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"335") 821 Spec.CSR.InvalidCSR m335_rdv (fun (st: sstate) (_: mword 32) => m335_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m335_hRead m335_hWrite m335_check m335_ext m335_wcb m335_rcb m335_n344 m335_n144 m335_lookup m335_hGet m335_hSet m335_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_335_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"335") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 821))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"335") 821 Spec.CSR.InvalidCSR m335_rdv (fun (st: sstate) (_: mword 32) => m335_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m335_hRead m335_hWrite m335_check m335_ext m335_wcb m335_rcb m335_n344 m335_n144 m335_lookup m335_hGet m335_hSet m335_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I335.


Definition mB16_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 22) 31 0.

(** CSR 0xB16 : mhpmcounter22 bits 31..0 *)
Lemma mB16_read : read_CSR (Ox"B16") = (hpmidx_from_bits (('b"10110") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB16_hRead (st: sstate) : run (read_CSR (Ox"B16")) st = Some (mB16_rdv st, st).
Proof. rewrite mB16_read. reflexivity. Qed.
Lemma mB16_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B16") v) st = Some (Ok (mB16_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB16_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B16") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB16_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B16") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB16_lookup : Spec.CSR.lookupCSR 2838 = Spec.CSR.MHPMCounter22.
Proof. vm_compute. reflexivity. Qed.
Lemma mB16_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2838 8 10)))
    (andb (Z.eqb (bitSlice 2838 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2838)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB16_n344 : eq_vec (Ox"B16" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB16_n144 : eq_vec (Ox"B16" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB16_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B16") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB16_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B16") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB16.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB16_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter22) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB16_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter22 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B16_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B16") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2838))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B16") 2838 Spec.CSR.MHPMCounter22 mB16_rdv (fun (st: sstate) (_: mword 32) => mB16_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB16_hRead mB16_hWrite mB16_check mB16_ext mB16_wcb mB16_rcb mB16_n344 mB16_n144 mB16_lookup mB16_hGet mB16_hSet mB16_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B16_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B16") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2838))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B16") 2838 Spec.CSR.MHPMCounter22 mB16_rdv (fun (st: sstate) (_: mword 32) => mB16_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB16_hRead mB16_hWrite mB16_check mB16_ext mB16_wcb mB16_rcb mB16_n344 mB16_n144 mB16_lookup mB16_hGet mB16_hSet mB16_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB16.


Definition mB96_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 22) 63 32.

(** CSR 0xB96 : mhpmcounter22 bits 63..32 (mhpmcounterh22) *)
Lemma mB96_read : read_CSR (Ox"B96") = (hpmidx_from_bits (('b"10110") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB96_hRead (st: sstate) : run (read_CSR (Ox"B96")) st = Some (mB96_rdv st, st).
Proof. rewrite mB96_read. reflexivity. Qed.
Lemma mB96_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B96") v) st = Some (Ok (mB96_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB96_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B96") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB96_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B96") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB96_lookup : Spec.CSR.lookupCSR 2966 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB96_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2966 8 10)))
    (andb (Z.eqb (bitSlice 2966 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2966)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB96_n344 : eq_vec (Ox"B96" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB96_n144 : eq_vec (Ox"B96" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB96_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B96") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB96_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B96") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB96.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB96_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB96_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B96_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B96") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2966))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B96") 2966 Spec.CSR.InvalidCSR mB96_rdv (fun (st: sstate) (_: mword 32) => mB96_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB96_hRead mB96_hWrite mB96_check mB96_ext mB96_wcb mB96_rcb mB96_n344 mB96_n144 mB96_lookup mB96_hGet mB96_hSet mB96_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B96_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B96") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2966))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B96") 2966 Spec.CSR.InvalidCSR mB96_rdv (fun (st: sstate) (_: mword 32) => mB96_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB96_hRead mB96_hWrite mB96_check mB96_ext mB96_wcb mB96_rcb mB96_n344 mB96_n144 mB96_lookup mB96_hGet mB96_hSet mB96_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB96.


Definition m336_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 22) 31 0.

(** CSR 0x336 : mhpmevent22 bits 31..0 *)
Lemma m336_read : read_CSR (Ox"336") = (hpmidx_from_bits (('b"10110") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m336_hRead (st: sstate) : run (read_CSR (Ox"336")) st = Some (m336_rdv st, st).
Proof. rewrite m336_read. reflexivity. Qed.
Lemma m336_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"336") v) st = Some (Ok (m336_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m336_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"336") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m336_ext (acc: CSRAccessType) : ext_check_CSR (Ox"336") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m336_lookup : Spec.CSR.lookupCSR 822 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m336_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 822 8 10)))
    (andb (Z.eqb (bitSlice 822 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 822)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m336_n344 : eq_vec (Ox"336" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m336_n144 : eq_vec (Ox"336" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m336_wcb (st: sstate) v : run (csr_id_write_callback (Ox"336") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m336_rcb (st: sstate) v : run (csr_id_read_callback (Ox"336") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I336.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m336_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m336_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_336_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"336") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 822))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"336") 822 Spec.CSR.InvalidCSR m336_rdv (fun (st: sstate) (_: mword 32) => m336_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m336_hRead m336_hWrite m336_check m336_ext m336_wcb m336_rcb m336_n344 m336_n144 m336_lookup m336_hGet m336_hSet m336_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_336_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"336") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 822))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"336") 822 Spec.CSR.InvalidCSR m336_rdv (fun (st: sstate) (_: mword 32) => m336_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m336_hRead m336_hWrite m336_check m336_ext m336_wcb m336_rcb m336_n344 m336_n144 m336_lookup m336_hGet m336_hSet m336_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I336.


Definition mB17_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 23) 31 0.

(** CSR 0xB17 : mhpmcounter23 bits 31..0 *)
Lemma mB17_read : read_CSR (Ox"B17") = (hpmidx_from_bits (('b"10111") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB17_hRead (st: sstate) : run (read_CSR (Ox"B17")) st = Some (mB17_rdv st, st).
Proof. rewrite mB17_read. reflexivity. Qed.
Lemma mB17_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B17") v) st = Some (Ok (mB17_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB17_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B17") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB17_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B17") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB17_lookup : Spec.CSR.lookupCSR 2839 = Spec.CSR.MHPMCounter23.
Proof. vm_compute. reflexivity. Qed.
Lemma mB17_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2839 8 10)))
    (andb (Z.eqb (bitSlice 2839 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2839)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB17_n344 : eq_vec (Ox"B17" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB17_n144 : eq_vec (Ox"B17" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB17_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B17") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB17_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B17") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB17.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB17_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter23) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB17_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter23 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B17_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B17") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2839))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B17") 2839 Spec.CSR.MHPMCounter23 mB17_rdv (fun (st: sstate) (_: mword 32) => mB17_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB17_hRead mB17_hWrite mB17_check mB17_ext mB17_wcb mB17_rcb mB17_n344 mB17_n144 mB17_lookup mB17_hGet mB17_hSet mB17_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B17_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B17") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2839))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B17") 2839 Spec.CSR.MHPMCounter23 mB17_rdv (fun (st: sstate) (_: mword 32) => mB17_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB17_hRead mB17_hWrite mB17_check mB17_ext mB17_wcb mB17_rcb mB17_n344 mB17_n144 mB17_lookup mB17_hGet mB17_hSet mB17_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB17.


Definition mB97_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 23) 63 32.

(** CSR 0xB97 : mhpmcounter23 bits 63..32 (mhpmcounterh23) *)
Lemma mB97_read : read_CSR (Ox"B97") = (hpmidx_from_bits (('b"10111") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB97_hRead (st: sstate) : run (read_CSR (Ox"B97")) st = Some (mB97_rdv st, st).
Proof. rewrite mB97_read. reflexivity. Qed.
Lemma mB97_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B97") v) st = Some (Ok (mB97_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB97_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B97") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB97_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B97") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB97_lookup : Spec.CSR.lookupCSR 2967 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB97_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2967 8 10)))
    (andb (Z.eqb (bitSlice 2967 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2967)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB97_n344 : eq_vec (Ox"B97" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB97_n144 : eq_vec (Ox"B97" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB97_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B97") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB97_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B97") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB97.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB97_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB97_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B97_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B97") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2967))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B97") 2967 Spec.CSR.InvalidCSR mB97_rdv (fun (st: sstate) (_: mword 32) => mB97_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB97_hRead mB97_hWrite mB97_check mB97_ext mB97_wcb mB97_rcb mB97_n344 mB97_n144 mB97_lookup mB97_hGet mB97_hSet mB97_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B97_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B97") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2967))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B97") 2967 Spec.CSR.InvalidCSR mB97_rdv (fun (st: sstate) (_: mword 32) => mB97_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB97_hRead mB97_hWrite mB97_check mB97_ext mB97_wcb mB97_rcb mB97_n344 mB97_n144 mB97_lookup mB97_hGet mB97_hSet mB97_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB97.


Definition m337_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 23) 31 0.

(** CSR 0x337 : mhpmevent23 bits 31..0 *)
Lemma m337_read : read_CSR (Ox"337") = (hpmidx_from_bits (('b"10111") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m337_hRead (st: sstate) : run (read_CSR (Ox"337")) st = Some (m337_rdv st, st).
Proof. rewrite m337_read. reflexivity. Qed.
Lemma m337_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"337") v) st = Some (Ok (m337_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m337_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"337") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m337_ext (acc: CSRAccessType) : ext_check_CSR (Ox"337") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m337_lookup : Spec.CSR.lookupCSR 823 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m337_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 823 8 10)))
    (andb (Z.eqb (bitSlice 823 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 823)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m337_n344 : eq_vec (Ox"337" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m337_n144 : eq_vec (Ox"337" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m337_wcb (st: sstate) v : run (csr_id_write_callback (Ox"337") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m337_rcb (st: sstate) v : run (csr_id_read_callback (Ox"337") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I337.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m337_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m337_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_337_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"337") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 823))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"337") 823 Spec.CSR.InvalidCSR m337_rdv (fun (st: sstate) (_: mword 32) => m337_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m337_hRead m337_hWrite m337_check m337_ext m337_wcb m337_rcb m337_n344 m337_n144 m337_lookup m337_hGet m337_hSet m337_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_337_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"337") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 823))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"337") 823 Spec.CSR.InvalidCSR m337_rdv (fun (st: sstate) (_: mword 32) => m337_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m337_hRead m337_hWrite m337_check m337_ext m337_wcb m337_rcb m337_n344 m337_n144 m337_lookup m337_hGet m337_hSet m337_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I337.


Definition mB18_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 24) 31 0.

(** CSR 0xB18 : mhpmcounter24 bits 31..0 *)
Lemma mB18_read : read_CSR (Ox"B18") = (hpmidx_from_bits (('b"11000") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB18_hRead (st: sstate) : run (read_CSR (Ox"B18")) st = Some (mB18_rdv st, st).
Proof. rewrite mB18_read. reflexivity. Qed.
Lemma mB18_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B18") v) st = Some (Ok (mB18_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB18_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B18") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB18_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B18") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB18_lookup : Spec.CSR.lookupCSR 2840 = Spec.CSR.MHPMCounter24.
Proof. vm_compute. reflexivity. Qed.
Lemma mB18_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2840 8 10)))
    (andb (Z.eqb (bitSlice 2840 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2840)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB18_n344 : eq_vec (Ox"B18" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB18_n144 : eq_vec (Ox"B18" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB18_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B18") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB18_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B18") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB18.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB18_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter24) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB18_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter24 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B18_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B18") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2840))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B18") 2840 Spec.CSR.MHPMCounter24 mB18_rdv (fun (st: sstate) (_: mword 32) => mB18_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB18_hRead mB18_hWrite mB18_check mB18_ext mB18_wcb mB18_rcb mB18_n344 mB18_n144 mB18_lookup mB18_hGet mB18_hSet mB18_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B18_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B18") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2840))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B18") 2840 Spec.CSR.MHPMCounter24 mB18_rdv (fun (st: sstate) (_: mword 32) => mB18_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB18_hRead mB18_hWrite mB18_check mB18_ext mB18_wcb mB18_rcb mB18_n344 mB18_n144 mB18_lookup mB18_hGet mB18_hSet mB18_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB18.


Definition mB98_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 24) 63 32.

(** CSR 0xB98 : mhpmcounter24 bits 63..32 (mhpmcounterh24) *)
Lemma mB98_read : read_CSR (Ox"B98") = (hpmidx_from_bits (('b"11000") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB98_hRead (st: sstate) : run (read_CSR (Ox"B98")) st = Some (mB98_rdv st, st).
Proof. rewrite mB98_read. reflexivity. Qed.
Lemma mB98_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B98") v) st = Some (Ok (mB98_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB98_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B98") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB98_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B98") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB98_lookup : Spec.CSR.lookupCSR 2968 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB98_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2968 8 10)))
    (andb (Z.eqb (bitSlice 2968 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2968)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB98_n344 : eq_vec (Ox"B98" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB98_n144 : eq_vec (Ox"B98" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB98_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B98") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB98_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B98") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB98.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB98_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB98_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B98_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B98") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2968))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B98") 2968 Spec.CSR.InvalidCSR mB98_rdv (fun (st: sstate) (_: mword 32) => mB98_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB98_hRead mB98_hWrite mB98_check mB98_ext mB98_wcb mB98_rcb mB98_n344 mB98_n144 mB98_lookup mB98_hGet mB98_hSet mB98_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B98_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B98") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2968))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B98") 2968 Spec.CSR.InvalidCSR mB98_rdv (fun (st: sstate) (_: mword 32) => mB98_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB98_hRead mB98_hWrite mB98_check mB98_ext mB98_wcb mB98_rcb mB98_n344 mB98_n144 mB98_lookup mB98_hGet mB98_hSet mB98_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB98.


Definition m338_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 24) 31 0.

(** CSR 0x338 : mhpmevent24 bits 31..0 *)
Lemma m338_read : read_CSR (Ox"338") = (hpmidx_from_bits (('b"11000") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m338_hRead (st: sstate) : run (read_CSR (Ox"338")) st = Some (m338_rdv st, st).
Proof. rewrite m338_read. reflexivity. Qed.
Lemma m338_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"338") v) st = Some (Ok (m338_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m338_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"338") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m338_ext (acc: CSRAccessType) : ext_check_CSR (Ox"338") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m338_lookup : Spec.CSR.lookupCSR 824 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m338_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 824 8 10)))
    (andb (Z.eqb (bitSlice 824 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 824)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m338_n344 : eq_vec (Ox"338" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m338_n144 : eq_vec (Ox"338" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m338_wcb (st: sstate) v : run (csr_id_write_callback (Ox"338") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m338_rcb (st: sstate) v : run (csr_id_read_callback (Ox"338") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I338.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m338_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m338_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_338_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"338") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 824))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"338") 824 Spec.CSR.InvalidCSR m338_rdv (fun (st: sstate) (_: mword 32) => m338_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m338_hRead m338_hWrite m338_check m338_ext m338_wcb m338_rcb m338_n344 m338_n144 m338_lookup m338_hGet m338_hSet m338_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_338_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"338") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 824))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"338") 824 Spec.CSR.InvalidCSR m338_rdv (fun (st: sstate) (_: mword 32) => m338_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m338_hRead m338_hWrite m338_check m338_ext m338_wcb m338_rcb m338_n344 m338_n144 m338_lookup m338_hGet m338_hSet m338_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I338.


Definition mB19_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 25) 31 0.

(** CSR 0xB19 : mhpmcounter25 bits 31..0 *)
Lemma mB19_read : read_CSR (Ox"B19") = (hpmidx_from_bits (('b"11001") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB19_hRead (st: sstate) : run (read_CSR (Ox"B19")) st = Some (mB19_rdv st, st).
Proof. rewrite mB19_read. reflexivity. Qed.
Lemma mB19_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B19") v) st = Some (Ok (mB19_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB19_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B19") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB19_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B19") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB19_lookup : Spec.CSR.lookupCSR 2841 = Spec.CSR.MHPMCounter25.
Proof. vm_compute. reflexivity. Qed.
Lemma mB19_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2841 8 10)))
    (andb (Z.eqb (bitSlice 2841 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2841)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB19_n344 : eq_vec (Ox"B19" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB19_n144 : eq_vec (Ox"B19" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB19_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B19") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB19_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B19") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB19.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB19_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter25) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB19_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter25 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B19_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B19") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2841))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B19") 2841 Spec.CSR.MHPMCounter25 mB19_rdv (fun (st: sstate) (_: mword 32) => mB19_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB19_hRead mB19_hWrite mB19_check mB19_ext mB19_wcb mB19_rcb mB19_n344 mB19_n144 mB19_lookup mB19_hGet mB19_hSet mB19_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B19_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B19") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2841))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B19") 2841 Spec.CSR.MHPMCounter25 mB19_rdv (fun (st: sstate) (_: mword 32) => mB19_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB19_hRead mB19_hWrite mB19_check mB19_ext mB19_wcb mB19_rcb mB19_n344 mB19_n144 mB19_lookup mB19_hGet mB19_hSet mB19_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB19.


Definition mB99_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 25) 63 32.

(** CSR 0xB99 : mhpmcounter25 bits 63..32 (mhpmcounterh25) *)
Lemma mB99_read : read_CSR (Ox"B99") = (hpmidx_from_bits (('b"11001") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB99_hRead (st: sstate) : run (read_CSR (Ox"B99")) st = Some (mB99_rdv st, st).
Proof. rewrite mB99_read. reflexivity. Qed.
Lemma mB99_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B99") v) st = Some (Ok (mB99_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB99_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B99") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB99_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B99") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB99_lookup : Spec.CSR.lookupCSR 2969 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB99_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2969 8 10)))
    (andb (Z.eqb (bitSlice 2969 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2969)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB99_n344 : eq_vec (Ox"B99" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB99_n144 : eq_vec (Ox"B99" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB99_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B99") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB99_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B99") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB99.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB99_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB99_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B99_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B99") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2969))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B99") 2969 Spec.CSR.InvalidCSR mB99_rdv (fun (st: sstate) (_: mword 32) => mB99_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB99_hRead mB99_hWrite mB99_check mB99_ext mB99_wcb mB99_rcb mB99_n344 mB99_n144 mB99_lookup mB99_hGet mB99_hSet mB99_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B99_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B99") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2969))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B99") 2969 Spec.CSR.InvalidCSR mB99_rdv (fun (st: sstate) (_: mword 32) => mB99_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB99_hRead mB99_hWrite mB99_check mB99_ext mB99_wcb mB99_rcb mB99_n344 mB99_n144 mB99_lookup mB99_hGet mB99_hSet mB99_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB99.


Definition m339_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 25) 31 0.

(** CSR 0x339 : mhpmevent25 bits 31..0 *)
Lemma m339_read : read_CSR (Ox"339") = (hpmidx_from_bits (('b"11001") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m339_hRead (st: sstate) : run (read_CSR (Ox"339")) st = Some (m339_rdv st, st).
Proof. rewrite m339_read. reflexivity. Qed.
Lemma m339_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"339") v) st = Some (Ok (m339_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m339_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"339") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m339_ext (acc: CSRAccessType) : ext_check_CSR (Ox"339") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m339_lookup : Spec.CSR.lookupCSR 825 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m339_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 825 8 10)))
    (andb (Z.eqb (bitSlice 825 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 825)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m339_n344 : eq_vec (Ox"339" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m339_n144 : eq_vec (Ox"339" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m339_wcb (st: sstate) v : run (csr_id_write_callback (Ox"339") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m339_rcb (st: sstate) v : run (csr_id_read_callback (Ox"339") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I339.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m339_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m339_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_339_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"339") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 825))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"339") 825 Spec.CSR.InvalidCSR m339_rdv (fun (st: sstate) (_: mword 32) => m339_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m339_hRead m339_hWrite m339_check m339_ext m339_wcb m339_rcb m339_n344 m339_n144 m339_lookup m339_hGet m339_hSet m339_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_339_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"339") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 825))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"339") 825 Spec.CSR.InvalidCSR m339_rdv (fun (st: sstate) (_: mword 32) => m339_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m339_hRead m339_hWrite m339_check m339_ext m339_wcb m339_rcb m339_n344 m339_n144 m339_lookup m339_hGet m339_hSet m339_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I339.


Definition mB1A_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 26) 31 0.

(** CSR 0xB1A : mhpmcounter26 bits 31..0 *)
Lemma mB1A_read : read_CSR (Ox"B1A") = (hpmidx_from_bits (('b"11010") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB1A_hRead (st: sstate) : run (read_CSR (Ox"B1A")) st = Some (mB1A_rdv st, st).
Proof. rewrite mB1A_read. reflexivity. Qed.
Lemma mB1A_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B1A") v) st = Some (Ok (mB1A_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB1A_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B1A") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB1A_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B1A") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB1A_lookup : Spec.CSR.lookupCSR 2842 = Spec.CSR.MHPMCounter26.
Proof. vm_compute. reflexivity. Qed.
Lemma mB1A_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2842 8 10)))
    (andb (Z.eqb (bitSlice 2842 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2842)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB1A_n344 : eq_vec (Ox"B1A" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB1A_n144 : eq_vec (Ox"B1A" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB1A_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B1A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB1A_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B1A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB1A.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB1A_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter26) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB1A_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter26 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B1A_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B1A") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2842))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B1A") 2842 Spec.CSR.MHPMCounter26 mB1A_rdv (fun (st: sstate) (_: mword 32) => mB1A_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB1A_hRead mB1A_hWrite mB1A_check mB1A_ext mB1A_wcb mB1A_rcb mB1A_n344 mB1A_n144 mB1A_lookup mB1A_hGet mB1A_hSet mB1A_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B1A_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B1A") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2842))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B1A") 2842 Spec.CSR.MHPMCounter26 mB1A_rdv (fun (st: sstate) (_: mword 32) => mB1A_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB1A_hRead mB1A_hWrite mB1A_check mB1A_ext mB1A_wcb mB1A_rcb mB1A_n344 mB1A_n144 mB1A_lookup mB1A_hGet mB1A_hSet mB1A_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB1A.


Definition mB9A_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 26) 63 32.

(** CSR 0xB9A : mhpmcounter26 bits 63..32 (mhpmcounterh26) *)
Lemma mB9A_read : read_CSR (Ox"B9A") = (hpmidx_from_bits (('b"11010") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB9A_hRead (st: sstate) : run (read_CSR (Ox"B9A")) st = Some (mB9A_rdv st, st).
Proof. rewrite mB9A_read. reflexivity. Qed.
Lemma mB9A_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B9A") v) st = Some (Ok (mB9A_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB9A_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B9A") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB9A_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B9A") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB9A_lookup : Spec.CSR.lookupCSR 2970 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB9A_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2970 8 10)))
    (andb (Z.eqb (bitSlice 2970 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2970)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB9A_n344 : eq_vec (Ox"B9A" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB9A_n144 : eq_vec (Ox"B9A" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB9A_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B9A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB9A_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B9A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB9A.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB9A_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB9A_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B9A_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B9A") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2970))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B9A") 2970 Spec.CSR.InvalidCSR mB9A_rdv (fun (st: sstate) (_: mword 32) => mB9A_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB9A_hRead mB9A_hWrite mB9A_check mB9A_ext mB9A_wcb mB9A_rcb mB9A_n344 mB9A_n144 mB9A_lookup mB9A_hGet mB9A_hSet mB9A_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B9A_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B9A") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2970))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B9A") 2970 Spec.CSR.InvalidCSR mB9A_rdv (fun (st: sstate) (_: mword 32) => mB9A_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB9A_hRead mB9A_hWrite mB9A_check mB9A_ext mB9A_wcb mB9A_rcb mB9A_n344 mB9A_n144 mB9A_lookup mB9A_hGet mB9A_hSet mB9A_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB9A.


Definition m33A_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 26) 31 0.

(** CSR 0x33A : mhpmevent26 bits 31..0 *)
Lemma m33A_read : read_CSR (Ox"33A") = (hpmidx_from_bits (('b"11010") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m33A_hRead (st: sstate) : run (read_CSR (Ox"33A")) st = Some (m33A_rdv st, st).
Proof. rewrite m33A_read. reflexivity. Qed.
Lemma m33A_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"33A") v) st = Some (Ok (m33A_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m33A_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"33A") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m33A_ext (acc: CSRAccessType) : ext_check_CSR (Ox"33A") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m33A_lookup : Spec.CSR.lookupCSR 826 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m33A_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 826 8 10)))
    (andb (Z.eqb (bitSlice 826 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 826)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m33A_n344 : eq_vec (Ox"33A" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m33A_n144 : eq_vec (Ox"33A" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m33A_wcb (st: sstate) v : run (csr_id_write_callback (Ox"33A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m33A_rcb (st: sstate) v : run (csr_id_read_callback (Ox"33A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I33A.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m33A_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m33A_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_33A_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"33A") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 826))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"33A") 826 Spec.CSR.InvalidCSR m33A_rdv (fun (st: sstate) (_: mword 32) => m33A_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m33A_hRead m33A_hWrite m33A_check m33A_ext m33A_wcb m33A_rcb m33A_n344 m33A_n144 m33A_lookup m33A_hGet m33A_hSet m33A_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_33A_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"33A") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 826))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"33A") 826 Spec.CSR.InvalidCSR m33A_rdv (fun (st: sstate) (_: mword 32) => m33A_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m33A_hRead m33A_hWrite m33A_check m33A_ext m33A_wcb m33A_rcb m33A_n344 m33A_n144 m33A_lookup m33A_hGet m33A_hSet m33A_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I33A.


Definition mB1B_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 27) 31 0.

(** CSR 0xB1B : mhpmcounter27 bits 31..0 *)
Lemma mB1B_read : read_CSR (Ox"B1B") = (hpmidx_from_bits (('b"11011") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB1B_hRead (st: sstate) : run (read_CSR (Ox"B1B")) st = Some (mB1B_rdv st, st).
Proof. rewrite mB1B_read. reflexivity. Qed.
Lemma mB1B_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B1B") v) st = Some (Ok (mB1B_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB1B_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B1B") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB1B_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B1B") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB1B_lookup : Spec.CSR.lookupCSR 2843 = Spec.CSR.MHPMCounter27.
Proof. vm_compute. reflexivity. Qed.
Lemma mB1B_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2843 8 10)))
    (andb (Z.eqb (bitSlice 2843 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2843)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB1B_n344 : eq_vec (Ox"B1B" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB1B_n144 : eq_vec (Ox"B1B" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB1B_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B1B") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB1B_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B1B") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB1B.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB1B_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter27) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB1B_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter27 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B1B_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B1B") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2843))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B1B") 2843 Spec.CSR.MHPMCounter27 mB1B_rdv (fun (st: sstate) (_: mword 32) => mB1B_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB1B_hRead mB1B_hWrite mB1B_check mB1B_ext mB1B_wcb mB1B_rcb mB1B_n344 mB1B_n144 mB1B_lookup mB1B_hGet mB1B_hSet mB1B_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B1B_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B1B") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2843))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B1B") 2843 Spec.CSR.MHPMCounter27 mB1B_rdv (fun (st: sstate) (_: mword 32) => mB1B_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB1B_hRead mB1B_hWrite mB1B_check mB1B_ext mB1B_wcb mB1B_rcb mB1B_n344 mB1B_n144 mB1B_lookup mB1B_hGet mB1B_hSet mB1B_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB1B.


Definition mB9B_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 27) 63 32.

(** CSR 0xB9B : mhpmcounter27 bits 63..32 (mhpmcounterh27) *)
Lemma mB9B_read : read_CSR (Ox"B9B") = (hpmidx_from_bits (('b"11011") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB9B_hRead (st: sstate) : run (read_CSR (Ox"B9B")) st = Some (mB9B_rdv st, st).
Proof. rewrite mB9B_read. reflexivity. Qed.
Lemma mB9B_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B9B") v) st = Some (Ok (mB9B_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB9B_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B9B") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB9B_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B9B") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB9B_lookup : Spec.CSR.lookupCSR 2971 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB9B_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2971 8 10)))
    (andb (Z.eqb (bitSlice 2971 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2971)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB9B_n344 : eq_vec (Ox"B9B" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB9B_n144 : eq_vec (Ox"B9B" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB9B_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B9B") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB9B_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B9B") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB9B.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB9B_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB9B_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B9B_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B9B") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2971))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B9B") 2971 Spec.CSR.InvalidCSR mB9B_rdv (fun (st: sstate) (_: mword 32) => mB9B_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB9B_hRead mB9B_hWrite mB9B_check mB9B_ext mB9B_wcb mB9B_rcb mB9B_n344 mB9B_n144 mB9B_lookup mB9B_hGet mB9B_hSet mB9B_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B9B_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B9B") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2971))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B9B") 2971 Spec.CSR.InvalidCSR mB9B_rdv (fun (st: sstate) (_: mword 32) => mB9B_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB9B_hRead mB9B_hWrite mB9B_check mB9B_ext mB9B_wcb mB9B_rcb mB9B_n344 mB9B_n144 mB9B_lookup mB9B_hGet mB9B_hSet mB9B_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB9B.


Definition m33B_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 27) 31 0.

(** CSR 0x33B : mhpmevent27 bits 31..0 *)
Lemma m33B_read : read_CSR (Ox"33B") = (hpmidx_from_bits (('b"11011") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m33B_hRead (st: sstate) : run (read_CSR (Ox"33B")) st = Some (m33B_rdv st, st).
Proof. rewrite m33B_read. reflexivity. Qed.
Lemma m33B_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"33B") v) st = Some (Ok (m33B_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m33B_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"33B") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m33B_ext (acc: CSRAccessType) : ext_check_CSR (Ox"33B") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m33B_lookup : Spec.CSR.lookupCSR 827 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m33B_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 827 8 10)))
    (andb (Z.eqb (bitSlice 827 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 827)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m33B_n344 : eq_vec (Ox"33B" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m33B_n144 : eq_vec (Ox"33B" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m33B_wcb (st: sstate) v : run (csr_id_write_callback (Ox"33B") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m33B_rcb (st: sstate) v : run (csr_id_read_callback (Ox"33B") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I33B.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m33B_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m33B_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_33B_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"33B") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 827))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"33B") 827 Spec.CSR.InvalidCSR m33B_rdv (fun (st: sstate) (_: mword 32) => m33B_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m33B_hRead m33B_hWrite m33B_check m33B_ext m33B_wcb m33B_rcb m33B_n344 m33B_n144 m33B_lookup m33B_hGet m33B_hSet m33B_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_33B_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"33B") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 827))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"33B") 827 Spec.CSR.InvalidCSR m33B_rdv (fun (st: sstate) (_: mword 32) => m33B_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m33B_hRead m33B_hWrite m33B_check m33B_ext m33B_wcb m33B_rcb m33B_n344 m33B_n144 m33B_lookup m33B_hGet m33B_hSet m33B_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I33B.


Definition mB1C_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 28) 31 0.

(** CSR 0xB1C : mhpmcounter28 bits 31..0 *)
Lemma mB1C_read : read_CSR (Ox"B1C") = (hpmidx_from_bits (('b"11100") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB1C_hRead (st: sstate) : run (read_CSR (Ox"B1C")) st = Some (mB1C_rdv st, st).
Proof. rewrite mB1C_read. reflexivity. Qed.
Lemma mB1C_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B1C") v) st = Some (Ok (mB1C_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB1C_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B1C") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB1C_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B1C") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB1C_lookup : Spec.CSR.lookupCSR 2844 = Spec.CSR.MHPMCounter28.
Proof. vm_compute. reflexivity. Qed.
Lemma mB1C_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2844 8 10)))
    (andb (Z.eqb (bitSlice 2844 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2844)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB1C_n344 : eq_vec (Ox"B1C" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB1C_n144 : eq_vec (Ox"B1C" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB1C_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B1C") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB1C_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B1C") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB1C.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB1C_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter28) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB1C_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter28 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B1C_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B1C") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2844))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B1C") 2844 Spec.CSR.MHPMCounter28 mB1C_rdv (fun (st: sstate) (_: mword 32) => mB1C_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB1C_hRead mB1C_hWrite mB1C_check mB1C_ext mB1C_wcb mB1C_rcb mB1C_n344 mB1C_n144 mB1C_lookup mB1C_hGet mB1C_hSet mB1C_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B1C_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B1C") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2844))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B1C") 2844 Spec.CSR.MHPMCounter28 mB1C_rdv (fun (st: sstate) (_: mword 32) => mB1C_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB1C_hRead mB1C_hWrite mB1C_check mB1C_ext mB1C_wcb mB1C_rcb mB1C_n344 mB1C_n144 mB1C_lookup mB1C_hGet mB1C_hSet mB1C_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB1C.


Definition mB9C_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 28) 63 32.

(** CSR 0xB9C : mhpmcounter28 bits 63..32 (mhpmcounterh28) *)
Lemma mB9C_read : read_CSR (Ox"B9C") = (hpmidx_from_bits (('b"11100") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB9C_hRead (st: sstate) : run (read_CSR (Ox"B9C")) st = Some (mB9C_rdv st, st).
Proof. rewrite mB9C_read. reflexivity. Qed.
Lemma mB9C_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B9C") v) st = Some (Ok (mB9C_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB9C_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B9C") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB9C_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B9C") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB9C_lookup : Spec.CSR.lookupCSR 2972 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB9C_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2972 8 10)))
    (andb (Z.eqb (bitSlice 2972 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2972)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB9C_n344 : eq_vec (Ox"B9C" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB9C_n144 : eq_vec (Ox"B9C" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB9C_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B9C") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB9C_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B9C") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB9C.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB9C_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB9C_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B9C_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B9C") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2972))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B9C") 2972 Spec.CSR.InvalidCSR mB9C_rdv (fun (st: sstate) (_: mword 32) => mB9C_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB9C_hRead mB9C_hWrite mB9C_check mB9C_ext mB9C_wcb mB9C_rcb mB9C_n344 mB9C_n144 mB9C_lookup mB9C_hGet mB9C_hSet mB9C_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B9C_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B9C") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2972))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B9C") 2972 Spec.CSR.InvalidCSR mB9C_rdv (fun (st: sstate) (_: mword 32) => mB9C_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB9C_hRead mB9C_hWrite mB9C_check mB9C_ext mB9C_wcb mB9C_rcb mB9C_n344 mB9C_n144 mB9C_lookup mB9C_hGet mB9C_hSet mB9C_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB9C.


Definition m33C_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 28) 31 0.

(** CSR 0x33C : mhpmevent28 bits 31..0 *)
Lemma m33C_read : read_CSR (Ox"33C") = (hpmidx_from_bits (('b"11100") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m33C_hRead (st: sstate) : run (read_CSR (Ox"33C")) st = Some (m33C_rdv st, st).
Proof. rewrite m33C_read. reflexivity. Qed.
Lemma m33C_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"33C") v) st = Some (Ok (m33C_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m33C_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"33C") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m33C_ext (acc: CSRAccessType) : ext_check_CSR (Ox"33C") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m33C_lookup : Spec.CSR.lookupCSR 828 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m33C_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 828 8 10)))
    (andb (Z.eqb (bitSlice 828 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 828)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m33C_n344 : eq_vec (Ox"33C" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m33C_n144 : eq_vec (Ox"33C" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m33C_wcb (st: sstate) v : run (csr_id_write_callback (Ox"33C") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m33C_rcb (st: sstate) v : run (csr_id_read_callback (Ox"33C") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I33C.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m33C_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m33C_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_33C_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"33C") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 828))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"33C") 828 Spec.CSR.InvalidCSR m33C_rdv (fun (st: sstate) (_: mword 32) => m33C_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m33C_hRead m33C_hWrite m33C_check m33C_ext m33C_wcb m33C_rcb m33C_n344 m33C_n144 m33C_lookup m33C_hGet m33C_hSet m33C_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_33C_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"33C") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 828))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"33C") 828 Spec.CSR.InvalidCSR m33C_rdv (fun (st: sstate) (_: mword 32) => m33C_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m33C_hRead m33C_hWrite m33C_check m33C_ext m33C_wcb m33C_rcb m33C_n344 m33C_n144 m33C_lookup m33C_hGet m33C_hSet m33C_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I33C.


Definition mB1D_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 29) 31 0.

(** CSR 0xB1D : mhpmcounter29 bits 31..0 *)
Lemma mB1D_read : read_CSR (Ox"B1D") = (hpmidx_from_bits (('b"11101") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB1D_hRead (st: sstate) : run (read_CSR (Ox"B1D")) st = Some (mB1D_rdv st, st).
Proof. rewrite mB1D_read. reflexivity. Qed.
Lemma mB1D_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B1D") v) st = Some (Ok (mB1D_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB1D_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B1D") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB1D_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B1D") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB1D_lookup : Spec.CSR.lookupCSR 2845 = Spec.CSR.MHPMCounter29.
Proof. vm_compute. reflexivity. Qed.
Lemma mB1D_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2845 8 10)))
    (andb (Z.eqb (bitSlice 2845 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2845)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB1D_n344 : eq_vec (Ox"B1D" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB1D_n144 : eq_vec (Ox"B1D" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB1D_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B1D") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB1D_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B1D") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB1D.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB1D_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter29) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB1D_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter29 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B1D_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B1D") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2845))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B1D") 2845 Spec.CSR.MHPMCounter29 mB1D_rdv (fun (st: sstate) (_: mword 32) => mB1D_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB1D_hRead mB1D_hWrite mB1D_check mB1D_ext mB1D_wcb mB1D_rcb mB1D_n344 mB1D_n144 mB1D_lookup mB1D_hGet mB1D_hSet mB1D_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B1D_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B1D") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2845))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B1D") 2845 Spec.CSR.MHPMCounter29 mB1D_rdv (fun (st: sstate) (_: mword 32) => mB1D_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB1D_hRead mB1D_hWrite mB1D_check mB1D_ext mB1D_wcb mB1D_rcb mB1D_n344 mB1D_n144 mB1D_lookup mB1D_hGet mB1D_hSet mB1D_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB1D.


Definition mB9D_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 29) 63 32.

(** CSR 0xB9D : mhpmcounter29 bits 63..32 (mhpmcounterh29) *)
Lemma mB9D_read : read_CSR (Ox"B9D") = (hpmidx_from_bits (('b"11101") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB9D_hRead (st: sstate) : run (read_CSR (Ox"B9D")) st = Some (mB9D_rdv st, st).
Proof. rewrite mB9D_read. reflexivity. Qed.
Lemma mB9D_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B9D") v) st = Some (Ok (mB9D_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB9D_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B9D") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB9D_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B9D") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB9D_lookup : Spec.CSR.lookupCSR 2973 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB9D_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2973 8 10)))
    (andb (Z.eqb (bitSlice 2973 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2973)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB9D_n344 : eq_vec (Ox"B9D" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB9D_n144 : eq_vec (Ox"B9D" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB9D_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B9D") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB9D_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B9D") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB9D.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB9D_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB9D_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B9D_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B9D") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2973))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B9D") 2973 Spec.CSR.InvalidCSR mB9D_rdv (fun (st: sstate) (_: mword 32) => mB9D_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB9D_hRead mB9D_hWrite mB9D_check mB9D_ext mB9D_wcb mB9D_rcb mB9D_n344 mB9D_n144 mB9D_lookup mB9D_hGet mB9D_hSet mB9D_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B9D_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B9D") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2973))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B9D") 2973 Spec.CSR.InvalidCSR mB9D_rdv (fun (st: sstate) (_: mword 32) => mB9D_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB9D_hRead mB9D_hWrite mB9D_check mB9D_ext mB9D_wcb mB9D_rcb mB9D_n344 mB9D_n144 mB9D_lookup mB9D_hGet mB9D_hSet mB9D_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB9D.


Definition m33D_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 29) 31 0.

(** CSR 0x33D : mhpmevent29 bits 31..0 *)
Lemma m33D_read : read_CSR (Ox"33D") = (hpmidx_from_bits (('b"11101") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m33D_hRead (st: sstate) : run (read_CSR (Ox"33D")) st = Some (m33D_rdv st, st).
Proof. rewrite m33D_read. reflexivity. Qed.
Lemma m33D_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"33D") v) st = Some (Ok (m33D_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m33D_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"33D") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m33D_ext (acc: CSRAccessType) : ext_check_CSR (Ox"33D") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m33D_lookup : Spec.CSR.lookupCSR 829 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m33D_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 829 8 10)))
    (andb (Z.eqb (bitSlice 829 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 829)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m33D_n344 : eq_vec (Ox"33D" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m33D_n144 : eq_vec (Ox"33D" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m33D_wcb (st: sstate) v : run (csr_id_write_callback (Ox"33D") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m33D_rcb (st: sstate) v : run (csr_id_read_callback (Ox"33D") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I33D.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m33D_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m33D_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_33D_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"33D") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 829))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"33D") 829 Spec.CSR.InvalidCSR m33D_rdv (fun (st: sstate) (_: mword 32) => m33D_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m33D_hRead m33D_hWrite m33D_check m33D_ext m33D_wcb m33D_rcb m33D_n344 m33D_n144 m33D_lookup m33D_hGet m33D_hSet m33D_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_33D_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"33D") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 829))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"33D") 829 Spec.CSR.InvalidCSR m33D_rdv (fun (st: sstate) (_: mword 32) => m33D_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m33D_hRead m33D_hWrite m33D_check m33D_ext m33D_wcb m33D_rcb m33D_n344 m33D_n144 m33D_lookup m33D_hGet m33D_hSet m33D_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I33D.


Definition mB1E_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 30) 31 0.

(** CSR 0xB1E : mhpmcounter30 bits 31..0 *)
Lemma mB1E_read : read_CSR (Ox"B1E") = (hpmidx_from_bits (('b"11110") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB1E_hRead (st: sstate) : run (read_CSR (Ox"B1E")) st = Some (mB1E_rdv st, st).
Proof. rewrite mB1E_read. reflexivity. Qed.
Lemma mB1E_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B1E") v) st = Some (Ok (mB1E_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB1E_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B1E") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB1E_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B1E") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB1E_lookup : Spec.CSR.lookupCSR 2846 = Spec.CSR.MHPMCounter30.
Proof. vm_compute. reflexivity. Qed.
Lemma mB1E_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2846 8 10)))
    (andb (Z.eqb (bitSlice 2846 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2846)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB1E_n344 : eq_vec (Ox"B1E" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB1E_n144 : eq_vec (Ox"B1E" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB1E_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B1E") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB1E_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B1E") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB1E.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB1E_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter30) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB1E_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter30 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B1E_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B1E") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2846))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B1E") 2846 Spec.CSR.MHPMCounter30 mB1E_rdv (fun (st: sstate) (_: mword 32) => mB1E_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB1E_hRead mB1E_hWrite mB1E_check mB1E_ext mB1E_wcb mB1E_rcb mB1E_n344 mB1E_n144 mB1E_lookup mB1E_hGet mB1E_hSet mB1E_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B1E_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B1E") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2846))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B1E") 2846 Spec.CSR.MHPMCounter30 mB1E_rdv (fun (st: sstate) (_: mword 32) => mB1E_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB1E_hRead mB1E_hWrite mB1E_check mB1E_ext mB1E_wcb mB1E_rcb mB1E_n344 mB1E_n144 mB1E_lookup mB1E_hGet mB1E_hSet mB1E_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB1E.


Definition mB9E_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 30) 63 32.

(** CSR 0xB9E : mhpmcounter30 bits 63..32 (mhpmcounterh30) *)
Lemma mB9E_read : read_CSR (Ox"B9E") = (hpmidx_from_bits (('b"11110") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB9E_hRead (st: sstate) : run (read_CSR (Ox"B9E")) st = Some (mB9E_rdv st, st).
Proof. rewrite mB9E_read. reflexivity. Qed.
Lemma mB9E_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B9E") v) st = Some (Ok (mB9E_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB9E_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B9E") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB9E_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B9E") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB9E_lookup : Spec.CSR.lookupCSR 2974 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB9E_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2974 8 10)))
    (andb (Z.eqb (bitSlice 2974 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2974)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB9E_n344 : eq_vec (Ox"B9E" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB9E_n144 : eq_vec (Ox"B9E" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB9E_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B9E") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB9E_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B9E") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB9E.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB9E_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB9E_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B9E_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B9E") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2974))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B9E") 2974 Spec.CSR.InvalidCSR mB9E_rdv (fun (st: sstate) (_: mword 32) => mB9E_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB9E_hRead mB9E_hWrite mB9E_check mB9E_ext mB9E_wcb mB9E_rcb mB9E_n344 mB9E_n144 mB9E_lookup mB9E_hGet mB9E_hSet mB9E_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B9E_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B9E") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2974))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B9E") 2974 Spec.CSR.InvalidCSR mB9E_rdv (fun (st: sstate) (_: mword 32) => mB9E_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB9E_hRead mB9E_hWrite mB9E_check mB9E_ext mB9E_wcb mB9E_rcb mB9E_n344 mB9E_n144 mB9E_lookup mB9E_hGet mB9E_hSet mB9E_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB9E.


Definition m33E_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 30) 31 0.

(** CSR 0x33E : mhpmevent30 bits 31..0 *)
Lemma m33E_read : read_CSR (Ox"33E") = (hpmidx_from_bits (('b"11110") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m33E_hRead (st: sstate) : run (read_CSR (Ox"33E")) st = Some (m33E_rdv st, st).
Proof. rewrite m33E_read. reflexivity. Qed.
Lemma m33E_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"33E") v) st = Some (Ok (m33E_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m33E_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"33E") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m33E_ext (acc: CSRAccessType) : ext_check_CSR (Ox"33E") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m33E_lookup : Spec.CSR.lookupCSR 830 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m33E_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 830 8 10)))
    (andb (Z.eqb (bitSlice 830 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 830)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m33E_n344 : eq_vec (Ox"33E" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m33E_n144 : eq_vec (Ox"33E" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m33E_wcb (st: sstate) v : run (csr_id_write_callback (Ox"33E") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m33E_rcb (st: sstate) v : run (csr_id_read_callback (Ox"33E") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I33E.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m33E_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m33E_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_33E_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"33E") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 830))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"33E") 830 Spec.CSR.InvalidCSR m33E_rdv (fun (st: sstate) (_: mword 32) => m33E_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m33E_hRead m33E_hWrite m33E_check m33E_ext m33E_wcb m33E_rcb m33E_n344 m33E_n144 m33E_lookup m33E_hGet m33E_hSet m33E_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_33E_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"33E") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 830))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"33E") 830 Spec.CSR.InvalidCSR m33E_rdv (fun (st: sstate) (_: mword 32) => m33E_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m33E_hRead m33E_hWrite m33E_check m33E_ext m33E_wcb m33E_rcb m33E_n344 m33E_n144 m33E_lookup m33E_hGet m33E_hSet m33E_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I33E.


Definition mB1F_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 31) 31 0.

(** CSR 0xB1F : mhpmcounter31 bits 31..0 *)
Lemma mB1F_read : read_CSR (Ox"B1F") = (hpmidx_from_bits (('b"11111") : mword 5) >>= fun w => read_mhpmcounter w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB1F_hRead (st: sstate) : run (read_CSR (Ox"B1F")) st = Some (mB1F_rdv st, st).
Proof. rewrite mB1F_read. reflexivity. Qed.
Lemma mB1F_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B1F") v) st = Some (Ok (mB1F_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB1F_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B1F") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB1F_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B1F") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB1F_lookup : Spec.CSR.lookupCSR 2847 = Spec.CSR.MHPMCounter31.
Proof. vm_compute. reflexivity. Qed.
Lemma mB1F_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2847 8 10)))
    (andb (Z.eqb (bitSlice 2847 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2847)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB1F_n344 : eq_vec (Ox"B1F" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB1F_n144 : eq_vec (Ox"B1F" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB1F_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B1F") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB1F_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B1F") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB1F.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB1F_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MHPMCounter31) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB1F_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MHPMCounter31 v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B1F_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B1F") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2847))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B1F") 2847 Spec.CSR.MHPMCounter31 mB1F_rdv (fun (st: sstate) (_: mword 32) => mB1F_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB1F_hRead mB1F_hWrite mB1F_check mB1F_ext mB1F_wcb mB1F_rcb mB1F_n344 mB1F_n144 mB1F_lookup mB1F_hGet mB1F_hSet mB1F_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B1F_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B1F") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2847))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B1F") 2847 Spec.CSR.MHPMCounter31 mB1F_rdv (fun (st: sstate) (_: mword 32) => mB1F_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB1F_hRead mB1F_hWrite mB1F_check mB1F_ext mB1F_wcb mB1F_rcb mB1F_n344 mB1F_n144 mB1F_lookup mB1F_hGet mB1F_hSet mB1F_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB1F.


Definition mB9F_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmcounter) 31) 63 32.

(** CSR 0xB9F : mhpmcounter31 bits 63..32 (mhpmcounterh31) *)
Lemma mB9F_read : read_CSR (Ox"B9F") = (hpmidx_from_bits (('b"11111") : mword 5) >>= fun w => read_mhpmcounterh w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB9F_hRead (st: sstate) : run (read_CSR (Ox"B9F")) st = Some (mB9F_rdv st, st).
Proof. rewrite mB9F_read. reflexivity. Qed.
Lemma mB9F_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B9F") v) st = Some (Ok (mB9F_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB9F_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B9F") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB9F_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B9F") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB9F_lookup : Spec.CSR.lookupCSR 2975 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB9F_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2975 8 10)))
    (andb (Z.eqb (bitSlice 2975 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2975)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB9F_n344 : eq_vec (Ox"B9F" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB9F_n144 : eq_vec (Ox"B9F" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB9F_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B9F") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB9F_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B9F") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB9F.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB9F_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB9F_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B9F_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B9F") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2975))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B9F") 2975 Spec.CSR.InvalidCSR mB9F_rdv (fun (st: sstate) (_: mword 32) => mB9F_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB9F_hRead mB9F_hWrite mB9F_check mB9F_ext mB9F_wcb mB9F_rcb mB9F_n344 mB9F_n144 mB9F_lookup mB9F_hGet mB9F_hSet mB9F_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B9F_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B9F") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2975))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B9F") 2975 Spec.CSR.InvalidCSR mB9F_rdv (fun (st: sstate) (_: mword 32) => mB9F_rdv st) (fun (st: sstate) (_: mword 32) => st)
      mB9F_hRead mB9F_hWrite mB9F_check mB9F_ext mB9F_wcb mB9F_rcb mB9F_n344 mB9F_n144 mB9F_lookup mB9F_hGet mB9F_hSet mB9F_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End IB9F.


Definition m33F_rdv (st: sstate) : mword 32 := subrange_vec_dec (vec_access_dec (st mhpmevent) 31) 31 0.

(** CSR 0x33F : mhpmevent31 bits 31..0 *)
Lemma m33F_read : read_CSR (Ox"33F") = (hpmidx_from_bits (('b"11111") : mword 5) >>= fun w => read_mhpmevent w).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m33F_hRead (st: sstate) : run (read_CSR (Ox"33F")) st = Some (m33F_rdv st, st).
Proof. rewrite m33F_read. reflexivity. Qed.
Lemma m33F_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"33F") v) st = Some (Ok (m33F_rdv st), st).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m33F_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"33F") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m33F_ext (acc: CSRAccessType) : ext_check_CSR (Ox"33F") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m33F_lookup : Spec.CSR.lookupCSR 831 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m33F_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 831 8 10)))
    (andb (Z.eqb (bitSlice 831 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 831)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m33F_n344 : eq_vec (Ox"33F" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m33F_n144 : eq_vec (Ox"33F" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m33F_wcb (st: sstate) v : run (csr_id_write_callback (Ox"33F") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m33F_rcb (st: sstate) v : run (csr_id_read_callback (Ox"33F") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I33F.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m33F_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m33F_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_33F_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"33F") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 831))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"33F") 831 Spec.CSR.InvalidCSR m33F_rdv (fun (st: sstate) (_: mword 32) => m33F_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m33F_hRead m33F_hWrite m33F_check m33F_ext m33F_wcb m33F_rcb m33F_n344 m33F_n144 m33F_lookup m33F_hGet m33F_hSet m33F_perm
      (fun st v r Hr => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_33F_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"33F") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 831))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"33F") 831 Spec.CSR.InvalidCSR m33F_rdv (fun (st: sstate) (_: mword 32) => m33F_rdv st) (fun (st: sstate) (_: mword 32) => st)
      m33F_hRead m33F_hWrite m33F_check m33F_ext m33F_wcb m33F_rcb m33F_n344 m33F_n144 m33F_lookup m33F_hGet m33F_hSet m33F_perm
      (fun st v r Hr => eq_refl) op imm rd st s).
  Qed.
End I33F.
