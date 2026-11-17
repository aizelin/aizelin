(** * Conservation de [InvM] par les Zicsr sur pmpcfg1..3 et pmpaddr4..15 (fichier engendré)

    Le modèle Sail ne gère que quatre entrées PMP ([sys_pmp_usable_count] = 4) : [pmpWriteCfgReg n] pour [n] de 1 à 3 et [pmpWriteAddrReg n] pour
    [n] de 4 à 15 ne changent rien ; la spécification n'a pas de champ pour ces CSR ([lookupCSR] rend [InvalidCSR], lecture 0, écriture ignorée).
    [InvM_nop_reg] et [InvM_nop_imm] : pour tout CSR dont l'écriture de Sail ne change aucun registre protégé et dont la spécification ignore
    l'écriture, les deux côtés réussissent et [InvM] est conservé ; les instances [InvM_CSR_<hex>_{reg,imm}] couvrent les quinze CSR.
    Fichier engendré par [scripts/sail-gen-inv-nop.py].

    Axiomes : ceux de [SailCsrInst]. *)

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
  Aizelin.Sail.SailMretBits Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailInvTbl Aizelin.Sail.SailInvMisa.
Import Defs.
Local Open Scope Z_scope.

Definition rdvc (c: mword 12) (st: sstate) : mword 32 :=
  match run (read_CSR c) st with Some (x, _) => x | None => zeros' 32 end.

Lemma pmpReadCfg_pure (n: Z) (st: sstate) : exists x, run (pmpReadCfgReg n) st = Some (x, st).
Proof. unfold pmpReadCfgReg. rewrite !run_read_reg_bind. eexists. apply run_ret. Qed.

Lemma pmpReadAddr_pure (n: Z) (st: sstate) : exists x, run (pmpReadAddrReg n) st = Some (x, st).
Proof. unfold pmpReadAddrReg. rewrite !run_read_reg_bind. cbv zeta. eexists. apply run_ret. Qed.

Section Nop.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma nop_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma nop_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma nop_cs_same (op: csrop) (xm: W) (isz: bool) (rd: Z) (s: MPrivMachine) :
    mpcsrs (spec_res (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) op xm isz rd s) = mpcsrs s.
  Proof.
    destruct (spec_res_form (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) op xm isz rd s) as [E|[u E]]; exact E.
  Qed.

  Section Gen.
    Variable c : mword 12.
    Variable cnum : Z.
    Variable rdv : sstate -> mword 32.
    Variable wres : sstate -> mword 32 -> mword 32.
    Variable wst : sstate -> mword 32 -> sstate.
    Hypothesis hRead : forall st, run (read_CSR c) st = Some (rdv st, st).
    Hypothesis hWrite : forall st v, run (write_CSR c v) st = Some (Ok (wres st v), wst st v).
    Hypothesis hCheck : forall acc st, run (check_CSR_result c Machine acc) st = Some (CSR_Check_OK tt, st).
    Hypothesis hExt : forall acc, ext_check_CSR c Machine acc = true.
    Hypothesis hCbW : forall st v, run (csr_id_write_callback c v) st = Some (tt, st).
    Hypothesis hCbR : forall st v, run (csr_id_read_callback c v) st = Some (tt, st).
    Hypothesis hn344 : eq_vec c (Ox"344") = false.
    Hypothesis hn144 : eq_vec c (Ox"144") = false.
    Hypothesis hX : Spec.CSR.lookupCSR cnum = Spec.CSR.InvalidCSR.
    Hypothesis hPerm : forall b, orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice cnum 8 10)))
      (andb (Z.eqb (bitSlice cnum 10 12) 3) b)) (negb (ExecuteCSR.csr_exists cnum)) = false.
    Hypothesis hFr : forall st v r, prot r -> wst st v r = st r.

    Theorem InvM_nop_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
      InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
      exists st' s', run (execute_CSRReg c rs1 rd op) st = Some (RETIRE_SUCCESS, st')
        /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) cnum))) s = ONormal tt s'
        /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
    Proof.
      intros HI Hp Hm.
      pose proof (run_CSRReg_gen c rdv wres wst (fun (_: sstate) (_: mword 32) => True)
        hRead (fun st v _ => hWrite st v) hCheck hExt hCbW hCbR hn344 hn144 rs1 rd op st Hp (fun _ => I)) as R.
      set (st' := csr_res rdv wst op (sget st (ridx rs1)) rd (generic_eq rs1 zreg) st) in *.
      assert (Hps: prot_same st st') by exact (csr_res_ps rdv wst op _ rd _ st (fun v' r Hr => hFr st v' r Hr)).
      refine (ex_intro _ st' (ex_intro _ (spec_res (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) op (MinimalMMIO.getReg (sregs s) (ridx rs1)) (Z.eqb (ridx rs1) 0) (ridx rd) s) (conj R (conj _ (conj _ _))))).
      - destruct op; cbv [csr_ci_reg].
        + rewrite (gen_Csrrw cnum Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX nop_hGet nop_hSet hPerm (ridx rd) (ridx rs1) s Hm). reflexivity.
        + rewrite (gen_Csrrs cnum Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX nop_hGet nop_hSet hPerm (ridx rd) (ridx rs1) s Hm). reflexivity.
        + rewrite (gen_Csrrc cnum Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX nop_hGet nop_hSet hPerm (ridx rd) (ridx rs1) s Hm). reflexivity.
      - rewrite nop_cs_same. exact (invM_noncsr st st' _ Hps HI).
      - rewrite (Hps _ prot_priv). exact Hp.
    Qed.

    Theorem InvM_nop_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
      InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
      exists st' s', run (execute_CSRImm c imm rd op) st = Some (RETIRE_SUCCESS, st')
        /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) cnum))) s = ONormal tt s'
        /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
    Proof.
      intros HI Hp Hm.
      pose proof (run_CSRImm_gen c rdv wres wst (fun (_: sstate) (_: mword 32) => True)
        hRead (fun st v _ => hWrite st v) hCheck hExt hCbW hCbR hn344 hn144 imm rd op st Hp (fun _ => I)) as R.
      set (st' := csr_res rdv wst op (zero_extend' 32 imm) rd (eq_vec imm (zeros' 5)) st) in *.
      assert (Hps: prot_same st st') by exact (csr_res_ps rdv wst op _ rd _ st (fun v' r Hr => hFr st v' r Hr)).
      refine (ex_intro _ st' (ex_intro _ (spec_res (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) op (Zmod.of_Z (2 ^ 32) (uint imm) : W) (Z.eqb (uint imm) 0) (ridx rd) s) (conj R (conj _ (conj _ _))))).
      - destruct op; cbv [csr_ci_imm].
        + rewrite (gen_Csrrwi cnum Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX nop_hGet nop_hSet hPerm (ridx rd) (uint imm) s Hm). reflexivity.
        + rewrite (gen_Csrrsi cnum Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX nop_hGet nop_hSet hPerm (ridx rd) (uint imm) s Hm). reflexivity.
        + rewrite (gen_Csrrci cnum Spec.CSR.InvalidCSR (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX nop_hGet nop_hSet hPerm (ridx rd) (uint imm) s Hm). reflexivity.
      - rewrite nop_cs_same. exact (invM_noncsr st st' _ Hps HI).
      - rewrite (Hps _ prot_priv). exact Hp.
    Qed.
  End Gen.
End Nop.


(** CSR 0x3A1 : pmpcfg1 (entrées 4 à 7 : ignorées par Sail) *)
Lemma m3A1_write (v: mword 32) : write_CSR (Ox"3A1") v = (pmpWriteCfgReg 1 v >> (pmpReadCfgReg 1 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m3A1_read : read_CSR (Ox"3A1") = pmpReadCfgReg 1.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m3A1_nop (v: mword 32) (st: sstate) : run (pmpWriteCfgReg 1 v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m3A1_hRead (st: sstate) : run (read_CSR (Ox"3A1")) st = Some (rdvc (Ox"3A1") st, st).
Proof.
  destruct (pmpReadCfg_pure 1 st) as [x Hx]. unfold rdvc. rewrite m3A1_read, Hx. reflexivity.
Qed.
Lemma m3A1_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"3A1") v) st = Some (Ok (rdvc (Ox"3A1") st), st).
Proof.
  rewrite m3A1_write, run_bind0, m3A1_nop.
  destruct (pmpReadCfg_pure 1 st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m3A1_read, Hx. reflexivity.
Qed.
Lemma m3A1_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3A1") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3A1_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3A1") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3A1_lookup : Spec.CSR.lookupCSR 929 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m3A1_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 929 8 10)))
    (andb (Z.eqb (bitSlice 929 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 929)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3A1_n344 : eq_vec (Ox"3A1" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3A1_n144 : eq_vec (Ox"3A1" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3A1_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3A1") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3A1_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3A1") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I3A1.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_3A1_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"3A1") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 929))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"3A1") 929 (rdvc (Ox"3A1")) (fun st _ => rdvc (Ox"3A1") st) (fun st _ => st)
      m3A1_hRead (fun st v => m3A1_hWrite st v) m3A1_check m3A1_ext m3A1_wcb m3A1_rcb m3A1_n344 m3A1_n144 m3A1_lookup m3A1_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3A1_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"3A1") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 929))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"3A1") 929 (rdvc (Ox"3A1")) (fun st _ => rdvc (Ox"3A1") st) (fun st _ => st)
      m3A1_hRead (fun st v => m3A1_hWrite st v) m3A1_check m3A1_ext m3A1_wcb m3A1_rcb m3A1_n344 m3A1_n144 m3A1_lookup m3A1_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I3A1.


(** CSR 0x3A2 : pmpcfg2 (entrées 8 à 11 : ignorées par Sail) *)
Lemma m3A2_write (v: mword 32) : write_CSR (Ox"3A2") v = (pmpWriteCfgReg 2 v >> (pmpReadCfgReg 2 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m3A2_read : read_CSR (Ox"3A2") = pmpReadCfgReg 2.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m3A2_nop (v: mword 32) (st: sstate) : run (pmpWriteCfgReg 2 v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m3A2_hRead (st: sstate) : run (read_CSR (Ox"3A2")) st = Some (rdvc (Ox"3A2") st, st).
Proof.
  destruct (pmpReadCfg_pure 2 st) as [x Hx]. unfold rdvc. rewrite m3A2_read, Hx. reflexivity.
Qed.
Lemma m3A2_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"3A2") v) st = Some (Ok (rdvc (Ox"3A2") st), st).
Proof.
  rewrite m3A2_write, run_bind0, m3A2_nop.
  destruct (pmpReadCfg_pure 2 st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m3A2_read, Hx. reflexivity.
Qed.
Lemma m3A2_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3A2") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3A2_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3A2") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3A2_lookup : Spec.CSR.lookupCSR 930 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m3A2_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 930 8 10)))
    (andb (Z.eqb (bitSlice 930 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 930)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3A2_n344 : eq_vec (Ox"3A2" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3A2_n144 : eq_vec (Ox"3A2" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3A2_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3A2") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3A2_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3A2") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I3A2.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_3A2_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"3A2") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 930))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"3A2") 930 (rdvc (Ox"3A2")) (fun st _ => rdvc (Ox"3A2") st) (fun st _ => st)
      m3A2_hRead (fun st v => m3A2_hWrite st v) m3A2_check m3A2_ext m3A2_wcb m3A2_rcb m3A2_n344 m3A2_n144 m3A2_lookup m3A2_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3A2_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"3A2") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 930))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"3A2") 930 (rdvc (Ox"3A2")) (fun st _ => rdvc (Ox"3A2") st) (fun st _ => st)
      m3A2_hRead (fun st v => m3A2_hWrite st v) m3A2_check m3A2_ext m3A2_wcb m3A2_rcb m3A2_n344 m3A2_n144 m3A2_lookup m3A2_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I3A2.


(** CSR 0x3A3 : pmpcfg3 (entrées 12 à 15 : ignorées par Sail) *)
Lemma m3A3_write (v: mword 32) : write_CSR (Ox"3A3") v = (pmpWriteCfgReg 3 v >> (pmpReadCfgReg 3 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m3A3_read : read_CSR (Ox"3A3") = pmpReadCfgReg 3.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m3A3_nop (v: mword 32) (st: sstate) : run (pmpWriteCfgReg 3 v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m3A3_hRead (st: sstate) : run (read_CSR (Ox"3A3")) st = Some (rdvc (Ox"3A3") st, st).
Proof.
  destruct (pmpReadCfg_pure 3 st) as [x Hx]. unfold rdvc. rewrite m3A3_read, Hx. reflexivity.
Qed.
Lemma m3A3_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"3A3") v) st = Some (Ok (rdvc (Ox"3A3") st), st).
Proof.
  rewrite m3A3_write, run_bind0, m3A3_nop.
  destruct (pmpReadCfg_pure 3 st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m3A3_read, Hx. reflexivity.
Qed.
Lemma m3A3_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3A3") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3A3_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3A3") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3A3_lookup : Spec.CSR.lookupCSR 931 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m3A3_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 931 8 10)))
    (andb (Z.eqb (bitSlice 931 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 931)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3A3_n344 : eq_vec (Ox"3A3" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3A3_n144 : eq_vec (Ox"3A3" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3A3_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3A3") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3A3_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3A3") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I3A3.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_3A3_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"3A3") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 931))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"3A3") 931 (rdvc (Ox"3A3")) (fun st _ => rdvc (Ox"3A3") st) (fun st _ => st)
      m3A3_hRead (fun st v => m3A3_hWrite st v) m3A3_check m3A3_ext m3A3_wcb m3A3_rcb m3A3_n344 m3A3_n144 m3A3_lookup m3A3_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3A3_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"3A3") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 931))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"3A3") 931 (rdvc (Ox"3A3")) (fun st _ => rdvc (Ox"3A3") st) (fun st _ => st)
      m3A3_hRead (fun st v => m3A3_hWrite st v) m3A3_check m3A3_ext m3A3_wcb m3A3_rcb m3A3_n344 m3A3_n144 m3A3_lookup m3A3_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I3A3.


(** CSR 0x3B4 : pmpaddr4 (entrée ignorée par Sail) *)
Lemma m3B4_write (v: mword 32) : write_CSR (Ox"3B4") v = (pmpWriteAddrReg 4 v >> (pmpReadAddrReg 4 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m3B4_read : read_CSR (Ox"3B4") = pmpReadAddrReg 4.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m3B4_nop (v: mword 32) (st: sstate) : run (pmpWriteAddrReg 4 v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m3B4_hRead (st: sstate) : run (read_CSR (Ox"3B4")) st = Some (rdvc (Ox"3B4") st, st).
Proof.
  destruct (pmpReadAddr_pure 4 st) as [x Hx]. unfold rdvc. rewrite m3B4_read, Hx. reflexivity.
Qed.
Lemma m3B4_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"3B4") v) st = Some (Ok (rdvc (Ox"3B4") st), st).
Proof.
  rewrite m3B4_write, run_bind0, m3B4_nop.
  destruct (pmpReadAddr_pure 4 st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m3B4_read, Hx. reflexivity.
Qed.
Lemma m3B4_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3B4") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3B4_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3B4") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3B4_lookup : Spec.CSR.lookupCSR 948 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m3B4_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 948 8 10)))
    (andb (Z.eqb (bitSlice 948 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 948)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3B4_n344 : eq_vec (Ox"3B4" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3B4_n144 : eq_vec (Ox"3B4" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3B4_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3B4") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3B4_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3B4") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I3B4.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_3B4_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"3B4") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 948))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"3B4") 948 (rdvc (Ox"3B4")) (fun st _ => rdvc (Ox"3B4") st) (fun st _ => st)
      m3B4_hRead (fun st v => m3B4_hWrite st v) m3B4_check m3B4_ext m3B4_wcb m3B4_rcb m3B4_n344 m3B4_n144 m3B4_lookup m3B4_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3B4_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"3B4") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 948))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"3B4") 948 (rdvc (Ox"3B4")) (fun st _ => rdvc (Ox"3B4") st) (fun st _ => st)
      m3B4_hRead (fun st v => m3B4_hWrite st v) m3B4_check m3B4_ext m3B4_wcb m3B4_rcb m3B4_n344 m3B4_n144 m3B4_lookup m3B4_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I3B4.


(** CSR 0x3B5 : pmpaddr5 (entrée ignorée par Sail) *)
Lemma m3B5_write (v: mword 32) : write_CSR (Ox"3B5") v = (pmpWriteAddrReg 5 v >> (pmpReadAddrReg 5 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m3B5_read : read_CSR (Ox"3B5") = pmpReadAddrReg 5.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m3B5_nop (v: mword 32) (st: sstate) : run (pmpWriteAddrReg 5 v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m3B5_hRead (st: sstate) : run (read_CSR (Ox"3B5")) st = Some (rdvc (Ox"3B5") st, st).
Proof.
  destruct (pmpReadAddr_pure 5 st) as [x Hx]. unfold rdvc. rewrite m3B5_read, Hx. reflexivity.
Qed.
Lemma m3B5_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"3B5") v) st = Some (Ok (rdvc (Ox"3B5") st), st).
Proof.
  rewrite m3B5_write, run_bind0, m3B5_nop.
  destruct (pmpReadAddr_pure 5 st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m3B5_read, Hx. reflexivity.
Qed.
Lemma m3B5_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3B5") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3B5_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3B5") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3B5_lookup : Spec.CSR.lookupCSR 949 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m3B5_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 949 8 10)))
    (andb (Z.eqb (bitSlice 949 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 949)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3B5_n344 : eq_vec (Ox"3B5" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3B5_n144 : eq_vec (Ox"3B5" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3B5_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3B5") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3B5_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3B5") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I3B5.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_3B5_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"3B5") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 949))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"3B5") 949 (rdvc (Ox"3B5")) (fun st _ => rdvc (Ox"3B5") st) (fun st _ => st)
      m3B5_hRead (fun st v => m3B5_hWrite st v) m3B5_check m3B5_ext m3B5_wcb m3B5_rcb m3B5_n344 m3B5_n144 m3B5_lookup m3B5_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3B5_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"3B5") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 949))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"3B5") 949 (rdvc (Ox"3B5")) (fun st _ => rdvc (Ox"3B5") st) (fun st _ => st)
      m3B5_hRead (fun st v => m3B5_hWrite st v) m3B5_check m3B5_ext m3B5_wcb m3B5_rcb m3B5_n344 m3B5_n144 m3B5_lookup m3B5_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I3B5.


(** CSR 0x3B6 : pmpaddr6 (entrée ignorée par Sail) *)
Lemma m3B6_write (v: mword 32) : write_CSR (Ox"3B6") v = (pmpWriteAddrReg 6 v >> (pmpReadAddrReg 6 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m3B6_read : read_CSR (Ox"3B6") = pmpReadAddrReg 6.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m3B6_nop (v: mword 32) (st: sstate) : run (pmpWriteAddrReg 6 v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m3B6_hRead (st: sstate) : run (read_CSR (Ox"3B6")) st = Some (rdvc (Ox"3B6") st, st).
Proof.
  destruct (pmpReadAddr_pure 6 st) as [x Hx]. unfold rdvc. rewrite m3B6_read, Hx. reflexivity.
Qed.
Lemma m3B6_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"3B6") v) st = Some (Ok (rdvc (Ox"3B6") st), st).
Proof.
  rewrite m3B6_write, run_bind0, m3B6_nop.
  destruct (pmpReadAddr_pure 6 st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m3B6_read, Hx. reflexivity.
Qed.
Lemma m3B6_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3B6") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3B6_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3B6") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3B6_lookup : Spec.CSR.lookupCSR 950 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m3B6_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 950 8 10)))
    (andb (Z.eqb (bitSlice 950 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 950)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3B6_n344 : eq_vec (Ox"3B6" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3B6_n144 : eq_vec (Ox"3B6" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3B6_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3B6") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3B6_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3B6") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I3B6.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_3B6_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"3B6") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 950))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"3B6") 950 (rdvc (Ox"3B6")) (fun st _ => rdvc (Ox"3B6") st) (fun st _ => st)
      m3B6_hRead (fun st v => m3B6_hWrite st v) m3B6_check m3B6_ext m3B6_wcb m3B6_rcb m3B6_n344 m3B6_n144 m3B6_lookup m3B6_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3B6_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"3B6") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 950))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"3B6") 950 (rdvc (Ox"3B6")) (fun st _ => rdvc (Ox"3B6") st) (fun st _ => st)
      m3B6_hRead (fun st v => m3B6_hWrite st v) m3B6_check m3B6_ext m3B6_wcb m3B6_rcb m3B6_n344 m3B6_n144 m3B6_lookup m3B6_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I3B6.


(** CSR 0x3B7 : pmpaddr7 (entrée ignorée par Sail) *)
Lemma m3B7_write (v: mword 32) : write_CSR (Ox"3B7") v = (pmpWriteAddrReg 7 v >> (pmpReadAddrReg 7 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m3B7_read : read_CSR (Ox"3B7") = pmpReadAddrReg 7.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m3B7_nop (v: mword 32) (st: sstate) : run (pmpWriteAddrReg 7 v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m3B7_hRead (st: sstate) : run (read_CSR (Ox"3B7")) st = Some (rdvc (Ox"3B7") st, st).
Proof.
  destruct (pmpReadAddr_pure 7 st) as [x Hx]. unfold rdvc. rewrite m3B7_read, Hx. reflexivity.
Qed.
Lemma m3B7_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"3B7") v) st = Some (Ok (rdvc (Ox"3B7") st), st).
Proof.
  rewrite m3B7_write, run_bind0, m3B7_nop.
  destruct (pmpReadAddr_pure 7 st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m3B7_read, Hx. reflexivity.
Qed.
Lemma m3B7_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3B7") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3B7_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3B7") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3B7_lookup : Spec.CSR.lookupCSR 951 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m3B7_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 951 8 10)))
    (andb (Z.eqb (bitSlice 951 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 951)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3B7_n344 : eq_vec (Ox"3B7" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3B7_n144 : eq_vec (Ox"3B7" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3B7_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3B7") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3B7_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3B7") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I3B7.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_3B7_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"3B7") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 951))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"3B7") 951 (rdvc (Ox"3B7")) (fun st _ => rdvc (Ox"3B7") st) (fun st _ => st)
      m3B7_hRead (fun st v => m3B7_hWrite st v) m3B7_check m3B7_ext m3B7_wcb m3B7_rcb m3B7_n344 m3B7_n144 m3B7_lookup m3B7_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3B7_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"3B7") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 951))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"3B7") 951 (rdvc (Ox"3B7")) (fun st _ => rdvc (Ox"3B7") st) (fun st _ => st)
      m3B7_hRead (fun st v => m3B7_hWrite st v) m3B7_check m3B7_ext m3B7_wcb m3B7_rcb m3B7_n344 m3B7_n144 m3B7_lookup m3B7_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I3B7.


(** CSR 0x3B8 : pmpaddr8 (entrée ignorée par Sail) *)
Lemma m3B8_write (v: mword 32) : write_CSR (Ox"3B8") v = (pmpWriteAddrReg 8 v >> (pmpReadAddrReg 8 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m3B8_read : read_CSR (Ox"3B8") = pmpReadAddrReg 8.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m3B8_nop (v: mword 32) (st: sstate) : run (pmpWriteAddrReg 8 v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m3B8_hRead (st: sstate) : run (read_CSR (Ox"3B8")) st = Some (rdvc (Ox"3B8") st, st).
Proof.
  destruct (pmpReadAddr_pure 8 st) as [x Hx]. unfold rdvc. rewrite m3B8_read, Hx. reflexivity.
Qed.
Lemma m3B8_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"3B8") v) st = Some (Ok (rdvc (Ox"3B8") st), st).
Proof.
  rewrite m3B8_write, run_bind0, m3B8_nop.
  destruct (pmpReadAddr_pure 8 st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m3B8_read, Hx. reflexivity.
Qed.
Lemma m3B8_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3B8") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3B8_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3B8") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3B8_lookup : Spec.CSR.lookupCSR 952 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m3B8_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 952 8 10)))
    (andb (Z.eqb (bitSlice 952 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 952)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3B8_n344 : eq_vec (Ox"3B8" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3B8_n144 : eq_vec (Ox"3B8" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3B8_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3B8") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3B8_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3B8") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I3B8.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_3B8_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"3B8") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 952))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"3B8") 952 (rdvc (Ox"3B8")) (fun st _ => rdvc (Ox"3B8") st) (fun st _ => st)
      m3B8_hRead (fun st v => m3B8_hWrite st v) m3B8_check m3B8_ext m3B8_wcb m3B8_rcb m3B8_n344 m3B8_n144 m3B8_lookup m3B8_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3B8_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"3B8") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 952))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"3B8") 952 (rdvc (Ox"3B8")) (fun st _ => rdvc (Ox"3B8") st) (fun st _ => st)
      m3B8_hRead (fun st v => m3B8_hWrite st v) m3B8_check m3B8_ext m3B8_wcb m3B8_rcb m3B8_n344 m3B8_n144 m3B8_lookup m3B8_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I3B8.


(** CSR 0x3B9 : pmpaddr9 (entrée ignorée par Sail) *)
Lemma m3B9_write (v: mword 32) : write_CSR (Ox"3B9") v = (pmpWriteAddrReg 9 v >> (pmpReadAddrReg 9 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m3B9_read : read_CSR (Ox"3B9") = pmpReadAddrReg 9.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m3B9_nop (v: mword 32) (st: sstate) : run (pmpWriteAddrReg 9 v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m3B9_hRead (st: sstate) : run (read_CSR (Ox"3B9")) st = Some (rdvc (Ox"3B9") st, st).
Proof.
  destruct (pmpReadAddr_pure 9 st) as [x Hx]. unfold rdvc. rewrite m3B9_read, Hx. reflexivity.
Qed.
Lemma m3B9_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"3B9") v) st = Some (Ok (rdvc (Ox"3B9") st), st).
Proof.
  rewrite m3B9_write, run_bind0, m3B9_nop.
  destruct (pmpReadAddr_pure 9 st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m3B9_read, Hx. reflexivity.
Qed.
Lemma m3B9_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3B9") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3B9_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3B9") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3B9_lookup : Spec.CSR.lookupCSR 953 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m3B9_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 953 8 10)))
    (andb (Z.eqb (bitSlice 953 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 953)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3B9_n344 : eq_vec (Ox"3B9" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3B9_n144 : eq_vec (Ox"3B9" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3B9_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3B9") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3B9_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3B9") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I3B9.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_3B9_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"3B9") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 953))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"3B9") 953 (rdvc (Ox"3B9")) (fun st _ => rdvc (Ox"3B9") st) (fun st _ => st)
      m3B9_hRead (fun st v => m3B9_hWrite st v) m3B9_check m3B9_ext m3B9_wcb m3B9_rcb m3B9_n344 m3B9_n144 m3B9_lookup m3B9_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3B9_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"3B9") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 953))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"3B9") 953 (rdvc (Ox"3B9")) (fun st _ => rdvc (Ox"3B9") st) (fun st _ => st)
      m3B9_hRead (fun st v => m3B9_hWrite st v) m3B9_check m3B9_ext m3B9_wcb m3B9_rcb m3B9_n344 m3B9_n144 m3B9_lookup m3B9_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I3B9.


(** CSR 0x3BA : pmpaddr10 (entrée ignorée par Sail) *)
Lemma m3BA_write (v: mword 32) : write_CSR (Ox"3BA") v = (pmpWriteAddrReg 10 v >> (pmpReadAddrReg 10 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m3BA_read : read_CSR (Ox"3BA") = pmpReadAddrReg 10.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m3BA_nop (v: mword 32) (st: sstate) : run (pmpWriteAddrReg 10 v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m3BA_hRead (st: sstate) : run (read_CSR (Ox"3BA")) st = Some (rdvc (Ox"3BA") st, st).
Proof.
  destruct (pmpReadAddr_pure 10 st) as [x Hx]. unfold rdvc. rewrite m3BA_read, Hx. reflexivity.
Qed.
Lemma m3BA_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"3BA") v) st = Some (Ok (rdvc (Ox"3BA") st), st).
Proof.
  rewrite m3BA_write, run_bind0, m3BA_nop.
  destruct (pmpReadAddr_pure 10 st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m3BA_read, Hx. reflexivity.
Qed.
Lemma m3BA_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3BA") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3BA_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3BA") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3BA_lookup : Spec.CSR.lookupCSR 954 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m3BA_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 954 8 10)))
    (andb (Z.eqb (bitSlice 954 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 954)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3BA_n344 : eq_vec (Ox"3BA" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3BA_n144 : eq_vec (Ox"3BA" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3BA_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3BA") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3BA_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3BA") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I3BA.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_3BA_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"3BA") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 954))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"3BA") 954 (rdvc (Ox"3BA")) (fun st _ => rdvc (Ox"3BA") st) (fun st _ => st)
      m3BA_hRead (fun st v => m3BA_hWrite st v) m3BA_check m3BA_ext m3BA_wcb m3BA_rcb m3BA_n344 m3BA_n144 m3BA_lookup m3BA_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3BA_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"3BA") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 954))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"3BA") 954 (rdvc (Ox"3BA")) (fun st _ => rdvc (Ox"3BA") st) (fun st _ => st)
      m3BA_hRead (fun st v => m3BA_hWrite st v) m3BA_check m3BA_ext m3BA_wcb m3BA_rcb m3BA_n344 m3BA_n144 m3BA_lookup m3BA_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I3BA.


(** CSR 0x3BB : pmpaddr11 (entrée ignorée par Sail) *)
Lemma m3BB_write (v: mword 32) : write_CSR (Ox"3BB") v = (pmpWriteAddrReg 11 v >> (pmpReadAddrReg 11 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m3BB_read : read_CSR (Ox"3BB") = pmpReadAddrReg 11.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m3BB_nop (v: mword 32) (st: sstate) : run (pmpWriteAddrReg 11 v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m3BB_hRead (st: sstate) : run (read_CSR (Ox"3BB")) st = Some (rdvc (Ox"3BB") st, st).
Proof.
  destruct (pmpReadAddr_pure 11 st) as [x Hx]. unfold rdvc. rewrite m3BB_read, Hx. reflexivity.
Qed.
Lemma m3BB_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"3BB") v) st = Some (Ok (rdvc (Ox"3BB") st), st).
Proof.
  rewrite m3BB_write, run_bind0, m3BB_nop.
  destruct (pmpReadAddr_pure 11 st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m3BB_read, Hx. reflexivity.
Qed.
Lemma m3BB_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3BB") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3BB_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3BB") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3BB_lookup : Spec.CSR.lookupCSR 955 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m3BB_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 955 8 10)))
    (andb (Z.eqb (bitSlice 955 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 955)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3BB_n344 : eq_vec (Ox"3BB" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3BB_n144 : eq_vec (Ox"3BB" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3BB_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3BB") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3BB_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3BB") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I3BB.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_3BB_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"3BB") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 955))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"3BB") 955 (rdvc (Ox"3BB")) (fun st _ => rdvc (Ox"3BB") st) (fun st _ => st)
      m3BB_hRead (fun st v => m3BB_hWrite st v) m3BB_check m3BB_ext m3BB_wcb m3BB_rcb m3BB_n344 m3BB_n144 m3BB_lookup m3BB_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3BB_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"3BB") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 955))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"3BB") 955 (rdvc (Ox"3BB")) (fun st _ => rdvc (Ox"3BB") st) (fun st _ => st)
      m3BB_hRead (fun st v => m3BB_hWrite st v) m3BB_check m3BB_ext m3BB_wcb m3BB_rcb m3BB_n344 m3BB_n144 m3BB_lookup m3BB_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I3BB.


(** CSR 0x3BC : pmpaddr12 (entrée ignorée par Sail) *)
Lemma m3BC_write (v: mword 32) : write_CSR (Ox"3BC") v = (pmpWriteAddrReg 12 v >> (pmpReadAddrReg 12 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m3BC_read : read_CSR (Ox"3BC") = pmpReadAddrReg 12.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m3BC_nop (v: mword 32) (st: sstate) : run (pmpWriteAddrReg 12 v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m3BC_hRead (st: sstate) : run (read_CSR (Ox"3BC")) st = Some (rdvc (Ox"3BC") st, st).
Proof.
  destruct (pmpReadAddr_pure 12 st) as [x Hx]. unfold rdvc. rewrite m3BC_read, Hx. reflexivity.
Qed.
Lemma m3BC_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"3BC") v) st = Some (Ok (rdvc (Ox"3BC") st), st).
Proof.
  rewrite m3BC_write, run_bind0, m3BC_nop.
  destruct (pmpReadAddr_pure 12 st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m3BC_read, Hx. reflexivity.
Qed.
Lemma m3BC_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3BC") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3BC_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3BC") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3BC_lookup : Spec.CSR.lookupCSR 956 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m3BC_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 956 8 10)))
    (andb (Z.eqb (bitSlice 956 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 956)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3BC_n344 : eq_vec (Ox"3BC" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3BC_n144 : eq_vec (Ox"3BC" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3BC_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3BC") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3BC_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3BC") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I3BC.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_3BC_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"3BC") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 956))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"3BC") 956 (rdvc (Ox"3BC")) (fun st _ => rdvc (Ox"3BC") st) (fun st _ => st)
      m3BC_hRead (fun st v => m3BC_hWrite st v) m3BC_check m3BC_ext m3BC_wcb m3BC_rcb m3BC_n344 m3BC_n144 m3BC_lookup m3BC_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3BC_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"3BC") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 956))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"3BC") 956 (rdvc (Ox"3BC")) (fun st _ => rdvc (Ox"3BC") st) (fun st _ => st)
      m3BC_hRead (fun st v => m3BC_hWrite st v) m3BC_check m3BC_ext m3BC_wcb m3BC_rcb m3BC_n344 m3BC_n144 m3BC_lookup m3BC_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I3BC.


(** CSR 0x3BD : pmpaddr13 (entrée ignorée par Sail) *)
Lemma m3BD_write (v: mword 32) : write_CSR (Ox"3BD") v = (pmpWriteAddrReg 13 v >> (pmpReadAddrReg 13 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m3BD_read : read_CSR (Ox"3BD") = pmpReadAddrReg 13.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m3BD_nop (v: mword 32) (st: sstate) : run (pmpWriteAddrReg 13 v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m3BD_hRead (st: sstate) : run (read_CSR (Ox"3BD")) st = Some (rdvc (Ox"3BD") st, st).
Proof.
  destruct (pmpReadAddr_pure 13 st) as [x Hx]. unfold rdvc. rewrite m3BD_read, Hx. reflexivity.
Qed.
Lemma m3BD_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"3BD") v) st = Some (Ok (rdvc (Ox"3BD") st), st).
Proof.
  rewrite m3BD_write, run_bind0, m3BD_nop.
  destruct (pmpReadAddr_pure 13 st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m3BD_read, Hx. reflexivity.
Qed.
Lemma m3BD_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3BD") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3BD_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3BD") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3BD_lookup : Spec.CSR.lookupCSR 957 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m3BD_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 957 8 10)))
    (andb (Z.eqb (bitSlice 957 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 957)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3BD_n344 : eq_vec (Ox"3BD" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3BD_n144 : eq_vec (Ox"3BD" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3BD_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3BD") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3BD_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3BD") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I3BD.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_3BD_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"3BD") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 957))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"3BD") 957 (rdvc (Ox"3BD")) (fun st _ => rdvc (Ox"3BD") st) (fun st _ => st)
      m3BD_hRead (fun st v => m3BD_hWrite st v) m3BD_check m3BD_ext m3BD_wcb m3BD_rcb m3BD_n344 m3BD_n144 m3BD_lookup m3BD_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3BD_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"3BD") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 957))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"3BD") 957 (rdvc (Ox"3BD")) (fun st _ => rdvc (Ox"3BD") st) (fun st _ => st)
      m3BD_hRead (fun st v => m3BD_hWrite st v) m3BD_check m3BD_ext m3BD_wcb m3BD_rcb m3BD_n344 m3BD_n144 m3BD_lookup m3BD_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I3BD.


(** CSR 0x3BE : pmpaddr14 (entrée ignorée par Sail) *)
Lemma m3BE_write (v: mword 32) : write_CSR (Ox"3BE") v = (pmpWriteAddrReg 14 v >> (pmpReadAddrReg 14 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m3BE_read : read_CSR (Ox"3BE") = pmpReadAddrReg 14.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m3BE_nop (v: mword 32) (st: sstate) : run (pmpWriteAddrReg 14 v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m3BE_hRead (st: sstate) : run (read_CSR (Ox"3BE")) st = Some (rdvc (Ox"3BE") st, st).
Proof.
  destruct (pmpReadAddr_pure 14 st) as [x Hx]. unfold rdvc. rewrite m3BE_read, Hx. reflexivity.
Qed.
Lemma m3BE_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"3BE") v) st = Some (Ok (rdvc (Ox"3BE") st), st).
Proof.
  rewrite m3BE_write, run_bind0, m3BE_nop.
  destruct (pmpReadAddr_pure 14 st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m3BE_read, Hx. reflexivity.
Qed.
Lemma m3BE_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3BE") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3BE_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3BE") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3BE_lookup : Spec.CSR.lookupCSR 958 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m3BE_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 958 8 10)))
    (andb (Z.eqb (bitSlice 958 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 958)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3BE_n344 : eq_vec (Ox"3BE" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3BE_n144 : eq_vec (Ox"3BE" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3BE_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3BE") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3BE_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3BE") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I3BE.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_3BE_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"3BE") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 958))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"3BE") 958 (rdvc (Ox"3BE")) (fun st _ => rdvc (Ox"3BE") st) (fun st _ => st)
      m3BE_hRead (fun st v => m3BE_hWrite st v) m3BE_check m3BE_ext m3BE_wcb m3BE_rcb m3BE_n344 m3BE_n144 m3BE_lookup m3BE_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3BE_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"3BE") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 958))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"3BE") 958 (rdvc (Ox"3BE")) (fun st _ => rdvc (Ox"3BE") st) (fun st _ => st)
      m3BE_hRead (fun st v => m3BE_hWrite st v) m3BE_check m3BE_ext m3BE_wcb m3BE_rcb m3BE_n344 m3BE_n144 m3BE_lookup m3BE_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I3BE.


(** CSR 0x3BF : pmpaddr15 (entrée ignorée par Sail) *)
Lemma m3BF_write (v: mword 32) : write_CSR (Ox"3BF") v = (pmpWriteAddrReg 15 v >> (pmpReadAddrReg 15 >>= fun w => returnM (Ok w))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m3BF_read : read_CSR (Ox"3BF") = pmpReadAddrReg 15.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m3BF_nop (v: mword 32) (st: sstate) : run (pmpWriteAddrReg 15 v) st = Some (tt, st).
Proof. vm_compute. reflexivity. Qed.
Lemma m3BF_hRead (st: sstate) : run (read_CSR (Ox"3BF")) st = Some (rdvc (Ox"3BF") st, st).
Proof.
  destruct (pmpReadAddr_pure 15 st) as [x Hx]. unfold rdvc. rewrite m3BF_read, Hx. reflexivity.
Qed.
Lemma m3BF_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"3BF") v) st = Some (Ok (rdvc (Ox"3BF") st), st).
Proof.
  rewrite m3BF_write, run_bind0, m3BF_nop.
  destruct (pmpReadAddr_pure 15 st) as [x Hx]. refine (eq_trans (run_bind _ _ st) _). rewrite Hx. cbv beta iota. rewrite run_ret.
  unfold rdvc. rewrite m3BF_read, Hx. reflexivity.
Qed.
Lemma m3BF_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3BF") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3BF_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3BF") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3BF_lookup : Spec.CSR.lookupCSR 959 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m3BF_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 959 8 10)))
    (andb (Z.eqb (bitSlice 959 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 959)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3BF_n344 : eq_vec (Ox"3BF" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3BF_n144 : eq_vec (Ox"3BF" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3BF_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3BF") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3BF_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3BF") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I3BF.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_3BF_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"3BF") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 959))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_reg (Ox"3BF") 959 (rdvc (Ox"3BF")) (fun st _ => rdvc (Ox"3BF") st) (fun st _ => st)
      m3BF_hRead (fun st v => m3BF_hWrite st v) m3BF_check m3BF_ext m3BF_wcb m3BF_rcb m3BF_n344 m3BF_n144 m3BF_lookup m3BF_perm
      (fun st v r _ => eq_refl) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3BF_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"3BF") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 959))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_nop_imm (Ox"3BF") 959 (rdvc (Ox"3BF")) (fun st _ => rdvc (Ox"3BF") st) (fun st _ => st)
      m3BF_hRead (fun st v => m3BF_hWrite st v) m3BF_check m3BF_ext m3BF_wcb m3BF_rcb m3BF_n344 m3BF_n144 m3BF_lookup m3BF_perm
      (fun st v r _ => eq_refl) op imm rd st s).
  Qed.
End I3BF.
