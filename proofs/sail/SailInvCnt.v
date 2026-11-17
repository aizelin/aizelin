(** * Conservation de [InvM] par les Zicsr sur mcycle, minstret, mcycleh et minstreth (fichier engendré)

    Sail : [read_CSR] et [write_CSR] de 0xB00, 0xB02, 0xB80 et 0xB82 lisent et écrivent [mcycle] et [minstret] (et [minstret_increment] pour
    minstret), registres que [InvM] ne protège pas ; le CSR rend dans [rd] la valeur de Sail (qui compte les cycles), la spécification lit 0
    et ignore l'écriture : la valeur lue n'est pas comparée (voir le §5 bis du cadrage).  [InvM_cnt_reg] et [InvM_cnt_imm] : pour tout CSR dont
    l'écriture de Sail ne change aucun registre protégé et dont la spécification (CSR [sc]) lit 0 et ignore l'écriture, les deux côtés réussissent
    et [InvM] est conservé ; instances [InvM_CSR_<hex>_{reg,imm}].
    Fichier engendré par [scripts/sail-gen-inv-cnt.py].

    Axiomes : ceux de [SailInvNop]. *)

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
  Aizelin.Sail.SailMretBits Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailInvTbl Aizelin.Sail.SailInvMisa Aizelin.Sail.SailInvNop.
Import Defs.
Local Open Scope Z_scope.

Lemma prot_ne (r': register) : (forall r, prot r -> r <> r') -> forall (st: sstate) (x: Arch.reg_type r') (r: register), prot r -> supd st r' x r = st r.
Proof. intros H st x r Hp. rewrite supd_other; [reflexivity | intros E; exact (H r Hp (eq_sym E))]. Qed.

Lemma run_wr1 (r: register) (x: Arch.reg_type r) (st: sstate) : run (write_reg r x) st = Some (tt, supd st r x).
Proof. reflexivity. Qed.

Ltac prot_ne_tac := let rr := fresh "rr" in let Hq := fresh "Hq" in intros rr Hq; unfold prot in Hq;
  destruct Hq as [H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]; subst rr; discriminate.

Section Cnt.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Section Gen2.
    Variable c : mword 12.
    Variable cnum : Z.
    Variable sc : Spec.CSR.CSR.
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
    Hypothesis hX : Spec.CSR.lookupCSR cnum = sc.
    Hypothesis hGetS : forall s : MPrivMachine, exec_free (CSRGetSet.getCSR sc) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
    Hypothesis hSetS : forall (v: Z) (s : MPrivMachine), exec_free (CSRGetSet.setCSR sc v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
    Hypothesis hPerm : forall b, orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice cnum 8 10)))
      (andb (Z.eqb (bitSlice cnum 10 12) 3) b)) (negb (ExecuteCSR.csr_exists cnum)) = false.
    Hypothesis hFr : forall st v r, prot r -> wst st v r = st r.

    Theorem InvM_cnt_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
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
        + rewrite (gen_Csrrw cnum sc (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX hGetS hSetS hPerm (ridx rd) (ridx rs1) s Hm). reflexivity.
        + rewrite (gen_Csrrs cnum sc (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX hGetS hSetS hPerm (ridx rd) (ridx rs1) s Hm). reflexivity.
        + rewrite (gen_Csrrc cnum sc (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX hGetS hSetS hPerm (ridx rd) (ridx rs1) s Hm). reflexivity.
      - rewrite nop_cs_same. exact (invM_noncsr st st' _ Hps HI).
      - rewrite (Hps _ prot_priv). exact Hp.
    Qed.

    Theorem InvM_cnt_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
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
        + rewrite (gen_Csrrwi cnum sc (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX hGetS hSetS hPerm (ridx rd) (uint imm) s Hm). reflexivity.
        + rewrite (gen_Csrrsi cnum sc (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX hGetS hSetS hPerm (ridx rd) (uint imm) s Hm). reflexivity.
        + rewrite (gen_Csrrci cnum sc (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX hGetS hSetS hPerm (ridx rd) (uint imm) s Hm). reflexivity.
      - rewrite nop_cs_same. exact (invM_noncsr st st' _ Hps HI).
      - rewrite (Hps _ prot_priv). exact Hp.
    Qed.
  End Gen2.
End Cnt.


(** CSR 0xB00 : mcycle bits 31..0 *)
Lemma mB00_read : read_CSR (Ox"B00") = (read_reg mcycle >>= fun w => returnM (subrange_vec_dec w 31 0)).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB00_write (v: mword 32) : write_CSR (Ox"B00") v =
  (read_reg mcycle >>= fun w => write_reg mcycle (update_subrange_vec_dec w 31 0 v) >> returnM (Ok v)).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB00_hRead (st: sstate) : run (read_CSR (Ox"B00")) st = Some ((fun st : sstate => subrange_vec_dec (st mcycle) 31 0) st, st).
Proof. rewrite mB00_read, run_read_reg_bind. cbv beta iota. apply run_ret. Qed.
Definition mB00_wst (st: sstate) (v: mword 32) : sstate := supd st mcycle (update_subrange_vec_dec (st mcycle) 31 0 v).
Lemma mB00_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B00") v) st = Some (Ok ((fun (_: sstate) (v: mword 32) => v) st v), mB00_wst st v).
Proof.
  rewrite mB00_write, run_read_reg_bind. cbv beta iota.
  rewrite run_write_reg_bind0. rewrite run_ret. reflexivity.
Qed.
Lemma mB00_fr (st: sstate) (v: mword 32) (r: register) : prot r -> mB00_wst st v r = st r.
Proof.
  intros Hp. unfold mB00_wst. exact (prot_ne mcycle ltac:(prot_ne_tac) _ _ r Hp).
Qed.
Lemma mB00_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B00") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB00_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B00") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB00_lookup : Spec.CSR.lookupCSR 2816 = Spec.CSR.MCycle.
Proof. vm_compute. reflexivity. Qed.
Lemma mB00_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2816 8 10)))
    (andb (Z.eqb (bitSlice 2816 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2816)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB00_n344 : eq_vec (Ox"B00" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB00_n144 : eq_vec (Ox"B00" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB00_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B00") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB00_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B00") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB00.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB00_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MCycle) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB00_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MCycle v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B00_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B00") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2816))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B00") 2816 Spec.CSR.MCycle (fun st : sstate => subrange_vec_dec (st mcycle) 31 0) (fun (_: sstate) (v: mword 32) => v) mB00_wst
      mB00_hRead mB00_hWrite mB00_check mB00_ext mB00_wcb mB00_rcb mB00_n344 mB00_n144 mB00_lookup mB00_hGet mB00_hSet mB00_perm
      (fun st v r Hr => mB00_fr st v r Hr) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B00_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B00") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2816))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B00") 2816 Spec.CSR.MCycle (fun st : sstate => subrange_vec_dec (st mcycle) 31 0) (fun (_: sstate) (v: mword 32) => v) mB00_wst
      mB00_hRead mB00_hWrite mB00_check mB00_ext mB00_wcb mB00_rcb mB00_n344 mB00_n144 mB00_lookup mB00_hGet mB00_hSet mB00_perm
      (fun st v r Hr => mB00_fr st v r Hr) op imm rd st s).
  Qed.
End IB00.


(** CSR 0xB02 : minstret bits 31..0 *)
Lemma mB02_read : read_CSR (Ox"B02") = (read_reg minstret >>= fun w => returnM (subrange_vec_dec w 31 0)).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB02_write (v: mword 32) : write_CSR (Ox"B02") v =
  (read_reg minstret >>= fun w => write_reg minstret (update_subrange_vec_dec w 31 0 v) >> write_reg minstret_increment false >> returnM (Ok v)).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB02_hRead (st: sstate) : run (read_CSR (Ox"B02")) st = Some ((fun st : sstate => subrange_vec_dec (st minstret) 31 0) st, st).
Proof. rewrite mB02_read, run_read_reg_bind. cbv beta iota. apply run_ret. Qed.
Definition mB02_wst (st: sstate) (v: mword 32) : sstate := supd (supd st minstret (update_subrange_vec_dec (st minstret) 31 0 v)) minstret_increment false.
Lemma mB02_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B02") v) st = Some (Ok ((fun (_: sstate) (v: mword 32) => v) st v), mB02_wst st v).
Proof.
  rewrite mB02_write, run_read_reg_bind. cbv beta iota.
  rewrite run_bind0. rewrite run_write_reg_bind0. cbv beta iota. rewrite run_wr1. rewrite run_ret. reflexivity.
Qed.
Lemma mB02_fr (st: sstate) (v: mword 32) (r: register) : prot r -> mB02_wst st v r = st r.
Proof.
  intros Hp. unfold mB02_wst. rewrite (prot_ne minstret_increment ltac:(prot_ne_tac) _ _ r Hp). exact (prot_ne minstret ltac:(prot_ne_tac) _ _ r Hp).
Qed.
Lemma mB02_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B02") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB02_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B02") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB02_lookup : Spec.CSR.lookupCSR 2818 = Spec.CSR.MInstRet.
Proof. vm_compute. reflexivity. Qed.
Lemma mB02_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2818 8 10)))
    (andb (Z.eqb (bitSlice 2818 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2818)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB02_n344 : eq_vec (Ox"B02" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB02_n144 : eq_vec (Ox"B02" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB02_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B02") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB02_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B02") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB02.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB02_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MInstRet) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB02_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MInstRet v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B02_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B02") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2818))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B02") 2818 Spec.CSR.MInstRet (fun st : sstate => subrange_vec_dec (st minstret) 31 0) (fun (_: sstate) (v: mword 32) => v) mB02_wst
      mB02_hRead mB02_hWrite mB02_check mB02_ext mB02_wcb mB02_rcb mB02_n344 mB02_n144 mB02_lookup mB02_hGet mB02_hSet mB02_perm
      (fun st v r Hr => mB02_fr st v r Hr) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B02_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B02") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2818))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B02") 2818 Spec.CSR.MInstRet (fun st : sstate => subrange_vec_dec (st minstret) 31 0) (fun (_: sstate) (v: mword 32) => v) mB02_wst
      mB02_hRead mB02_hWrite mB02_check mB02_ext mB02_wcb mB02_rcb mB02_n344 mB02_n144 mB02_lookup mB02_hGet mB02_hSet mB02_perm
      (fun st v r Hr => mB02_fr st v r Hr) op imm rd st s).
  Qed.
End IB02.


(** CSR 0xB80 : mcycle bits 63..32 *)
Lemma mB80_read : read_CSR (Ox"B80") = (read_reg mcycle >>= fun w => returnM (subrange_vec_dec w 63 32)).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB80_write (v: mword 32) : write_CSR (Ox"B80") v =
  (read_reg mcycle >>= fun w => write_reg mcycle (update_subrange_vec_dec w 63 32 v) >> returnM (Ok v)).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB80_hRead (st: sstate) : run (read_CSR (Ox"B80")) st = Some ((fun st : sstate => subrange_vec_dec (st mcycle) 63 32) st, st).
Proof. rewrite mB80_read, run_read_reg_bind. cbv beta iota. apply run_ret. Qed.
Definition mB80_wst (st: sstate) (v: mword 32) : sstate := supd st mcycle (update_subrange_vec_dec (st mcycle) 63 32 v).
Lemma mB80_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B80") v) st = Some (Ok ((fun (_: sstate) (v: mword 32) => v) st v), mB80_wst st v).
Proof.
  rewrite mB80_write, run_read_reg_bind. cbv beta iota.
  rewrite run_write_reg_bind0. rewrite run_ret. reflexivity.
Qed.
Lemma mB80_fr (st: sstate) (v: mword 32) (r: register) : prot r -> mB80_wst st v r = st r.
Proof.
  intros Hp. unfold mB80_wst. exact (prot_ne mcycle ltac:(prot_ne_tac) _ _ r Hp).
Qed.
Lemma mB80_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B80") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB80_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B80") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB80_lookup : Spec.CSR.lookupCSR 2944 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB80_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2944 8 10)))
    (andb (Z.eqb (bitSlice 2944 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2944)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB80_n344 : eq_vec (Ox"B80" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB80_n144 : eq_vec (Ox"B80" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB80_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B80") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB80_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B80") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB80.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB80_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB80_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B80_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B80") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2944))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B80") 2944 Spec.CSR.InvalidCSR (fun st : sstate => subrange_vec_dec (st mcycle) 63 32) (fun (_: sstate) (v: mword 32) => v) mB80_wst
      mB80_hRead mB80_hWrite mB80_check mB80_ext mB80_wcb mB80_rcb mB80_n344 mB80_n144 mB80_lookup mB80_hGet mB80_hSet mB80_perm
      (fun st v r Hr => mB80_fr st v r Hr) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B80_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B80") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2944))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B80") 2944 Spec.CSR.InvalidCSR (fun st : sstate => subrange_vec_dec (st mcycle) 63 32) (fun (_: sstate) (v: mword 32) => v) mB80_wst
      mB80_hRead mB80_hWrite mB80_check mB80_ext mB80_wcb mB80_rcb mB80_n344 mB80_n144 mB80_lookup mB80_hGet mB80_hSet mB80_perm
      (fun st v r Hr => mB80_fr st v r Hr) op imm rd st s).
  Qed.
End IB80.


(** CSR 0xB82 : minstret bits 63..32 *)
Lemma mB82_read : read_CSR (Ox"B82") = (read_reg minstret >>= fun w => returnM (subrange_vec_dec w 63 32)).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma mB82_write (v: mword 32) : write_CSR (Ox"B82") v =
  (read_reg minstret >>= fun w => write_reg minstret (update_subrange_vec_dec w 63 32 v) >> write_reg minstret_increment false >> returnM (Ok v)).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma mB82_hRead (st: sstate) : run (read_CSR (Ox"B82")) st = Some ((fun st : sstate => subrange_vec_dec (st minstret) 63 32) st, st).
Proof. rewrite mB82_read, run_read_reg_bind. cbv beta iota. apply run_ret. Qed.
Definition mB82_wst (st: sstate) (v: mword 32) : sstate := supd (supd st minstret (update_subrange_vec_dec (st minstret) 63 32 v)) minstret_increment false.
Lemma mB82_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"B82") v) st = Some (Ok ((fun (_: sstate) (v: mword 32) => v) st v), mB82_wst st v).
Proof.
  rewrite mB82_write, run_read_reg_bind. cbv beta iota.
  rewrite run_bind0. rewrite run_write_reg_bind0. cbv beta iota. rewrite run_wr1. rewrite run_ret. reflexivity.
Qed.
Lemma mB82_fr (st: sstate) (v: mword 32) (r: register) : prot r -> mB82_wst st v r = st r.
Proof.
  intros Hp. unfold mB82_wst. rewrite (prot_ne minstret_increment ltac:(prot_ne_tac) _ _ r Hp). exact (prot_ne minstret ltac:(prot_ne_tac) _ _ r Hp).
Qed.
Lemma mB82_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"B82") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB82_ext (acc: CSRAccessType) : ext_check_CSR (Ox"B82") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma mB82_lookup : Spec.CSR.lookupCSR 2946 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma mB82_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 2946 8 10)))
    (andb (Z.eqb (bitSlice 2946 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 2946)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma mB82_n344 : eq_vec (Ox"B82" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB82_n144 : eq_vec (Ox"B82" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma mB82_wcb (st: sstate) v : run (csr_id_write_callback (Ox"B82") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma mB82_rcb (st: sstate) v : run (csr_id_read_callback (Ox"B82") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section IB82.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mB82_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma mB82_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_B82_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"B82") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 2946))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_reg (Ox"B82") 2946 Spec.CSR.InvalidCSR (fun st : sstate => subrange_vec_dec (st minstret) 63 32) (fun (_: sstate) (v: mword 32) => v) mB82_wst
      mB82_hRead mB82_hWrite mB82_check mB82_ext mB82_wcb mB82_rcb mB82_n344 mB82_n144 mB82_lookup mB82_hGet mB82_hSet mB82_perm
      (fun st v r Hr => mB82_fr st v r Hr) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_B82_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"B82") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 2946))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cnt_imm (Ox"B82") 2946 Spec.CSR.InvalidCSR (fun st : sstate => subrange_vec_dec (st minstret) 63 32) (fun (_: sstate) (v: mword 32) => v) mB82_wst
      mB82_hRead mB82_hWrite mB82_check mB82_ext mB82_wcb mB82_rcb mB82_n344 mB82_n144 mB82_lookup mB82_hGet mB82_hSet mB82_perm
      (fun st v r Hr => mB82_fr st v r Hr) op imm rd st s).
  Qed.
End IB82.
