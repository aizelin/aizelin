(** * Zicsr sur mcounteren (0x306) : contrôle d'accès dépendant de l'état (fichier engendré)

    Variante de [SailCsrGen] (section [GenK]) et de [SailInvCnt.InvM_cnt_reg] ([InvM_cntK_reg], [InvM_cntK_imm]) où [hCheck] n'est exigé que sous une précondition [K st]
    (ici [st misa = misa_coeur], que [InvM] donne) : le contrôle d'accès de Sail pour mcounteren passe par [currentlyEnabled Ext_U], qui lit [misa].
    Instance [InvM_CSR_306_{reg,imm}] : Sail écrit toujours 0 dans mcounteren ([legalize_mcounteren], bits inscriptibles nuls), registre que [InvM] ne protège pas ;
    la spécification (CSR [MCounterEn]) lit 0 et ignore l'écriture.
    Fichier engendré par [scripts/sail-gen-inv-cntk.py].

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
  Aizelin.Sail.SailMretBits Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailInvTbl Aizelin.Sail.SailInvMisa Aizelin.Sail.SailInvNop Aizelin.Sail.SailInvCnt Aizelin.Sail.SailDecode Aizelin.Sail.SailMret.
Import Defs.
Local Open Scope Z_scope.

Section GenK.
  Variable c : mword 12.
  Variable rdv : sstate -> mword 32.
  Variable wres : sstate -> mword 32 -> mword 32.
  Variable wst : sstate -> mword 32 -> sstate.
  Variable okw : sstate -> mword 32 -> Prop.
  Variable K : sstate -> Prop.
  Hypothesis hRead : forall st, run (read_CSR c) st = Some (rdv st, st).
  Hypothesis hWrite : forall st v, okw st v -> run (write_CSR c v) st = Some (Ok (wres st v), wst st v).
  Hypothesis hCheck : forall acc st, K st -> run (check_CSR_result c Machine acc) st = Some (CSR_Check_OK tt, st).
  Hypothesis hExt : forall acc, ext_check_CSR c Machine acc = true.
  Hypothesis hCbW : forall st v, run (csr_id_write_callback c v) st = Some (tt, st).
  Hypothesis hCbR : forall st v, run (csr_id_read_callback c v) st = Some (tt, st).
  Hypothesis hn344 : eq_vec c (Ox"344") = false.
  Hypothesis hn144 : eq_vec c (Ox"144") = false.

  Lemma run_doCSR_gen_rwK (op: csrop) (v: mword 32) (rd: regidx) (st: sstate) : st cur_privilege = Machine -> K st ->
    okw st (csr_nv op (rdv st) v) ->
    run (doCSR c v rd op CSRReadWrite) st
    = Some (RETIRE_SUCCESS, sset (wst st (csr_nv op (rdv st) v)) (ridx rd) (rdv st)).
  Proof.
    intros H HK Hok. unfold doCSR. rewrite run_read_reg_bind, H. cbv iota.
    rewrite run_bind, (hCheck _ st HK). cbv iota beta.
    rewrite run_read_reg_bind, H. cbv iota.
    rewrite hExt. change (not true) with false. cbv iota.
    rewrite csr_ne_true. cbv iota beta. rewrite run_bind, hRead. cbv iota beta.
    rewrite hn344, hn144. cbv iota beta. rewrite run_bind, run_ret. cbv iota beta.
    rewrite csr_rw_false. cbv iota. rewrite run_bind.
    change (match op with CSRRW => v | CSRRS => or_vec (rdv st) v | CSRRC => and_vec (rdv st) (not_vec v) end) with (csr_nv op (rdv st) v).
    rewrite hWrite; [|exact Hok]. cbv iota beta. rewrite run_bind0, run_bind0, wX_bits_run, hCbW, run_ret. reflexivity.
  Qed.

  Lemma run_doCSR_gen_wK (v: mword 32) (rd: regidx) (st: sstate) : st cur_privilege = Machine -> K st -> okw st v ->
    run (doCSR c v rd CSRRW CSRWrite) st
    = Some (RETIRE_SUCCESS, sset (wst st v) (ridx rd) (zeros' 32)).
  Proof.
    intros H HK Hok. unfold doCSR. rewrite run_read_reg_bind, H. cbv iota.
    rewrite run_bind, (hCheck _ st HK). cbv iota beta.
    rewrite run_read_reg_bind, H. cbv iota.
    rewrite hExt. change (not true) with false. cbv iota.
    rewrite csr_ne_false. cbv iota beta. rewrite run_bind, run_ret. cbv iota beta.
    rewrite hn344, hn144. cbv iota beta. rewrite run_bind, run_ret. cbv iota beta.
    rewrite csr_w_false. cbv iota. rewrite run_bind, hWrite; [|exact Hok]. cbv iota beta.
    rewrite run_bind0, run_bind0, wX_bits_run, hCbW, run_ret. reflexivity.
  Qed.

  Lemma run_doCSR_gen_rK (op: csrop) (v: mword 32) (rd: regidx) (st: sstate) : st cur_privilege = Machine -> K st ->
    run (doCSR c v rd op CSRRead) st = Some (RETIRE_SUCCESS, sset st (ridx rd) (rdv st)).
  Proof.
    intros H HK. unfold doCSR. rewrite run_read_reg_bind, H. cbv iota.
    rewrite run_bind, (hCheck _ st HK). cbv iota beta.
    rewrite run_read_reg_bind, H. cbv iota.
    rewrite hExt. change (not true) with false. cbv iota.
    rewrite gen_ne_true_rd. cbv iota beta. rewrite run_bind, hRead. cbv iota beta.
    rewrite hn344, hn144. cbv iota beta. rewrite run_bind, run_ret. cbv iota beta.
    rewrite gen_eq_true_rd. cbv iota. rewrite run_bind0, run_bind0, hCbR, wX_bits_run, run_ret. reflexivity.
  Qed.

  Lemma run_doCSR_genK (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) : st cur_privilege = Machine -> K st ->
    (wr_needed op isz -> okw st (csr_nv op (rdv st) v)) ->
    run (doCSR c v rd op (csr_access_type op (generic_eq rd zreg) isz)) st
    = Some (RETIRE_SUCCESS, csr_res rdv wst op v rd isz st).
  Proof.
    intros H HK Hok. destruct op.
    - destruct (generic_eq rd zreg) eqn:E; cbv [csr_access_type]; cbv iota.
      + rewrite (run_doCSR_gen_wK v rd st H HK (Hok I)). cbv [csr_res]. rewrite (ridx_zreg_eq rd E). reflexivity.
      + rewrite (run_doCSR_gen_rwK CSRRW v rd st H HK (Hok I)). reflexivity.
    - destruct isz; cbv [csr_access_type]; cbv iota.
      + rewrite (run_doCSR_gen_rK CSRRS v rd st H HK). reflexivity.
      + rewrite (run_doCSR_gen_rwK CSRRS v rd st H HK (Hok eq_refl)). reflexivity.
    - destruct isz; cbv [csr_access_type]; cbv iota.
      + rewrite (run_doCSR_gen_rK CSRRC v rd st H HK). reflexivity.
      + rewrite (run_doCSR_gen_rwK CSRRC v rd st H HK (Hok eq_refl)). reflexivity.
  Qed.

  Lemma run_CSRReg_genK (rs1 rd: regidx) (op: csrop) (st: sstate) : st cur_privilege = Machine -> K st ->
    (wr_needed op (generic_eq rs1 zreg) -> okw st (csr_nv op (rdv st) (sget st (ridx rs1)))) ->
    run (execute_CSRReg c rs1 rd op) st = Some (RETIRE_SUCCESS, csr_res rdv wst op (sget st (ridx rs1)) rd (generic_eq rs1 zreg) st).
  Proof.
    intros H HK Hok. unfold execute_CSRReg. rewrite run_bind, rX_bits_run. cbv iota beta.
    exact (run_doCSR_genK op _ rd _ st H HK Hok).
  Qed.

  Lemma run_CSRImm_genK (imm: mword 5) (rd: regidx) (op: csrop) (st: sstate) : st cur_privilege = Machine -> K st ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> okw st (csr_nv op (rdv st) (zero_extend' 32 imm))) ->
    run (execute_CSRImm c imm rd op) st = Some (RETIRE_SUCCESS, csr_res rdv wst op (zero_extend' 32 imm) rd (eq_vec imm (zeros' 5)) st).
  Proof.
    intros H HK Hok. unfold execute_CSRImm. exact (run_doCSR_genK op _ rd _ st H HK Hok).
  Qed.
End GenK.

Section CntK.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Section Gen2K.
    Variable c : mword 12.
    Variable cnum : Z.
    Variable sc : Spec.CSR.CSR.
    Variable rdv : sstate -> mword 32.
    Variable wres : sstate -> mword 32 -> mword 32.
    Variable wst : sstate -> mword 32 -> sstate.
    Variable K : sstate -> Prop.
    Hypothesis hRead : forall st, run (read_CSR c) st = Some (rdv st, st).
    Hypothesis hWrite : forall st v, run (write_CSR c v) st = Some (Ok (wres st v), wst st v).
    Hypothesis hCheck : forall acc st, K st -> run (check_CSR_result c Machine acc) st = Some (CSR_Check_OK tt, st).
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
    Hypothesis hK : forall st cs, InvM st cs -> K st.

    Theorem InvM_cntK_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
      InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
      exists st' s', run (execute_CSRReg c rs1 rd op) st = Some (RETIRE_SUCCESS, st')
        /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) cnum))) s = ONormal tt s'
        /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
    Proof.
      intros HI Hp Hm.
      pose proof (run_CSRReg_genK c rdv wres wst (fun (_: sstate) (_: mword 32) => True) K
        hRead (fun st v _ => hWrite st v) hCheck hExt hCbW hCbR hn344 hn144 rs1 rd op st Hp (hK st _ HI) (fun _ => I)) as R.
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

    Theorem InvM_cntK_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
      InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
      exists st' s', run (execute_CSRImm c imm rd op) st = Some (RETIRE_SUCCESS, st')
        /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) cnum))) s = ONormal tt s'
        /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
    Proof.
      intros HI Hp Hm.
      pose proof (run_CSRImm_genK c rdv wres wst (fun (_: sstate) (_: mword 32) => True) K
        hRead (fun st v _ => hWrite st v) hCheck hExt hCbW hCbR hn344 hn144 imm rd op st Hp (hK st _ HI) (fun _ => I)) as R.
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
  End Gen2K.
End CntK.

Definition KMisa (st: sstate) : Prop := st misa = misa_coeur.

Lemma InvM_KMisa (st: sstate) (cs: PrivRegs) : InvM st cs -> KMisa st.
Proof. intros (Hinv & _ & _). destruct Hinv as (_ & _ & _ & _ & _ & Hm). exact Hm. Qed.

(** CSR 0x306 : mcounteren *)
Lemma m306_read : read_CSR (Ox"306") = (read_reg mcounteren >>= fun w => returnM (zero_extend' 32 w)).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Definition m306_rdv (st: sstate) : mword 32 := zero_extend' 32 (st mcounteren).
Definition m306_wres (st: sstate) (v: mword 32) : mword 32 := zero_extend' 32 (legalize_mcounteren (st mcounteren) v).
Definition m306_wst (st: sstate) (v: mword 32) : sstate := supd st mcounteren (legalize_mcounteren (st mcounteren) v).
Lemma m306_hRead (st: sstate) : run (read_CSR (Ox"306")) st = Some (m306_rdv st, st).
Proof. rewrite m306_read. reflexivity. Qed.
Lemma m306_write (v: mword 32) : write_CSR (Ox"306") v =
  (read_reg mcounteren >>= fun w => write_reg mcounteren (legalize_mcounteren w v) >> (read_reg mcounteren >>= fun w2 => returnM (Ok (zero_extend' 32 w2)))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m306_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"306") v) st = Some (Ok (m306_wres st v), m306_wst st v).
Proof.
  rewrite m306_write, run_read_reg_bind. cbv beta iota. rewrite run_write_reg_bind0, run_read_reg_bind. cbv beta iota. rewrite run_ret.
  unfold m306_wres, m306_wst. rewrite supd_same. reflexivity.
Qed.
Lemma m306_fr (st: sstate) (v: mword 32) (r: register) : prot r -> m306_wst st v r = st r.
Proof. intros Hp. unfold m306_wst. exact (prot_ne mcounteren ltac:(prot_ne_tac) _ _ r Hp). Qed.
Lemma m306_check (acc: CSRAccessType) (st: sstate) : KMisa st -> run (check_CSR_result (Ox"306") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. unfold KMisa. intros Hm. destruct acc; (vm_compute; try rewrite Hm; vm_compute; reflexivity). Qed.
Lemma m306_ext (acc: CSRAccessType) : ext_check_CSR (Ox"306") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m306_lookup : Spec.CSR.lookupCSR 774 = Spec.CSR.MCounterEn.
Proof. vm_compute. reflexivity. Qed.
Lemma m306_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 774 8 10)))
    (andb (Z.eqb (bitSlice 774 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 774)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m306_n344 : eq_vec (Ox"306" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m306_n144 : eq_vec (Ox"306" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m306_wcb (st: sstate) v : run (csr_id_write_callback (Ox"306") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m306_rcb (st: sstate) v : run (csr_id_read_callback (Ox"306") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I306.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m306_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MCounterEn) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m306_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MCounterEn v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_306_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"306") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 774))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cntK_reg (Ox"306") 774 Spec.CSR.MCounterEn m306_rdv m306_wres m306_wst KMisa
      m306_hRead m306_hWrite m306_check m306_ext m306_wcb m306_rcb m306_n344 m306_n144 m306_lookup m306_hGet m306_hSet m306_perm
      m306_fr InvM_KMisa op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_306_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"306") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 774))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cntK_imm (Ox"306") 774 Spec.CSR.MCounterEn m306_rdv m306_wres m306_wst KMisa
      m306_hRead m306_hWrite m306_check m306_ext m306_wcb m306_rcb m306_n344 m306_n144 m306_lookup m306_hGet m306_hSet m306_perm
      m306_fr InvM_KMisa op imm rd st s).
  Qed.
End I306.

(** menvcfg (0x30A) et menvcfgh (0x31A) : [legalize_menvcfg] est sans état dans notre configuration (aucune des neuf extensions qu'elle consulte n'est présente :
    [hartSupports] et [currentlyEnabled] rendent [false]), donc l'écriture est une fonction pure [lme] de l'ancienne valeur et de la nouvelle ; menvcfg n'est pas protégé par [InvM]. *)
Lemma lm_t1 : hartSupports Ext_Zicfilp = returnM false. Proof. vm_compute. reflexivity. Qed.
Lemma lm_t2 : hartSupports Ext_Zicfiss = returnM false. Proof. vm_compute. reflexivity. Qed.
Lemma lm_t3 : currentlyEnabled Ext_Zicboz = returnM false. Proof. vm_compute. reflexivity. Qed.
Lemma lm_t4 : currentlyEnabled Ext_Zicbom = returnM false. Proof. vm_compute. reflexivity. Qed.
Lemma lm_t5 : currentlyEnabled Ext_Sstc = returnM false. Proof. vm_compute. reflexivity. Qed.
Lemma lm_t6 : currentlyEnabled Ext_Smnpm = returnM false. Proof. vm_compute. reflexivity. Qed.
Lemma lm_t7 : hartSupports Ext_Ssdbltrp = returnM false. Proof. vm_compute. reflexivity. Qed.
Lemma lm_t8 : currentlyEnabled Ext_Svadu = returnM false. Proof. vm_compute. reflexivity. Qed.
Lemma lm_t9 : currentlyEnabled Ext_Svpbmt = returnM false. Proof. vm_compute. reflexivity. Qed.

Lemma legalize_menvcfg_ret (o v: mword 64) : exists x, legalize_menvcfg o v = returnM x.
Proof.
  unfold legalize_menvcfg. rewrite lm_t1, lm_t2, lm_t3, lm_t4, lm_t5, lm_t6, lm_t7, lm_t8, lm_t9.
  cbv [bind returnM]. eexists. reflexivity.
Qed.

Definition lme (o v: mword 64) : mword 64 :=
  match legalize_menvcfg o v with Interface.Ret a => a | _ => o end.

Lemma lme_ret (o v: mword 64) : legalize_menvcfg o v = returnM (lme o v).
Proof. destruct (legalize_menvcfg_ret o v) as [x Hx]. rewrite Hx. unfold lme. rewrite Hx. reflexivity. Qed.

(** CSR 0x30A : menvcfg *)
Lemma m30A_read : read_CSR (Ox"30A") = (read_reg menvcfg >>= fun w => returnM (subrange_vec_dec w 31 0)).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Definition m30A_rdv (st: sstate) : mword 32 := subrange_vec_dec (st menvcfg) 31 0.
Definition m30A_nv (st: sstate) (v: mword 32) : mword 64 := concat_vec (subrange_vec_dec (st menvcfg) 63 32) v.
Definition m30A_wres (st: sstate) (v: mword 32) : mword 32 := subrange_vec_dec (lme (st menvcfg) (m30A_nv st v)) 31 0.
Definition m30A_wst (st: sstate) (v: mword 32) : sstate := supd st menvcfg (lme (st menvcfg) (m30A_nv st v)).
Lemma m30A_hRead (st: sstate) : run (read_CSR (Ox"30A")) st = Some (m30A_rdv st, st).
Proof. rewrite m30A_read. reflexivity. Qed.
Lemma m30A_write (v: mword 32) : write_CSR (Ox"30A") v =
  (read_reg menvcfg >>= fun w1 => read_reg menvcfg >>= fun w2 => legalize_menvcfg w1 (concat_vec (subrange_vec_dec w2 63 32) v) >>= fun w3 =>
   write_reg menvcfg w3 >> (read_reg menvcfg >>= fun w4 => returnM (Ok (subrange_vec_dec w4 31 0)))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m30A_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"30A") v) st = Some (Ok (m30A_wres st v), m30A_wst st v).
Proof.
  rewrite m30A_write, run_read_reg_bind. cbv beta iota. rewrite run_read_reg_bind. cbv beta iota.
  rewrite lme_ret, run_bind, run_ret. cbv beta iota.
  rewrite run_write_reg_bind0, run_read_reg_bind. cbv beta iota. rewrite run_ret.
  unfold m30A_wres, m30A_wst. rewrite supd_same. reflexivity.
Qed.
Lemma m30A_fr (st: sstate) (v: mword 32) (r: register) : prot r -> m30A_wst st v r = st r.
Proof. intros Hp. unfold m30A_wst. exact (prot_ne menvcfg ltac:(prot_ne_tac) _ _ r Hp). Qed.
Lemma m30A_check (acc: CSRAccessType) (st: sstate) : KMisa st -> run (check_CSR_result (Ox"30A") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. unfold KMisa. intros Hm. destruct acc; (vm_compute; try rewrite Hm; vm_compute; reflexivity). Qed.
Lemma m30A_ext (acc: CSRAccessType) : ext_check_CSR (Ox"30A") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m30A_lookup : Spec.CSR.lookupCSR 778 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m30A_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 778 8 10)))
    (andb (Z.eqb (bitSlice 778 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 778)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m30A_n344 : eq_vec (Ox"30A" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m30A_n144 : eq_vec (Ox"30A" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m30A_wcb (st: sstate) v : run (csr_id_write_callback (Ox"30A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m30A_rcb (st: sstate) v : run (csr_id_read_callback (Ox"30A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I30A.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m30A_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m30A_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_30A_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"30A") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 778))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cntK_reg (Ox"30A") 778 Spec.CSR.InvalidCSR m30A_rdv m30A_wres m30A_wst KMisa
      m30A_hRead m30A_hWrite m30A_check m30A_ext m30A_wcb m30A_rcb m30A_n344 m30A_n144 m30A_lookup m30A_hGet m30A_hSet m30A_perm
      m30A_fr InvM_KMisa op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_30A_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"30A") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 778))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cntK_imm (Ox"30A") 778 Spec.CSR.InvalidCSR m30A_rdv m30A_wres m30A_wst KMisa
      m30A_hRead m30A_hWrite m30A_check m30A_ext m30A_wcb m30A_rcb m30A_n344 m30A_n144 m30A_lookup m30A_hGet m30A_hSet m30A_perm
      m30A_fr InvM_KMisa op imm rd st s).
  Qed.
End I30A.

(** CSR 0x31A : menvcfgh *)
Lemma m31A_read : read_CSR (Ox"31A") = (read_reg menvcfg >>= fun w => returnM (subrange_vec_dec w 63 32)).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Definition m31A_rdv (st: sstate) : mword 32 := subrange_vec_dec (st menvcfg) 63 32.
Definition m31A_nv (st: sstate) (v: mword 32) : mword 64 := concat_vec v (subrange_vec_dec (st menvcfg) 31 0).
Definition m31A_wres (st: sstate) (v: mword 32) : mword 32 := subrange_vec_dec (lme (st menvcfg) (m31A_nv st v)) 63 32.
Definition m31A_wst (st: sstate) (v: mword 32) : sstate := supd st menvcfg (lme (st menvcfg) (m31A_nv st v)).
Lemma m31A_hRead (st: sstate) : run (read_CSR (Ox"31A")) st = Some (m31A_rdv st, st).
Proof. rewrite m31A_read. reflexivity. Qed.
Lemma m31A_write (v: mword 32) : write_CSR (Ox"31A") v =
  (read_reg menvcfg >>= fun w1 => read_reg menvcfg >>= fun w2 => legalize_menvcfg w1 (concat_vec v (subrange_vec_dec w2 31 0)) >>= fun w3 =>
   write_reg menvcfg w3 >> (read_reg menvcfg >>= fun w4 => returnM (Ok (subrange_vec_dec w4 63 32)))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m31A_hWrite (st: sstate) (v: mword 32) : run (write_CSR (Ox"31A") v) st = Some (Ok (m31A_wres st v), m31A_wst st v).
Proof.
  rewrite m31A_write, run_read_reg_bind. cbv beta iota. rewrite run_read_reg_bind. cbv beta iota.
  rewrite lme_ret, run_bind, run_ret. cbv beta iota.
  rewrite run_write_reg_bind0, run_read_reg_bind. cbv beta iota. rewrite run_ret.
  unfold m31A_wres, m31A_wst. rewrite supd_same. reflexivity.
Qed.
Lemma m31A_fr (st: sstate) (v: mword 32) (r: register) : prot r -> m31A_wst st v r = st r.
Proof. intros Hp. unfold m31A_wst. exact (prot_ne menvcfg ltac:(prot_ne_tac) _ _ r Hp). Qed.
Lemma m31A_check (acc: CSRAccessType) (st: sstate) : KMisa st -> run (check_CSR_result (Ox"31A") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. unfold KMisa. intros Hm. destruct acc; (vm_compute; try rewrite Hm; vm_compute; reflexivity). Qed.
Lemma m31A_ext (acc: CSRAccessType) : ext_check_CSR (Ox"31A") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m31A_lookup : Spec.CSR.lookupCSR 794 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m31A_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 794 8 10)))
    (andb (Z.eqb (bitSlice 794 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 794)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m31A_n344 : eq_vec (Ox"31A" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m31A_n144 : eq_vec (Ox"31A" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m31A_wcb (st: sstate) v : run (csr_id_write_callback (Ox"31A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m31A_rcb (st: sstate) v : run (csr_id_read_callback (Ox"31A") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I31A.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m31A_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m31A_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_31A_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"31A") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 794))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cntK_reg (Ox"31A") 794 Spec.CSR.InvalidCSR m31A_rdv m31A_wres m31A_wst KMisa
      m31A_hRead m31A_hWrite m31A_check m31A_ext m31A_wcb m31A_rcb m31A_n344 m31A_n144 m31A_lookup m31A_hGet m31A_hSet m31A_perm
      m31A_fr InvM_KMisa op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_31A_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"31A") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 794))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cntK_imm (Ox"31A") 794 Spec.CSR.InvalidCSR m31A_rdv m31A_wres m31A_wst KMisa
      m31A_hRead m31A_hWrite m31A_check m31A_ext m31A_wcb m31A_rcb m31A_n344 m31A_n144 m31A_lookup m31A_hGet m31A_hSet m31A_perm
      m31A_fr InvM_KMisa op imm rd st s).
  Qed.
End I31A.
