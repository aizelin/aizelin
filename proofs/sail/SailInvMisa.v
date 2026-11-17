(** * Conservation de [InvM] par les Zicsr sur [misa]

    Sail : [write_CSR 0x301] lit [misa], le légalise par [legalize_misa] et le réécrit ; avec [misa = misa_coeur] (extensions I, M, U),
    [legalize_misa misa_coeur v = misa_coeur] pour tout [v] ([legalize_misa_coeur]) : l'écriture ne change aucun registre protégé.
    Spécification : [setCSR MISA] ne fait rien ([Return tt]) et [getCSR MISA] rend [MXL << 30 | Extensions] = 0x40101100.
    [InvM_CSR_301_reg] et [InvM_CSR_301_imm] : les deux côtés réussissent et [InvM] est conservé (la relation [rel] n'est pas énoncée).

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
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailDecode Aizelin.Sail.SailMret Aizelin.Sail.SailFrame Aizelin.Sail.SailInv
  Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailInvTbl.
Import Defs.
Local Open Scope Z_scope.

Lemma hsA : hartSupports Ext_A = returnM false. Proof. reflexivity. Qed.
Lemma hsB : hartSupports Ext_B = returnM false. Proof. reflexivity. Qed.
Lemma hsC : hartSupports Ext_C = returnM false. Proof. reflexivity. Qed.
Lemma hsM : hartSupports Ext_M = returnM true. Proof. reflexivity. Qed.
Lemma hsF : hartSupports Ext_F = returnM false. Proof. reflexivity. Qed.
Lemma hsD : hartSupports Ext_D = returnM false. Proof. reflexivity. Qed.
Lemma hsV : hartSupports Ext_V = returnM false. Proof. reflexivity. Qed.
Lemma hsU : hartSupports Ext_U = returnM true. Proof. reflexivity. Qed.
Lemma hsS : hartSupports Ext_S = returnM false. Proof. reflexivity. Qed.
Lemma hsH : hartSupports Ext_H = returnM false. Proof. reflexivity. Qed.

Lemma legalize_misa_coeur (v: mword 32) : legalize_misa misa_coeur v = returnM misa_coeur.
Proof.
  unfold legalize_misa. cbv beta zeta.
  rewrite hsA, hsB, hsC, hsM, hsF, hsD, hsV, hsU, hsS, hsH.
  vm_compute. reflexivity.
Qed.

Lemma m301_read : read_CSR (Ox"301") = read_reg misa.
Proof. unfold read_CSR. sel. reflexivity. Qed.

Lemma m301_write (v: mword 32) : write_CSR (Ox"301") v =
  (read_reg misa >>= fun w0 => legalize_misa w0 v >>= fun w1 => write_reg misa w1 >> (read_reg misa >>= fun w2 => returnM (Ok w2))).
Proof. unfold write_CSR. sel. reflexivity. Qed.

Lemma m301_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"301") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m301_ext (acc: CSRAccessType) : ext_check_CSR (Ox"301") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m301_lookup : Spec.CSR.lookupCSR 769 = Spec.CSR.MISA.
Proof. vm_compute. reflexivity. Qed.
Lemma m301_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 769 8 10)))
    (andb (Z.eqb (bitSlice 769 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 769)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m301_n344 : eq_vec (Ox"301" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m301_n144 : eq_vec (Ox"301" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m301_wcb (st: sstate) v : run (csr_id_write_callback (Ox"301") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m301_rcb (st: sstate) v : run (csr_id_read_callback (Ox"301") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Lemma m301_hRead (st: sstate) : run (read_CSR (Ox"301")) st = Some ((fun st : sstate => st misa) st, st).
Proof. rewrite m301_read. reflexivity. Qed.

Lemma m301_hWrite (st: sstate) (v: mword 32) : st misa = misa_coeur ->
  run (write_CSR (Ox"301") v) st = Some (Ok ((fun (_: sstate) (_: mword 32) => misa_coeur) st v), (fun (st: sstate) (_: mword 32) => supd st misa misa_coeur) st v).
Proof.
  intros Hm. rewrite m301_write, run_read_reg_bind, Hm. cbv beta iota.
  rewrite legalize_misa_coeur.
  refine (eq_trans (run_bind _ _ st) _). rewrite run_ret. cbv beta iota.
  rewrite run_write_reg_bind0, run_read_reg_bind, supd_same. cbv beta iota. rewrite run_ret. reflexivity.
Qed.

Definition misa_const : Z := 1074794752.

Lemma supd_misa_prot (st: sstate) (r: register) : st misa = misa_coeur -> prot r -> supd st misa misa_coeur r = st r.
Proof.
  intros Hm Hp. unfold prot in Hp.
  destruct Hp as [H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]; subst r;
    first [ (rewrite supd_same; symmetry; exact Hm) | (rewrite supd_other by discriminate; reflexivity) ].
Qed.

Lemma csr_res_ps (rdv: sstate -> mword 32) (wst: sstate -> mword 32 -> sstate) (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) :
  (forall v' r, prot r -> wst st v' r = st r) -> prot_same st (csr_res rdv wst op v rd isz st).
Proof.
  intros Hw r Hp. unfold csr_res. destruct op.
  - rewrite (prot_same_sset _ _ _ r Hp). apply Hw; exact Hp.
  - destruct isz; rewrite (prot_same_sset _ _ _ r Hp); [reflexivity | apply Hw; exact Hp].
  - destruct isz; rewrite (prot_same_sset _ _ _ r Hp); [reflexivity | apply Hw; exact Hp].
Qed.

Section M.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m301_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MISA) s = ONormal ((fun _ : PrivRegs => misa_const) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m301_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MISA v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma spec_cs_same (op: csrop) (xm: W) (isz: bool) (rd: Z) (s: MPrivMachine) :
    mpcsrs (spec_res (fun _ : PrivRegs => misa_const) (fun (cs: PrivRegs) (_: Z) => cs) op xm isz rd s) = mpcsrs s.
  Proof.
    destruct (spec_res_form (fun _ : PrivRegs => misa_const) (fun (cs: PrivRegs) (_: Z) => cs) op xm isz rd s) as [E|[u E]]; exact E.
  Qed.

  Theorem InvM_CSR_301_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"301") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 769))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    intros HI Hp Hm. pose proof (proj1 HI) as Hinv. destruct Hinv as (_ & _ & _ & _ & _ & Hmisa).
    pose proof (run_CSRReg_gen (Ox"301") (fun st : sstate => st misa) (fun (_: sstate) (_: mword 32) => misa_coeur)
      (fun (st: sstate) (_: mword 32) => supd st misa misa_coeur) (fun (st: sstate) (_: mword 32) => st misa = misa_coeur)
      m301_hRead (fun st v Hk => m301_hWrite st v Hk) m301_check m301_ext m301_wcb m301_rcb m301_n344 m301_n144 rs1 rd op st Hp (fun _ => Hmisa)) as R.
    set (st' := csr_res (fun st : sstate => st misa) (fun (st: sstate) (_: mword 32) => supd st misa misa_coeur) op (sget st (ridx rs1)) rd (generic_eq rs1 zreg) st) in *.
    assert (Hps: prot_same st st') by exact (csr_res_ps _ _ op _ rd _ st (fun v' r Hr => supd_misa_prot st r Hmisa Hr)).
    refine (ex_intro _ st' (ex_intro _ (spec_res (fun _ : PrivRegs => misa_const) (fun (cs: PrivRegs) (_: Z) => cs) op (MinimalMMIO.getReg (sregs s) (ridx rs1)) (Z.eqb (ridx rs1) 0) (ridx rd) s) (conj R (conj _ (conj _ _))))).
    - destruct op; cbv [csr_ci_reg].
      + rewrite (gen_Csrrw 769 Spec.CSR.MISA (fun _ : PrivRegs => misa_const) (fun (cs: PrivRegs) (_: Z) => cs) m301_lookup m301_hGet m301_hSet m301_perm (ridx rd) (ridx rs1) s Hm). reflexivity.
      + rewrite (gen_Csrrs 769 Spec.CSR.MISA (fun _ : PrivRegs => misa_const) (fun (cs: PrivRegs) (_: Z) => cs) m301_lookup m301_hGet m301_hSet m301_perm (ridx rd) (ridx rs1) s Hm). reflexivity.
      + rewrite (gen_Csrrc 769 Spec.CSR.MISA (fun _ : PrivRegs => misa_const) (fun (cs: PrivRegs) (_: Z) => cs) m301_lookup m301_hGet m301_hSet m301_perm (ridx rd) (ridx rs1) s Hm). reflexivity.
    - rewrite spec_cs_same. exact (invM_noncsr st st' _ Hps HI).
    - rewrite (Hps _ prot_priv). exact Hp.
  Qed.

  Theorem InvM_CSR_301_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"301") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 769))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    intros HI Hp Hm. pose proof (proj1 HI) as Hinv. destruct Hinv as (_ & _ & _ & _ & _ & Hmisa).
    pose proof (run_CSRImm_gen (Ox"301") (fun st : sstate => st misa) (fun (_: sstate) (_: mword 32) => misa_coeur)
      (fun (st: sstate) (_: mword 32) => supd st misa misa_coeur) (fun (st: sstate) (_: mword 32) => st misa = misa_coeur)
      m301_hRead (fun st v Hk => m301_hWrite st v Hk) m301_check m301_ext m301_wcb m301_rcb m301_n344 m301_n144 imm rd op st Hp (fun _ => Hmisa)) as R.
    set (st' := csr_res (fun st : sstate => st misa) (fun (st: sstate) (_: mword 32) => supd st misa misa_coeur) op (zero_extend' 32 imm) rd (eq_vec imm (zeros' 5)) st) in *.
    assert (Hps: prot_same st st') by exact (csr_res_ps _ _ op _ rd _ st (fun v' r Hr => supd_misa_prot st r Hmisa Hr)).
    refine (ex_intro _ st' (ex_intro _ (spec_res (fun _ : PrivRegs => misa_const) (fun (cs: PrivRegs) (_: Z) => cs) op (Zmod.of_Z (2 ^ 32) (uint imm) : W) (Z.eqb (uint imm) 0) (ridx rd) s) (conj R (conj _ (conj _ _))))).
    - destruct op; cbv [csr_ci_imm].
      + rewrite (gen_Csrrwi 769 Spec.CSR.MISA (fun _ : PrivRegs => misa_const) (fun (cs: PrivRegs) (_: Z) => cs) m301_lookup m301_hGet m301_hSet m301_perm (ridx rd) (uint imm) s Hm). reflexivity.
      + rewrite (gen_Csrrsi 769 Spec.CSR.MISA (fun _ : PrivRegs => misa_const) (fun (cs: PrivRegs) (_: Z) => cs) m301_lookup m301_hGet m301_hSet m301_perm (ridx rd) (uint imm) s Hm). reflexivity.
      + rewrite (gen_Csrrci 769 Spec.CSR.MISA (fun _ : PrivRegs => misa_const) (fun (cs: PrivRegs) (_: Z) => cs) m301_lookup m301_hGet m301_hSet m301_perm (ridx rd) (uint imm) s Hm). reflexivity.
    - rewrite spec_cs_same. exact (invM_noncsr st st' _ Hps HI).
    - rewrite (Hps _ prot_priv). exact Hp.
  Qed.
End M.
