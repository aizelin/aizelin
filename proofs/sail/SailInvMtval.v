(** * Conservation de [InvM] par les Zicsr sur [mtval]

    [mtval] n'est pas dans [InvM] : l'écriture de Sail ne change que [mtval], celle de la spécification que [r_mtval].  Les instances
    0x343 de [SailCsrInst] fournissent les lemmes de lecture et d'écriture ; [InvM_CSR_343_reg] et [InvM_CSR_343_imm] : les deux côtés
    réussissent et [InvM] est conservé (la relation [rel] n'est pas énoncée : une lecture de [mtval] la perd, Sail et la spécification
    n'y mettent pas les mêmes valeurs).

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
  Aizelin.Sail.SailIllegalEq Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrapEq
  Aizelin.Sail.SailMretBits Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailInvTbl.
Import Defs.
Local Open Scope Z_scope.

Definition prot_same_mt (st st': sstate) : Prop := forall r, prot r -> r <> mtval -> st' r = st r.

Lemma csr_rel_N_frame_mt st st' cs : prot_same_mt st st' -> csr_rel csr_tblN st cs -> csr_rel csr_tblN st' cs.
Proof.
  intros Hf H e He. pose proof (H e He) as Hh. cbn [csr_tblN In] in He.
  repeat (destruct He as [<-|He]); try contradiction;
    (cbn -[apc] in Hh |- *;
     repeat (first [ rewrite (Hf _ prot_pmpcfg ltac:(discriminate)) | rewrite (Hf _ prot_pmpaddr ltac:(discriminate)) | rewrite (Hf _ prot_mscratch ltac:(discriminate))
                   | rewrite (Hf _ prot_mepc ltac:(discriminate)) | rewrite (Hf _ prot_mcause ltac:(discriminate)) ]); exact Hh).
Qed.

Lemma InvM_of_frame_mt (st st': sstate) (cs cs': PrivRegs) :
  prot_same_mt st st' -> InvM st cs ->
  (forall e, In e csr_tblN -> snd e cs' = snd e cs) ->
  r_mie cs' = r_mie cs -> r_mpie cs' = r_mpie cs -> r_mpp cs' = r_mpp cs -> r_mprv cs' = r_mprv cs -> r_tw cs' = r_tw cs ->
  r_mtvb cs' = r_mtvb cs -> InvM st' cs'.
Proof.
  intros Hs ((H1 & H2 & H3 & H4 & H5 & H6) & H7 & H8) Hn E1 E2 E3 E4 E5 E6.
  pose proof (csr_rel_N_frame_mt st st' cs Hs H1) as C1.
  refine (conj (conj _ (conj _ (conj _ (conj _ (conj _ _))))) (conj _ _)).
  - intros e He. rewrite (Hn e He). exact (C1 e He).
  - unfold mst_rel in *. rewrite (Hs _ prot_mstatus ltac:(discriminate)), E1, E2, E3, E4. exact H2.
  - unfold mtv_rel in *. rewrite (Hs _ prot_mtvec ltac:(discriminate)), E6. exact H3.
  - rewrite E3. exact H4.
  - unfold tb. rewrite (Hs _ prot_mstatus ltac:(discriminate)). exact H5.
  - rewrite (Hs _ prot_misa ltac:(discriminate)). exact H6.
  - rewrite (Hs _ prot_mstatus ltac:(discriminate)). exact H7.
  - rewrite (Hs _ prot_mstatus ltac:(discriminate)), E5. exact H8.
Qed.

Lemma invM_noncsr_mt (st st': sstate) (cs: PrivRegs) : prot_same_mt st st' -> InvM st cs -> InvM st' cs.
Proof. intros Hs HI. refine (InvM_of_frame_mt st st' cs cs Hs HI _ _ _ _ _ _ _); try reflexivity. Qed.

Lemma csr_res_ps_mt (rdv: sstate -> mword 32) (wst: sstate -> mword 32 -> sstate) (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) :
  (forall v' r, prot r -> r <> mtval -> wst st v' r = st r) -> prot_same_mt st (csr_res rdv wst op v rd isz st).
Proof.
  intros Hw r Hp Hn. unfold csr_res. destruct op.
  - rewrite (prot_same_sset _ _ _ r Hp). apply Hw; assumption.
  - destruct isz; rewrite (prot_same_sset _ _ _ r Hp); [reflexivity | apply Hw; assumption].
  - destruct isz; rewrite (prot_same_sset _ _ _ r Hp); [reflexivity | apply Hw; assumption].
Qed.

Lemma supd_mtval_prot (st: sstate) (x: mword 32) (r: register) : prot r -> r <> mtval -> supd st mtval x r = st r.
Proof. intros _ Hn. apply supd_other. intros E. apply Hn. symmetry. exact E. Qed.

Section M.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma mtval_tbl (cs: PrivRegs) (u: Z) (e: csr_entry) : In e csr_tblN -> snd e (set_mtval cs u) = snd e cs.
  Proof. exact (tblN_snd_mt e cs u). Qed.

  Lemma mtval_res (op: csrop) (xm: W) (isz: bool) (rd: Z) (s: MPrivMachine) (st st': sstate) :
    prot_same_mt st st' -> InvM st (mpcsrs s) ->
    InvM st' (mpcsrs (spec_res r_mtval set_mtval op xm isz rd s)).
  Proof.
    intros Hps HI.
    destruct (spec_res_form r_mtval set_mtval op xm isz rd s) as [E|[u E]]; rewrite E.
    - exact (invM_noncsr_mt st st' _ Hps HI).
    - refine (InvM_of_frame_mt st st' _ _ Hps HI _ _ _ _ _ _ _).
      + intros e He. exact (mtval_tbl _ u e He).
      + destruct (mpcsrs s). reflexivity.
      + destruct (mpcsrs s). reflexivity.
      + destruct (mpcsrs s). reflexivity.
      + destruct (mpcsrs s). reflexivity.
      + destruct (mpcsrs s). reflexivity.
      + destruct (mpcsrs s). reflexivity.
  Qed.

  Theorem InvM_CSR_343_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"343") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 835))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    intros HI Hp Hm.
    pose proof (run_CSRReg_gen (Ox"343") (fun st : sstate => st mtval) (fun (_: sstate) (v: mword 32) => v)
      (fun (st: sstate) (v: mword 32) => supd st mtval v) (fun (_: sstate) (_: mword 32) => True)
      m343_hRead (fun st v _ => m343_hWrite st v) m343_check m343_ext m343_wcb m343_rcb m343_n344 m343_n144 rs1 rd op st Hp (fun _ => I)) as R.
    set (st' := csr_res (fun st : sstate => st mtval) (fun (st: sstate) (v: mword 32) => supd st mtval v) op (sget st (ridx rs1)) rd (generic_eq rs1 zreg) st) in *.
    assert (Hps: prot_same_mt st st') by exact (csr_res_ps_mt _ _ op _ rd _ st (fun v' r Hr Hn => supd_mtval_prot st _ r Hr Hn)).
    refine (ex_intro _ st' (ex_intro _ (spec_res r_mtval set_mtval op (MinimalMMIO.getReg (sregs s) (ridx rs1)) (Z.eqb (ridx rs1) 0) (ridx rd) s) (conj R (conj _ (conj _ _))))).
    - destruct op; cbv [csr_ci_reg].
      + rewrite (gen_Csrrw 835 Spec.CSR.MTVal r_mtval set_mtval m343_lookup m343_hGet m343_hSet m343_perm (ridx rd) (ridx rs1) s Hm). reflexivity.
      + rewrite (gen_Csrrs 835 Spec.CSR.MTVal r_mtval set_mtval m343_lookup m343_hGet m343_hSet m343_perm (ridx rd) (ridx rs1) s Hm). reflexivity.
      + rewrite (gen_Csrrc 835 Spec.CSR.MTVal r_mtval set_mtval m343_lookup m343_hGet m343_hSet m343_perm (ridx rd) (ridx rs1) s Hm). reflexivity.
    - exact (mtval_res op _ _ _ s st st' Hps HI).
    - rewrite (Hps _ prot_priv ltac:(discriminate)). exact Hp.
  Qed.

  Theorem InvM_CSR_343_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"343") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 835))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    intros HI Hp Hm.
    pose proof (run_CSRImm_gen (Ox"343") (fun st : sstate => st mtval) (fun (_: sstate) (v: mword 32) => v)
      (fun (st: sstate) (v: mword 32) => supd st mtval v) (fun (_: sstate) (_: mword 32) => True)
      m343_hRead (fun st v _ => m343_hWrite st v) m343_check m343_ext m343_wcb m343_rcb m343_n344 m343_n144 imm rd op st Hp (fun _ => I)) as R.
    set (st' := csr_res (fun st : sstate => st mtval) (fun (st: sstate) (v: mword 32) => supd st mtval v) op (zero_extend' 32 imm) rd (eq_vec imm (zeros' 5)) st) in *.
    assert (Hps: prot_same_mt st st') by exact (csr_res_ps_mt _ _ op _ rd _ st (fun v' r Hr Hn => supd_mtval_prot st _ r Hr Hn)).
    refine (ex_intro _ st' (ex_intro _ (spec_res r_mtval set_mtval op (Zmod.of_Z (2 ^ 32) (uint imm) : W) (Z.eqb (uint imm) 0) (ridx rd) s) (conj R (conj _ (conj _ _))))).
    - destruct op; cbv [csr_ci_imm].
      + rewrite (gen_Csrrwi 835 Spec.CSR.MTVal r_mtval set_mtval m343_lookup m343_hGet m343_hSet m343_perm (ridx rd) (uint imm) s Hm). reflexivity.
      + rewrite (gen_Csrrsi 835 Spec.CSR.MTVal r_mtval set_mtval m343_lookup m343_hGet m343_hSet m343_perm (ridx rd) (uint imm) s Hm). reflexivity.
      + rewrite (gen_Csrrci 835 Spec.CSR.MTVal r_mtval set_mtval m343_lookup m343_hGet m343_hSet m343_perm (ridx rd) (uint imm) s Hm). reflexivity.
    - exact (mtval_res op _ _ _ s st st' Hps HI).
    - rewrite (Hps _ prot_priv ltac:(discriminate)). exact Hp.
  Qed.
End M.
