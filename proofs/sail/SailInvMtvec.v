(** * Conservation de [Inv] par les Zicsr sur [mtvec]

    L'état final de Sail est [csr_res] (explicite, [SailCsrGen.v]) et celui de la spécification est donné par
    [gen_Csrrw] etc. ([SailCsrSpecGen.v]) : les registres protégés autres que [mtvec] ne bougent pas, et les champs de
    [PrivRegs] autres que [mtvb] et [mtvm] non plus.  Hypothèse en plus de [Inv] : [r_mtvm = 0] (la spécification ne
    range que 0 dans [mtvm]). *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec
  Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrInst Aizelin.Sail.SailMret Aizelin.Sail.SailMretBits Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrap
  Aizelin.Sail.SailDecode Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailTrapEq Aizelin.Sail.SailIllegalEq Aizelin.Sail.SailFrame
  Aizelin.Sail.SailInv Aizelin.Sail.SailCsrMtvec.
Import Defs.
Local Open Scope Z_scope.

(** Registres protégés autres que [mtvec] : conservés par [csr_res] pour [mtvec]. *)
Lemma csr_res_prot (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) (r: register) :
  prot r -> r <> mtvec ->
  csr_res (fun st : sstate => st mtvec) (fun (st: sstate) (v: mword 32) => supd st mtvec (tvl v)) op v rd isz st r = st r.
Proof.
  intros Hp Hn. unfold csr_res.
  assert (Hw : forall (st0: sstate) (v0: mword 32), supd st0 mtvec (tvl v0) r = st0 r).
  { intros st0 v0. apply supd_other. intros E. apply Hn. symmetry. exact E. }
  destruct op.
  - rewrite (prot_same_sset _ _ _ r Hp). apply Hw.
  - destruct isz; rewrite (prot_same_sset _ _ _ r Hp); [reflexivity | apply Hw].
  - destruct isz; rewrite (prot_same_sset _ _ _ r Hp); [reflexivity | apply Hw].
Qed.

Lemma prot_neq_mtvec_entries : forall r, prot r -> r <> mtvec -> True. Proof. intros; exact I. Qed.

Lemma csr_rel_N_frame_nm st st' cs : (forall r, prot r -> r <> mtvec -> st' r = st r) -> csr_rel csr_tblN st cs -> csr_rel csr_tblN st' cs.
Proof.
  intros Hf H e He. pose proof (H e He) as Hh. cbn [csr_tblN In] in He.
  repeat (destruct He as [<-|He]); try contradiction;
    (cbn -[apc] in Hh |- *;
     repeat (first [ rewrite (Hf _ prot_pmpcfg ltac:(discriminate)) | rewrite (Hf _ prot_pmpaddr ltac:(discriminate)) | rewrite (Hf _ prot_mscratch ltac:(discriminate))
                   | rewrite (Hf _ prot_mepc ltac:(discriminate)) | rewrite (Hf _ prot_mcause ltac:(discriminate)) ]); exact Hh).
Qed.

Lemma tblN_wr (st': sstate) cs u : csr_rel csr_tblN st' cs -> csr_rel csr_tblN st' (wr_tv cs u).
Proof.
  intros H e He. specialize (H e He). cbn [csr_tblN In] in He.
  repeat (destruct He as [<-|He]); try contradiction; exact H.
Qed.

Lemma inv_assemble (st st': sstate) (cs cs': PrivRegs) :
  Inv st cs -> r_mtvm cs = 0 -> (forall r, prot r -> r <> mtvec -> st' r = st r) ->
  (cs' = cs \/ exists u, cs' = wr_tv cs u) -> csr_rel csr_tblV st' cs' ->
  Inv st' cs' /\ r_mtvm cs' = 0.
Proof.
  intros (H1 & H2 & H3 & H4 & H5 & H6) Hm0 Hf Hc Hv.
  assert (Hm' : r_mtvm cs' = 0) by (destruct Hc as [->|[u ->]]; [exact Hm0 | reflexivity]).
  assert (Hmst : mst_rel st' cs').
  { destruct H2 as (a & b & c & d). unfold mst_rel. rewrite (Hf _ prot_mstatus ltac:(discriminate)).
    destruct Hc as [->|[u ->]]; [exact (conj a (conj b (conj c d))) | exact (conj a (conj b (conj c d)))]. }
  assert (Hcn : csr_rel csr_tblN st' cs').
  { destruct Hc as [->|[u ->]]; [exact (csr_rel_N_frame_nm st st' cs Hf H1) | exact (tblN_wr st' cs u (csr_rel_N_frame_nm st st' cs Hf H1))]. }
  assert (Hmtv : mtv_rel st' cs').
  { pose proof (Hv e_mtvec (or_introl eq_refl)) as E. cbn [fst snd] in E. unfold e_mtvec in E. cbn in E.
    rewrite Hm', Z.lor_0_r, Z.shiftl_mul_pow2 in E by lia. change (2 ^ 2) with 4 in E. pose proof (uint_range32 (st' mtvec)) as R. change (2 ^ 32) with 4294967296 in R. unfold mtv_rel. split; [lia | change (2 ^ 30) with 1073741824; lia]. }
  refine (conj (conj Hcn (conj Hmst (conj Hmtv (conj _ (conj _ _))))) Hm').
  - destruct Hc as [->|[u ->]]; exact H4.
  - unfold tb. rewrite (Hf _ prot_mstatus ltac:(discriminate)). exact H5.
  - rewrite (Hf _ prot_misa ltac:(discriminate)). exact H6.
Qed.

Ltac spec_cases :=
  unfold SailCsrSpecGen.setS, upd_regs; cbn [mpcsrs];
  repeat (match goal with |- context [if ?c then _ else _] => destruct c end);
  first [ (left; reflexivity) | (right; eexists; reflexivity) ].

Section Inv.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  Lemma tv_hv (st: sstate) cs : mtv_rel st cs -> r_mtvm cs = 0 -> csr_rel csr_tblV st cs.
  Proof.
    intros [H _] Hm0 e [<-|[]]. unfold e_mtvec. cbn [fst snd]. rewrite H, Hm0, Z.lor_0_r, Z.shiftl_mul_pow2 by lia. change (2 ^ 2) with 4. lia.
  Qed.

  Lemma tv_ok (st: sstate) cs : mtv_rel st cs -> uint (st mtvec) mod 4 = 0.
  Proof. intros [H _]. rewrite H, Z.mul_comm. apply Z.mod_mul. lia. Qed.

  Theorem Inv_CSR_305_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    Inv st (mpcsrs s) -> r_mtvm (mpcsrs s) = 0 -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"305") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 773))) s = ONormal tt s'
      /\ rel st' s' /\ Inv st' (mpcsrs s') /\ r_mtvm (mpcsrs s') = 0.
  Proof.
    intros Hinv Hm0 Hrel Hp Hm. pose proof Hinv as (_ & _ & H3 & _).
    pose proof (tv_ok st _ H3) as Hok. pose proof (tv_hv st _ H3 Hm0) as Hv.
    destruct (equiv_CSR_305_reg op rs1 rd st s Hrel Hv Hp Hm Hok) as (st' & s' & R & E & Hr & Hcv).
    assert (R' : run (execute_CSRReg (Ox"305") rs1 rd op) st = Some (RETIRE_SUCCESS, csr_res (fun st : sstate => st mtvec) (fun (st: sstate) (v: mword 32) => supd st mtvec (tvl v)) op (sget st (ridx rs1)) rd (generic_eq rs1 zreg) st)).
    { exact (run_CSRReg_gen (Ox"305") (fun st : sstate => st mtvec) (fun (_: sstate) (v: mword 32) => tvl v) (fun (st: sstate) (v: mword 32) => supd st mtvec (tvl v))
        (fun st _ => uint (st mtvec) mod 4 = 0) m305_hRead (fun st v Hk => m305_hWrite st v Hk) m305_check m305_ext m305_wcb m305_rcb m305_n344 m305_n144
        rs1 rd op st Hp (fun _ => Hok)). }
    rewrite R' in R. injection R as Hst'.
    assert (Hf : forall r, prot r -> r <> mtvec -> st' r = st r).
    { intros r Hr1 Hr2. rewrite <- Hst'. apply csr_res_prot; assumption. }
    assert (Hcs : mpcsrs s' = mpcsrs s \/ exists u, mpcsrs s' = wr_tv (mpcsrs s) u).
    { destruct op; cbv [csr_ci_reg] in E.
      - rewrite (gen_Csrrw 773 Spec.CSR.MTVec g_tv wr_tv m305_lookup m305_hGet m305_hSet m305_perm (ridx rd) (ridx rs1) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases.
      - rewrite (gen_Csrrs 773 Spec.CSR.MTVec g_tv wr_tv m305_lookup m305_hGet m305_hSet m305_perm (ridx rd) (ridx rs1) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases.
      - rewrite (gen_Csrrc 773 Spec.CSR.MTVec g_tv wr_tv m305_lookup m305_hGet m305_hSet m305_perm (ridx rd) (ridx rs1) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases. }
    exists st', s'. refine (conj _ (conj E (conj Hr _))).
    - rewrite R'. exact (f_equal (fun x => Some (RETIRE_SUCCESS, x)) Hst').
    - exact (inv_assemble st st' (mpcsrs s) (mpcsrs s') Hinv Hm0 Hf Hcs Hcv).
  Qed.

  Theorem Inv_CSR_305_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    Inv st (mpcsrs s) -> r_mtvm (mpcsrs s) = 0 -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"305") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 773))) s = ONormal tt s'
      /\ rel st' s' /\ Inv st' (mpcsrs s') /\ r_mtvm (mpcsrs s') = 0.
  Proof.
    intros Hinv Hm0 Hrel Hp Hm. pose proof Hinv as (_ & _ & H3 & _).
    pose proof (tv_ok st _ H3) as Hok. pose proof (tv_hv st _ H3 Hm0) as Hv.
    destruct (equiv_CSR_305_imm op imm rd st s Hrel Hv Hp Hm Hok) as (st' & s' & R & E & Hr & Hcv).
    assert (R' : run (execute_CSRImm (Ox"305") imm rd op) st = Some (RETIRE_SUCCESS, csr_res (fun st : sstate => st mtvec) (fun (st: sstate) (v: mword 32) => supd st mtvec (tvl v)) op (zero_extend' 32 imm) rd (eq_vec imm (zeros' 5)) st)).
    { exact (run_CSRImm_gen (Ox"305") (fun st : sstate => st mtvec) (fun (_: sstate) (v: mword 32) => tvl v) (fun (st: sstate) (v: mword 32) => supd st mtvec (tvl v))
        (fun st _ => uint (st mtvec) mod 4 = 0) m305_hRead (fun st v Hk => m305_hWrite st v Hk) m305_check m305_ext m305_wcb m305_rcb m305_n344 m305_n144
        imm rd op st Hp (fun _ => Hok)). }
    rewrite R' in R. injection R as Hst'.
    assert (Hf : forall r, prot r -> r <> mtvec -> st' r = st r).
    { intros r Hr1 Hr2. rewrite <- Hst'. apply csr_res_prot; assumption. }
    assert (Hcs : mpcsrs s' = mpcsrs s \/ exists u, mpcsrs s' = wr_tv (mpcsrs s) u).
    { destruct op; cbv [csr_ci_imm] in E.
      - rewrite (gen_Csrrwi 773 Spec.CSR.MTVec g_tv wr_tv m305_lookup m305_hGet m305_hSet m305_perm (ridx rd) (uint imm) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases.
      - rewrite (gen_Csrrsi 773 Spec.CSR.MTVec g_tv wr_tv m305_lookup m305_hGet m305_hSet m305_perm (ridx rd) (uint imm) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases.
      - rewrite (gen_Csrrci 773 Spec.CSR.MTVec g_tv wr_tv m305_lookup m305_hGet m305_hSet m305_perm (ridx rd) (uint imm) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases. }
    exists st', s'. refine (conj _ (conj E (conj Hr _))).
    - rewrite R'. exact (f_equal (fun x => Some (RETIRE_SUCCESS, x)) Hst').
    - exact (inv_assemble st st' (mpcsrs s) (mpcsrs s') Hinv Hm0 Hf Hcs Hcv).
  Qed.

End Inv.
