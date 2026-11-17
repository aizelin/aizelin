(** * Conservation de [InvM] par les Zicsr sur [mstatus]

    L'état final de Sail est [csr_res] pour [rdms]/[wst_ms] ; celui de la spécification est donné par [gen_Csrrw] etc. :
    soit [cs], soit [wr_ms cs u].  Les registres protégés autres que [mstatus] ne bougent pas, [mstatus] reste propre
    (la légalisation efface tout ce qui n'est pas dans les six champs).  [InvM] se reconstruit par [bits_of_tblM] depuis
    [csr_rel csr_tblM] du résultat de [equiv_CSR_300_reg]/[_imm].  Hypothèse en plus de [InvM] : le [MPP] écrit vaut 0 ou 3. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List Bool.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute
  riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailBitsZ Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec
  Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGenM
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrInst Aizelin.Sail.SailMret Aizelin.Sail.SailMretBits Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrap
  Aizelin.Sail.SailDecode Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailTrapEq Aizelin.Sail.SailIllegalEq Aizelin.Sail.SailFrame
  Aizelin.Sail.SailInv Aizelin.Sail.SailInvMtvec Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailCsrMstatusSpec Aizelin.Sail.SailCsrMstatusInst
  Aizelin.Sail.SailInvMs.
Import Defs.
Local Open Scope Z_scope.

Lemma wr_ms_keep (cs: PrivRegs) (u: Z) :
  r_mscratch (wr_ms cs u) = r_mscratch cs /\ r_mepc (wr_ms cs u) = r_mepc cs /\ r_mtval (wr_ms cs u) = r_mtval cs
  /\ r_mtvb (wr_ms cs u) = r_mtvb cs /\ r_mtvm (wr_ms cs u) = r_mtvm cs /\ r_mcc (wr_ms cs u) = r_mcc cs /\ r_mci (wr_ms cs u) = r_mci cs
  /\ r_pmpcfg0 (wr_ms cs u) = r_pmpcfg0 cs /\ r_pmpaddr0 (wr_ms cs u) = r_pmpaddr0 cs /\ r_pmpaddr1 (wr_ms cs u) = r_pmpaddr1 cs
  /\ r_pmpaddr2 (wr_ms cs u) = r_pmpaddr2 cs /\ r_pmpaddr3 (wr_ms cs u) = r_pmpaddr3 cs.
Proof.
  unfold wr_ms. unfold set_mpp. destruct (Z.eqb (bitSlice u 11 13) 0 || Z.eqb (bitSlice u 11 13) 3)%bool;
    cbv [set_mie set_mpie set_mprv set_tw]; cbn; repeat split; reflexivity.
Qed.

Lemma wr_ms_ranges (cs: PrivRegs) (u: Z) : (r_mpp cs = 0 \/ r_mpp cs = 3) ->
  ms_ranges (wr_ms cs u) /\ (r_mpp (wr_ms cs u) = 0 \/ r_mpp (wr_ms cs u) = 3).
Proof.
  intros Hm.
  assert (B: forall a, 0 <= a -> 0 <= bitSlice u a (a + 1) < 2).
  { intros a Ha. rewrite bitSlice_shr by lia. replace (a + 1 - a) with 1 by lia. change (2 ^ 1) with 2. apply Z.mod_pos_bound. lia. }
  assert (Hmpp: r_mpp (wr_ms cs u) = 0 \/ r_mpp (wr_ms cs u) = 3).
  { unfold wr_ms. unfold set_mpp. destruct (Z.eqb (bitSlice u 11 13) 0 || Z.eqb (bitSlice u 11 13) 3)%bool eqn:E.
    - cbv [set_mie set_mpie set_mprv set_tw]. cbn. apply orb_true_iff in E as [E|E]; apply Z.eqb_eq in E; rewrite E; [left|right]; reflexivity.
    - cbv [set_mie set_mpie set_mprv set_tw]. cbn. exact Hm. }
  refine (conj _ Hmpp). unfold ms_ranges.
  assert (F1: r_mie (wr_ms cs u) = bitSlice u 3 4) by (unfold wr_ms; unfold set_mpp; destruct (orb _ _); reflexivity).
  assert (F2: r_mpie (wr_ms cs u) = bitSlice u 7 8) by (unfold wr_ms; unfold set_mpp; destruct (orb _ _); reflexivity).
  assert (F3: r_mprv (wr_ms cs u) = bitSlice u 17 18) by (unfold wr_ms; unfold set_mpp; destruct (orb _ _); reflexivity).
  assert (F4: r_tw (wr_ms cs u) = bitSlice u 21 22) by (unfold wr_ms; unfold set_mpp; destruct (orb _ _); reflexivity).
  rewrite F1, F2, F3, F4. pose proof (B 3 ltac:(lia)) as B3. pose proof (B 7 ltac:(lia)) as B7.
  pose proof (B 17 ltac:(lia)) as B17. pose proof (B 21 ltac:(lia)) as B21. change (3 + 1) with 4 in B3. change (7 + 1) with 8 in B7.
  change (17 + 1) with 18 in B17. change (21 + 1) with 22 in B21. lia.
Qed.

Lemma wr_ms_rec (cs: PrivRegs) (u: Z) : exists a b c d e,
  wr_ms cs u = mkPrivRegs (r_mscratch cs) (r_mepc cs) (r_mtval cs) (r_mtvb cs) (r_mtvm cs) (r_mcc cs) (r_mci cs) a b c
    (r_mtie cs) (r_msie cs) (r_meie cs) (r_msip cs) (r_pmpcfg0 cs) (r_pmpaddr0 cs) (r_pmpaddr1 cs) (r_pmpaddr2 cs) (r_pmpaddr3 cs) d e.
Proof.
  unfold wr_ms. unfold set_mpp. destruct (Z.eqb (bitSlice u 11 13) 0 || Z.eqb (bitSlice u 11 13) 3)%bool;
    cbv [set_mie set_mpie set_mprv set_tw]; cbn; do 5 eexists; reflexivity.
Qed.

Lemma tblN_wr_ms (st': sstate) (cs: PrivRegs) (u: Z) : csr_rel csr_tblN st' cs -> csr_rel csr_tblN st' (wr_ms cs u).
Proof.
  intros H e He. specialize (H e He). cbn [csr_tblN In] in He.
  destruct (wr_ms_rec cs u) as (a & b & c & d & e' & ->).
  repeat (destruct He as [<-|He]); try contradiction; exact H.
Qed.

Lemma csr_rel_N_frame_ms st st' cs : (forall r, prot r -> r <> mstatus -> st' r = st r) -> csr_rel csr_tblN st cs -> csr_rel csr_tblN st' cs.
Proof.
  intros Hf H e He. pose proof (H e He) as Hh. cbn [csr_tblN In] in He.
  repeat (destruct He as [<-|He]); try contradiction;
    (cbn -[apc] in Hh |- *;
     repeat (first [ rewrite (Hf _ prot_pmpcfg ltac:(discriminate)) | rewrite (Hf _ prot_pmpaddr ltac:(discriminate)) | rewrite (Hf _ prot_mscratch ltac:(discriminate))
                   | rewrite (Hf _ prot_mepc ltac:(discriminate)) | rewrite (Hf _ prot_mcause ltac:(discriminate)) ]); exact Hh).
Qed.

Lemma invM_assemble (st st': sstate) (cs cs': PrivRegs) :
  InvM st cs -> (forall r, prot r -> r <> mstatus -> st' r = st r) -> mclean (st' mstatus) ->
  (cs' = cs \/ exists u, cs' = wr_ms cs u) -> csr_rel csr_tblM st' cs' -> InvM st' cs'.
Proof.
  intros Hi Hf Hc' Hcs Hv.
  pose proof (ms_ranges_of_invM st cs Hi) as Rcs.
  destruct Hi as ((H1 & H2 & H3 & H4 & H5 & H6) & Hc & Mtw).
  assert (HR : ms_ranges cs' /\ (r_mpp cs' = 0 \/ r_mpp cs' = 3)).
  { destruct Hcs as [->|[u ->]]; [exact (conj Rcs H4) | exact (wr_ms_ranges cs u H4)]. }
  destruct HR as (R' & Hmpp').
  destruct (bits_of_tblM st' cs' Hc' R' Hv) as (Hmst' & Htw').
  assert (Hcn : csr_rel csr_tblN st' cs').
  { destruct Hcs as [->|[u ->]]; [exact (csr_rel_N_frame_ms st st' cs Hf H1) | exact (tblN_wr_ms st' cs u (csr_rel_N_frame_ms st st' cs Hf H1))]. }
  assert (Hmtv : mtv_rel st' cs').
  { unfold mtv_rel in *. rewrite (Hf _ prot_mtvec ltac:(discriminate)).
    destruct Hcs as [->|[u ->]]; [exact H3 | destruct (wr_ms_keep cs u) as (_ & _ & _ & K4 & _); rewrite K4; exact H3]. }
  refine (conj (conj Hcn (conj Hmst' (conj Hmtv (conj Hmpp' (conj _ _))))) (conj Hc' Htw')).
  - unfold tb. exact (Hc' 39 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
  - rewrite (Hf _ prot_misa ltac:(discriminate)). exact H6.
Qed.

Lemma csr_res_ms_prot (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) (r: register) :
  prot r -> r <> mstatus ->
  csr_res rdms wst_ms op v rd isz st r = st r.
Proof.
  intros Hp Hn. unfold csr_res.
  assert (Hw : forall (st0: sstate) (v0: mword 32), wst_ms st0 v0 r = st0 r).
  { intros st0 v0. unfold wst_ms. apply supd_other. intros E. apply Hn. symmetry. exact E. }
  destruct op.
  - rewrite (prot_same_sset _ _ _ r Hp). apply Hw.
  - destruct isz; rewrite (prot_same_sset _ _ _ r Hp); [reflexivity | apply Hw].
  - destruct isz; rewrite (prot_same_sset _ _ _ r Hp); [reflexivity | apply Hw].
Qed.

Lemma csr_res_ms_clean (op: csrop) (v: mword 32) (rd: regidx) (isz: bool) (st: sstate) :
  mclean (st mstatus) -> mclean (csr_res rdms wst_ms op v rd isz st mstatus).
Proof.
  intros Hc. unfold csr_res.
  assert (Hw : forall (st0: sstate) (v0: mword 32), mclean (st0 mstatus) -> mclean (wst_ms st0 v0 mstatus)).
  { intros st0 v0 H0. unfold wst_ms. rewrite supd_same. apply leg_clean. exact H0. }
  assert (Hs : forall (st0: sstate) n x, mclean (st0 mstatus) -> mclean (sset st0 n x mstatus)).
  { intros st0 n x H0. rewrite (prot_same_sset st0 n x mstatus prot_mstatus). exact H0. }
  destruct op.
  - apply Hs. apply Hw. exact Hc.
  - destruct isz; apply Hs; [exact Hc | apply Hw; exact Hc].
  - destruct isz; apply Hs; [exact Hc | apply Hw; exact Hc].
Qed.

Section Inv.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  Theorem InvM_CSR_300_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> okmpp (csr_nv op (rdms st) (sget st (ridx rs1)))) ->
    exists st' s', run (execute_CSRReg (Ox"300") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_regM op (ridx rd) (ridx rs1) 768))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hi Hrel Hp Hm Hok. pose proof Hi as ((H1 & H2 & H3 & H4 & H5 & H6) & Hc & Mtw).
    pose proof (invM_tblM st _ Hi) as Hv.
    destruct (equiv_CSR_300_reg op rs1 rd st s Hrel Hv Hp Hm (fun H => conj Hc (conj H6 (Hok H)))) as (st' & s' & R & E & Hr & Hcv).
    assert (R' : run (execute_CSRReg (Ox"300") rs1 rd op) st = Some (RETIRE_SUCCESS, csr_res rdms wst_ms op (sget st (ridx rs1)) rd (generic_eq rs1 zreg) st)).
    { exact (run_CSRReg_gen (Ox"300") rdms (fun st v => rdms (wst_ms st v)) wst_ms okw_ms m300_hRead
        (fun st v Hk => m300_hWrite st v (proj1 (proj2 Hk))) m300_check m300_ext m300_wcb m300_rcb m300_n344 m300_n144
        rs1 rd op st Hp (fun H => conj Hc (conj H6 (Hok H)))). }
    rewrite R' in R. injection R as Hst'.
    assert (Hf : forall r, prot r -> r <> mstatus -> st' r = st r).
    { intros r Hr1 Hr2. rewrite <- Hst'. apply csr_res_ms_prot; assumption. }
    assert (Hc' : mclean (st' mstatus)) by (rewrite <- Hst'; apply csr_res_ms_clean; exact Hc).
    assert (Hcs : mpcsrs s' = mpcsrs s \/ exists u, mpcsrs s' = wr_ms (mpcsrs s) u).
    { destruct op; cbv [csr_ci_regM] in E.
      - rewrite (gen_Csrrw 768 Spec.CSR.MStatus g_ms wr_ms m300_lookup ms_hGet ms_hSet m300_perm (ridx rd) (ridx rs1) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases.
      - rewrite (gen_Csrrs 768 Spec.CSR.MStatus g_ms wr_ms m300_lookup ms_hGet ms_hSet m300_perm (ridx rd) (ridx rs1) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases.
      - rewrite (gen_Csrrc 768 Spec.CSR.MStatus g_ms wr_ms m300_lookup ms_hGet ms_hSet m300_perm (ridx rd) (ridx rs1) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases. }
    exists st', s'. refine (conj _ (conj E (conj Hr _))).
    - rewrite R'. exact (f_equal (fun x => Some (RETIRE_SUCCESS, x)) Hst').
    - exact (invM_assemble st st' (mpcsrs s) (mpcsrs s') Hi Hf Hc' Hcs Hcv).
  Qed.

  Theorem InvM_CSR_300_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> okmpp (csr_nv op (rdms st) (zero_extend' 32 imm))) ->
    exists st' s', run (execute_CSRImm (Ox"300") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_immM op (ridx rd) (uint imm) 768))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hi Hrel Hp Hm Hok. pose proof Hi as ((H1 & H2 & H3 & H4 & H5 & H6) & Hc & Mtw).
    pose proof (invM_tblM st _ Hi) as Hv.
    destruct (equiv_CSR_300_imm op imm rd st s Hrel Hv Hp Hm (fun H => conj Hc (conj H6 (Hok H)))) as (st' & s' & R & E & Hr & Hcv).
    assert (R' : run (execute_CSRImm (Ox"300") imm rd op) st = Some (RETIRE_SUCCESS, csr_res rdms wst_ms op (zero_extend' 32 imm) rd (eq_vec imm (zeros' 5)) st)).
    { exact (run_CSRImm_gen (Ox"300") rdms (fun st v => rdms (wst_ms st v)) wst_ms okw_ms m300_hRead
        (fun st v Hk => m300_hWrite st v (proj1 (proj2 Hk))) m300_check m300_ext m300_wcb m300_rcb m300_n344 m300_n144
        imm rd op st Hp (fun H => conj Hc (conj H6 (Hok H)))). }
    rewrite R' in R. injection R as Hst'.
    assert (Hf : forall r, prot r -> r <> mstatus -> st' r = st r).
    { intros r Hr1 Hr2. rewrite <- Hst'. apply csr_res_ms_prot; assumption. }
    assert (Hc' : mclean (st' mstatus)) by (rewrite <- Hst'; apply csr_res_ms_clean; exact Hc).
    assert (Hcs : mpcsrs s' = mpcsrs s \/ exists u, mpcsrs s' = wr_ms (mpcsrs s) u).
    { destruct op; cbv [csr_ci_immM] in E.
      - rewrite (gen_Csrrwi 768 Spec.CSR.MStatus g_ms wr_ms m300_lookup ms_hGet ms_hSet m300_perm (ridx rd) (uint imm) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases.
      - rewrite (gen_Csrrsi 768 Spec.CSR.MStatus g_ms wr_ms m300_lookup ms_hGet ms_hSet m300_perm (ridx rd) (uint imm) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases.
      - rewrite (gen_Csrrci 768 Spec.CSR.MStatus g_ms wr_ms m300_lookup ms_hGet ms_hSet m300_perm (ridx rd) (uint imm) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases. }
    exists st', s'. refine (conj _ (conj E (conj Hr _))).
    - rewrite R'. exact (f_equal (fun x => Some (RETIRE_SUCCESS, x)) Hst').
    - exact (invM_assemble st st' (mpcsrs s) (mpcsrs s') Hi Hf Hc' Hcs Hcv).
  Qed.
End Inv.
