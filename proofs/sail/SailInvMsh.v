(** * Zicsr sur mstatush (0x310) : l'écriture de Sail ne change rien sous [InvM] (fichier engendré)

    Sail range [legalize_mstatus o {v, bas(o)}] dans [mstatus].  Sous [K310] (mstatus propre, MPP = 0 ou 3, [misa = misa_coeur], que [InvM] donne : [K310_of_InvM]) le
    résultat est [o] ([legal_X_eq]) : l'écriture ne change aucun registre, y compris [mstatus] ([wst310_same]).  La spécification (CSR [InvalidCSR]) lit 0 et ignore l'écriture.
    [InvM_cntK2_reg] et [InvM_cntK2_imm] : le théorème de [SailInvCntK] avec [hWrite] et [hFr] sous la précondition ; instances [InvM_CSR_310_{reg,imm}].
    Fichier engendré par [scripts/sail-gen-inv-msh.py].

    Axiomes : ceux de [SailInvCntK]. *)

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
  Aizelin.Sail.SailMretBits Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailInvTbl Aizelin.Sail.SailInvMisa Aizelin.Sail.SailInvNop Aizelin.Sail.SailInvCnt Aizelin.Sail.SailDecode Aizelin.Sail.SailMret Aizelin.Sail.SailInvCntK Aizelin.Sail.SailCsrMstatusInst Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailMretEq.
Import Defs.
Local Open Scope Z_scope.

Section CntK2.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Section Gen2K2.
    Variable c : mword 12.
    Variable cnum : Z.
    Variable sc : Spec.CSR.CSR.
    Variable rdv : sstate -> mword 32.
    Variable wres : sstate -> mword 32 -> mword 32.
    Variable wst : sstate -> mword 32 -> sstate.
    Variable K : sstate -> Prop.
    Hypothesis hRead : forall st, run (read_CSR c) st = Some (rdv st, st).
    Hypothesis hWrite : forall st v, K st -> run (write_CSR c v) st = Some (Ok (wres st v), wst st v).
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
    Hypothesis hFr : forall st v r, K st -> prot r -> wst st v r = st r.
    Hypothesis hK : forall st cs, InvM st cs -> K st.

    Theorem InvM_cntK2_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
      InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
      exists st' s', run (execute_CSRReg c rs1 rd op) st = Some (RETIRE_SUCCESS, st')
        /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) cnum))) s = ONormal tt s'
        /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
    Proof.
      intros HI Hp Hm.
      pose proof (run_CSRReg_genK c rdv wres wst (fun (st0: sstate) (_: mword 32) => K st0) K
        hRead (fun st0 v Hk => hWrite st0 v Hk) hCheck hExt hCbW hCbR hn344 hn144 rs1 rd op st Hp (hK st _ HI) (fun _ => hK st _ HI)) as R.
      set (st' := csr_res rdv wst op (sget st (ridx rs1)) rd (generic_eq rs1 zreg) st) in *.
      assert (Hps: prot_same st st') by exact (csr_res_ps rdv wst op _ rd _ st (fun v' r Hr => hFr st v' r (hK st _ HI) Hr)).
      refine (ex_intro _ st' (ex_intro _ (spec_res (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) op (MinimalMMIO.getReg (sregs s) (ridx rs1)) (Z.eqb (ridx rs1) 0) (ridx rd) s) (conj R (conj _ (conj _ _))))).
      - destruct op; cbv [csr_ci_reg].
        + rewrite (gen_Csrrw cnum sc (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX hGetS hSetS hPerm (ridx rd) (ridx rs1) s Hm). reflexivity.
        + rewrite (gen_Csrrs cnum sc (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX hGetS hSetS hPerm (ridx rd) (ridx rs1) s Hm). reflexivity.
        + rewrite (gen_Csrrc cnum sc (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX hGetS hSetS hPerm (ridx rd) (ridx rs1) s Hm). reflexivity.
      - rewrite nop_cs_same. exact (invM_noncsr st st' _ Hps HI).
      - rewrite (Hps _ prot_priv). exact Hp.
    Qed.

    Theorem InvM_cntK2_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
      InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
      exists st' s', run (execute_CSRImm c imm rd op) st = Some (RETIRE_SUCCESS, st')
        /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) cnum))) s = ONormal tt s'
        /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
    Proof.
      intros HI Hp Hm.
      pose proof (run_CSRImm_genK c rdv wres wst (fun (st0: sstate) (_: mword 32) => K st0) K
        hRead (fun st0 v Hk => hWrite st0 v Hk) hCheck hExt hCbW hCbR hn344 hn144 imm rd op st Hp (hK st _ HI) (fun _ => hK st _ HI)) as R.
      set (st' := csr_res rdv wst op (zero_extend' 32 imm) rd (eq_vec imm (zeros' 5)) st) in *.
      assert (Hps: prot_same st st') by exact (csr_res_ps rdv wst op _ rd _ st (fun v' r Hr => hFr st v' r (hK st _ HI) Hr)).
      refine (ex_intro _ st' (ex_intro _ (spec_res (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) op (Zmod.of_Z (2 ^ 32) (uint imm) : W) (Z.eqb (uint imm) 0) (ridx rd) s) (conj R (conj _ (conj _ _))))).
      - destruct op; cbv [csr_ci_imm].
        + rewrite (gen_Csrrwi cnum sc (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX hGetS hSetS hPerm (ridx rd) (uint imm) s Hm). reflexivity.
        + rewrite (gen_Csrrsi cnum sc (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX hGetS hSetS hPerm (ridx rd) (uint imm) s Hm). reflexivity.
        + rewrite (gen_Csrrci cnum sc (fun _ : PrivRegs => 0) (fun (cs: PrivRegs) (_: Z) => cs) hX hGetS hSetS hPerm (ridx rd) (uint imm) s Hm). reflexivity.
      - rewrite nop_cs_same. exact (invM_noncsr st st' _ Hps HI).
      - rewrite (Hps _ prot_priv). exact Hp.
    Qed.
  End Gen2K2.
End CntK2.

Definition wsrcH (st: sstate) (v: mword 32) : mword 64 := concat_vec v (subrange_vec_dec (st mstatus) 31 0).

Definition wst310 (st: sstate) (v: mword 32) : sstate :=
  supd st mstatus (legal_pure (st mstatus) (wsrcH st v) (mpp_leg (wsrcH st v))).

Definition m310_rdv (st: sstate) : mword 32 := subrange_vec_dec (_update_Mstatus_SDT (st mstatus) ('b"0")) 63 32.

Definition m310_wres (st: sstate) (v: mword 32) : mword 32 :=
  subrange_vec_dec (_update_Mstatus_SDT (legal_pure (st mstatus) (wsrcH st v) (mpp_leg (wsrcH st v))) ('b"0")) 63 32.

Definition K310 (st: sstate) : Prop := st misa = misa_coeur /\ mclean (st mstatus) /\ tb (st mstatus) 11 = tb (st mstatus) 12.

Lemma K310_of_InvM (st: sstate) (cs: PrivRegs) : InvM st cs -> K310 st.
Proof.
  intros ((H1 & H2 & H3 & H4 & H5 & H6) & Hc & Mtw).
  refine (conj H6 (conj Hc _)).
  destruct H2 as (_ & _ & Hm & _).
  destruct (tb (st mstatus) 11) eqn:E1, (tb (st mstatus) 12) eqn:E2; unfold b2z in Hm; try reflexivity; exfalso; lia.
Qed.

Lemma wsrcH_low (st: sstate) (v: mword 32) (j: Z) : 0 <= j < 32 -> tb (wsrcH st v) j = tb (st mstatus) j.
Proof.
  intros Hj. unfold tb, wsrcH. etransitivity; [exact (tb_concat_low v (subrange_vec_dec (st mstatus) 31 0) j Hj) |].
  rewrite uint_sub32, Z.shiftr_0_r, Z.mod_pow2_bits_low by lia. reflexivity.
Qed.

Lemma mppH_bits (st: sstate) (v: mword 32) :
  Z.testbit (uint (_get_Mstatus_MPP (wsrcH st v))) 0 = tb (st mstatus) 11 /\ Z.testbit (uint (_get_Mstatus_MPP (wsrcH st v))) 1 = tb (st mstatus) 12.
Proof.
  assert (E : uint (_get_Mstatus_MPP (wsrcH st v)) = Z.shiftr (uint (wsrcH st v)) 11 mod 2 ^ (12 - 11 + 1))
    by exact (uint_subrange (wsrcH st v) 12 11 ltac:(lia) ltac:(lia)).
  rewrite E. split.
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftr_spec by lia. change (0 + 11) with 11.
    exact (wsrcH_low st v 11 ltac:(lia)).
  - rewrite Z.mod_pow2_bits_low by lia. rewrite Z.shiftr_spec by lia. change (1 + 11) with 12.
    exact (wsrcH_low st v 12 ltac:(lia)).
Qed.

Lemma mppH_legal (st: sstate) (v: mword 32) : K310 st ->
  mpp_leg (wsrcH st v) = _get_Mstatus_MPP (wsrcH st v).
Proof.
  intros (_ & _ & Heq). unfold mpp_leg.
  destruct (mppH_bits st v) as (B0 & B1).
  set (x := uint (_get_Mstatus_MPP (wsrcH st v))) in *.
  pose proof (uint_range (_get_Mstatus_MPP (wsrcH st v))) as R. specialize (R ltac:(lia)). fold x in R.
  change (2 ^ (12 - 11 + 1)) with 4 in R.
  assert (Hx : x = 0 \/ x = 3).
  { assert (H4 : x = 0 \/ x = 1 \/ x = 2 \/ x = 3) by lia.
    destruct H4 as [E|[E|[E|E]]]; [left; exact E | | | right; exact E].
    - rewrite E in B0, B1. assert (T0: Z.testbit 1 0 = true) by reflexivity. assert (T1: Z.testbit 1 1 = false) by reflexivity.
      rewrite T0 in B0. rewrite T1 in B1. rewrite <- B0, <- B1 in Heq. discriminate.
    - rewrite E in B0, B1. assert (T0: Z.testbit 2 0 = false) by reflexivity. assert (T1: Z.testbit 2 1 = true) by reflexivity.
      rewrite T0 in B0. rewrite T1 in B1. rewrite <- B0, <- B1 in Heq. discriminate. }
  destruct Hx as [H|H]; rewrite H; reflexivity.
Qed.

Lemma legal_X_bits (st: sstate) (v: mword 32) (j: Z) : K310 st -> 0 <= j < 64 ->
  tb (legal_pure (st mstatus) (wsrcH st v) (mpp_leg (wsrcH st v))) j = tb (st mstatus) j.
Proof.
  intros HK Hj. destruct HK as (Hm & Hc & Heq) eqn:HKe. clear HKe.
  assert (HK' : K310 st) by exact (conj Hm (conj Hc Heq)).
  destruct (Z.eq_dec j 3) as [->|N3]; [rewrite leg_b3; exact (wsrcH_low st v 3 ltac:(lia))|].
  destruct (Z.eq_dec j 7) as [->|N7]; [rewrite leg_b7; exact (wsrcH_low st v 7 ltac:(lia))|].
  destruct (Z.eq_dec j 17) as [->|N17]; [rewrite leg_b17; exact (wsrcH_low st v 17 ltac:(lia))|].
  destruct (Z.eq_dec j 21) as [->|N21]; [rewrite leg_b21; exact (wsrcH_low st v 21 ltac:(lia))|].
  destruct (Z.eq_dec j 11) as [->|N11]; [rewrite leg_b11, (mppH_legal st v HK'); exact (proj1 (mppH_bits st v))|].
  destruct (Z.eq_dec j 12) as [->|N12]; [rewrite leg_b12, (mppH_legal st v HK'); exact (proj2 (mppH_bits st v))|].
  rewrite (leg_clean (st mstatus) (wsrcH st v) (mpp_leg (wsrcH st v)) Hc j Hj N3 N7 N11 N12 N17 N21). symmetry.
  exact (Hc j Hj N3 N7 N11 N12 N17 N21).
Qed.

Lemma legal_X_eq (st: sstate) (v: mword 32) : K310 st ->
  legal_pure (st mstatus) (wsrcH st v) (mpp_leg (wsrcH st v)) = st mstatus.
Proof.
  intros HK. set (X := legal_pure (st mstatus) (wsrcH st v) (mpp_leg (wsrcH st v))).
  apply mw_ext_gen. apply Z.bits_inj'. intros j Hj.
  destruct (Z_lt_dec j 64) as [L|L].
  - exact (legal_X_bits st v j HK ltac:(lia)).
  - pose proof (uint_range X) as R1. specialize (R1 ltac:(lia)).
    pose proof (uint_range (st mstatus)) as R2. specialize (R2 ltac:(lia)).
    rewrite (tb_hi' (uint X) 64 j) by lia. rewrite (tb_hi' (uint (st mstatus)) 64 j) by lia. reflexivity.
Qed.

Lemma wst310_same (st: sstate) (v: mword 32) (r: register) : K310 st -> prot r -> wst310 st v r = st r.
Proof.
  intros HK Hp. unfold wst310. rewrite (legal_X_eq st v HK). unfold prot in Hp.
  destruct Hp as [H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]; subst r;
    first [ (rewrite supd_same; reflexivity) | (rewrite supd_other by discriminate; reflexivity) ].
Qed.

(** CSR 0x310 : mstatush *)
Lemma m310_read : read_CSR (Ox"310") = (read_mstatus tt >>= fun w => returnM (subrange_vec_dec w 63 32)).
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m310_hRead (st: sstate) : run (read_CSR (Ox"310")) st = Some (m310_rdv st, st).
Proof. rewrite m310_read. rewrite run_bind, run_read_mstatus. cbv iota. rewrite run_ret. reflexivity. Qed.
Lemma m310_write (v: mword 32) : write_CSR (Ox"310") v =
  (read_reg mstatus >>= fun w10 => read_reg mstatus >>= fun w11 =>
   legalize_mstatus w10 (concat_vec v (subrange_vec_dec w11 31 0)) >>= fun w12 =>
   write_reg mstatus w12 >> (read_mstatus tt >>= fun w13 => returnM (Ok (subrange_vec_dec w13 63 32)))).
Proof. unfold write_CSR. sel. reflexivity. Qed.
Lemma m310_hWrite (st: sstate) (v: mword 32) : K310 st ->
  run (write_CSR (Ox"310") v) st = Some (Ok (m310_wres st v), wst310 st v).
Proof.
  intros (Hm & _ & _). rewrite m310_write.
  rewrite run_bind, run_rd64. cbv iota. rewrite run_bind, run_rd64. cbv iota.
  rewrite run_bind, (run_leg st _ _ Hm). cbv iota.
  rewrite run_bind0, run_wr. cbv iota.
  rewrite run_bind, run_read_mstatus. cbv iota. rewrite run_ret.
  unfold m310_wres, wst310, wsrcH, mpp_leg. rewrite supd_same. reflexivity.
Qed.
Lemma m310_check (acc: CSRAccessType) (st: sstate) : K310 st -> run (check_CSR_result (Ox"310") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. intros (Hm & _ & _). destruct acc; (vm_compute; try rewrite Hm; vm_compute; reflexivity). Qed.
Lemma m310_ext (acc: CSRAccessType) : ext_check_CSR (Ox"310") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m310_lookup : Spec.CSR.lookupCSR 784 = Spec.CSR.InvalidCSR.
Proof. vm_compute. reflexivity. Qed.
Lemma m310_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 784 8 10)))
    (andb (Z.eqb (bitSlice 784 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 784)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m310_n344 : eq_vec (Ox"310" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m310_n144 : eq_vec (Ox"310" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m310_wcb (st: sstate) v : run (csr_id_write_callback (Ox"310") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m310_rcb (st: sstate) v : run (csr_id_read_callback (Ox"310") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.

Section I310.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma m310_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.InvalidCSR) s = ONormal ((fun _ : PrivRegs => 0) (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m310_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.InvalidCSR v) s = ONormal tt (mkMPrivMachine s.(mpbase) ((fun (cs: PrivRegs) (_: Z) => cs) s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Theorem InvM_CSR_310_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"310") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 784))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cntK2_reg (Ox"310") 784 Spec.CSR.InvalidCSR m310_rdv m310_wres wst310 K310
      m310_hRead m310_hWrite m310_check m310_ext m310_wcb m310_rcb m310_n344 m310_n144 m310_lookup m310_hGet m310_hSet m310_perm
      wst310_same K310_of_InvM op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_310_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"310") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 784))) s = ONormal tt s'
      /\ InvM st' (mpcsrs s') /\ st' cur_privilege = Machine.
  Proof.
    exact (InvM_cntK2_imm (Ox"310") 784 Spec.CSR.InvalidCSR m310_rdv m310_wres wst310 K310
      m310_hRead m310_hWrite m310_check m310_ext m310_wcb m310_rcb m310_n344 m310_n144 m310_lookup m310_hGet m310_hSet m310_perm
      wst310_same K310_of_InvM op imm rd st s).
  Qed.
End I310.
