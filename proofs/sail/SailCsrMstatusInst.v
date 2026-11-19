(** * CSR [mstatus] (0x300) : les six instructions, Sail contre spécification

    Table réduite [csr_tblM] : la seule entrée [e_ms] (lecture de Sail, [rdms], face à [g_ms] modulo 2^32).
    Écriture : Sail ([legalize_mstatus]) range les champs [MIE], [MPIE], [MPP], [MPRV], [TW] de la valeur écrite et
    force les autres à 0 ; la spécification range les mêmes champs.  Précondition ([okw_ms]) :
    - [mstatus] propre : tous les bits hors 3, 7, 11, 12, 17, 21 sont nuls ;
    - [misa] égal à la constante du cœur ;
    - le [MPP] écrit vaut 0 ou 3 (écart nommé : écrire 1 ou 2 donne 00 dans Sail et garde l'ancienne valeur dans la
      spécification, voir [SailCsrMstatus.mpp_discrepancy]). *)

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
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrInst Aizelin.Sail.SailMret Aizelin.Sail.SailMretBits Aizelin.Sail.SailTrap
  Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeBridge Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailTrapEq Aizelin.Sail.SailMretEq Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailCsrMstatusSpec.
Import Defs.
Local Open Scope Z_scope.

Definition okmpp (v: mword 32) : Prop := bitSlice (uint v) 11 13 = 0 \/ bitSlice (uint v) 11 13 = 3.

Definition okw_ms (st: sstate) (v: mword 32) : Prop := mclean (st mstatus) /\ st misa = misa_coeur /\ okmpp v.

Lemma tb_concat_low (a: mword 32) (v: mword 32) (j: Z) : 0 <= j < 32 ->
  Z.testbit (uint (concat_vec a v : mword 64)) j = Z.testbit (uint v) j.
Proof.
  intros Hj.
  replace (uint (concat_vec a v : mword 64)) with (Z.lor (Z.shiftl (uint a) 32) (uint v))
    by exact (eq_sym (uint_concat (a := 32) (b := 32) a v ltac:(lia) ltac:(lia))).
  rewrite Z.lor_spec, tb_shl by lia. rewrite Z.testbit_neg_r by lia. reflexivity.
Qed.

Lemma mpp_V (st: sstate) (v: mword 32) :
  uint (_get_Mstatus_MPP (wsrc st v)) = bitSlice (uint v) 11 13.
Proof.
  unfold _get_Mstatus_MPP.
  transitivity (Z.shiftr (uint (wsrc st v)) 11 mod 2 ^ (12 - 11 + 1)); [exact (uint_subrange (wsrc st v) 12 11 ltac:(lia) ltac:(lia))|].
  rewrite (bitSlice_shr (uint v) 11 13) by lia.
  apply Z.bits_inj'. intros k Hk.
  destruct (Z_lt_dec k 2) as [A|A].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.shiftr_spec by lia.
    exact (tb_concat_low (subrange_vec_dec (st mstatus) 63 32) v (k + 11) ltac:(lia)).
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma mpp_leg_ok (st: sstate) (v: mword 32) : okmpp v -> mpp_leg (wsrc st v) = _get_Mstatus_MPP (wsrc st v).
Proof.
  intros H. unfold mpp_leg. rewrite mpp_V. destruct H as [H|H]; rewrite H; reflexivity.
Qed.

Lemma mskb_false (j: Z) : j <> 3 -> j <> 7 -> j <> 11 -> j <> 12 -> j <> 17 -> j <> 21 -> mskb j = false.
Proof.
  intros H3 H7 H11 H12 H17 H21. apply Bool.not_true_iff_false. intro H. unfold mskb in H.
  rewrite !Bool.orb_true_iff, !Bool.andb_true_iff, !Z.leb_le, !Z.ltb_lt in H. lia.
Qed.

Lemma uint_sub32 (w: mword 64) : uint (subrange_vec_dec w 31 0 : mword 32) = Z.shiftr (uint w) 0 mod 2 ^ 32.
Proof. exact (uint_subrange w 31 0 ltac:(lia) ltac:(lia)). Qed.

Lemma rdms_wst (st: sstate) (v: mword 32) : mclean (st mstatus) -> okmpp v ->
  uint (rdms (wst_ms st v)) = Z.land (uint v) msk.
Proof.
  intros Hc Hok.
  pose proof (mpp_leg_ok st v Hok) as Hm.
  pose proof (uint_range32 v) as Rv.
  unfold rdms, wst_ms. rewrite supd_same.
  set (X := legal_pure (st mstatus) (wsrc st v) (mpp_leg (wsrc st v))).
  apply Z.bits_inj'. intros j Hj.
  rewrite uint_sub32. rewrite Z.shiftr_0_r. rewrite Z.land_spec.
  destruct (Z_lt_dec j 32) as [L|L]; [|rewrite Z.mod_pow2_bits_high by lia; rewrite (mask_hi j) by lia; symmetry; apply Bool.andb_false_r].
  rewrite Z.mod_pow2_bits_low by lia. rewrite (mask_tb j) by lia.
  unfold _update_Mstatus_SDT. rewrite tb_upd_g by lia.
  destruct (Z.eq_dec j 24) as [E24|N24].
  - subst j. change (Z.leb 24 24 && Z.leb 24 24)%bool with true. cbv iota.
    assert (Hk: mskb 24 = false) by reflexivity. rewrite Hk, Bool.andb_false_r.
    transitivity (Z.testbit 0 (24 - 24)); [f_equal | reflexivity].
  - assert (Hf: (Z.leb 24 j && Z.leb j 24)%bool = false).
    { destruct (Z.leb 24 j) eqn:A; [|reflexivity]. destruct (Z.leb j 24) eqn:B; [|reflexivity].
      apply Z.leb_le in A, B. lia. }
    rewrite Hf. cbv iota.
    destruct (Z.eq_dec j 3) as [->|N3]; [change (Z.testbit (uint X) 3) with (tb X 3); subst X; rewrite leg_b3; unfold tb, wsrc;
      rewrite (tb_concat_low _ v) by lia; replace (mskb 3) with true by reflexivity; rewrite Bool.andb_true_r; reflexivity|].
    destruct (Z.eq_dec j 7) as [->|N7]; [change (Z.testbit (uint X) 7) with (tb X 7); subst X; rewrite leg_b7; unfold tb, wsrc;
      rewrite (tb_concat_low _ v) by lia; replace (mskb 7) with true by reflexivity; rewrite Bool.andb_true_r; reflexivity|].
    destruct (Z.eq_dec j 17) as [->|N17]; [change (Z.testbit (uint X) 17) with (tb X 17); subst X; rewrite leg_b17; unfold tb, wsrc;
      rewrite (tb_concat_low _ v) by lia; replace (mskb 17) with true by reflexivity; rewrite Bool.andb_true_r; reflexivity|].
    destruct (Z.eq_dec j 21) as [->|N21]; [change (Z.testbit (uint X) 21) with (tb X 21); subst X; rewrite leg_b21; unfold tb, wsrc;
      rewrite (tb_concat_low _ v) by lia; replace (mskb 21) with true by reflexivity; rewrite Bool.andb_true_r; reflexivity|].
    destruct (Z.eq_dec j 11) as [->|N11].
    { change (Z.testbit (uint X) 11) with (tb X 11). subst X. rewrite leg_b11, Hm, mpp_V.
      pose proof (slicez_bit (uint v) 11 13 11 ltac:(lia) ltac:(lia) ltac:(lia)) as T. replace (11 - 11) with 0 in T by lia. rewrite T.
      replace (mskb 11) with true by reflexivity. rewrite Bool.andb_true_r. reflexivity. }
    destruct (Z.eq_dec j 12) as [->|N12].
    { change (Z.testbit (uint X) 12) with (tb X 12). subst X. rewrite leg_b12, Hm, mpp_V.
      pose proof (slicez_bit (uint v) 11 13 12 ltac:(lia) ltac:(lia) ltac:(lia)) as T. replace (12 - 11) with 1 in T by lia. rewrite T.
      replace (mskb 12) with true by reflexivity. rewrite Bool.andb_true_r. reflexivity. }
    assert (Hx: tb X j = false).
    { subst X. apply (leg_clean (st mstatus) (wsrc st v) (mpp_leg (wsrc st v)) Hc); lia. }
    unfold tb in Hx. rewrite Hx. rewrite (mskb_false j) by lia. symmetry. apply Bool.andb_false_r.
Qed.

Definition e_ms : csr_entry := (fun st : sstate => uint (rdms st), fun cs => g_ms cs mod 2 ^ 32).
Definition csr_tblM : list csr_entry := e_ms :: nil.

Section Inst.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma ms_hR (st: sstate) cs : csr_rel csr_tblM st cs -> uint (rdms st) = g_ms cs mod 2 ^ 32.
  Proof. intros H. exact (H e_ms (or_introl eq_refl)). Qed.

  Lemma ms_hW (st: sstate) cs (v: mword 32) : csr_rel csr_tblM st cs -> okw_ms st v ->
    csr_rel csr_tblM (wst_ms st v) (wr_ms cs (uint v)).
  Proof.
    intros _ (Hc & _ & Hok) e [<-|[]]. unfold e_ms. cbn [fst snd].
    rewrite (rdms_wst st v Hc Hok). rewrite (spec_ws cs (uint v) (proj1 (uint_range32 v)) Hok). reflexivity.
  Qed.

  Lemma ms_hWx (st: sstate) (v: mword 32) :
    (forall i, 1 <= i < 32 -> wst_ms st v (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i))) /\ wst_ms st v PC = st PC.
  Proof.
    split.
    - intros i Hi. unfold wst_ms. apply supd_other. discriminate.
    - unfold wst_ms. apply supd_other. discriminate.
  Qed.

  Lemma ms_hTbl : forall e, In e csr_tblM -> forall (st: sstate) n (v: mword 32), 0 <= n < 32 -> fst e (sset st n v) = fst e st.
  Proof.
    intros e [<-|[]] st n v Hn. unfold e_ms, rdms. cbn [fst]. unfold sset. destruct (Z.eqb_spec n 0) as [->|Hn0]; [reflexivity|].
    rewrite supd_other; [reflexivity|]. discriminate.
  Qed.

  Theorem equiv_CSR_300_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblM st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> okw_ms st (csr_nv op (rdms st) (sget st (ridx rs1)))) ->
    exists st' s', run (execute_CSRReg (Ox"300") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_regM op (ridx rd) (ridx rs1) 768))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblM st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm Hok. exact (equiv_CSR_regM csr_tblM rdms wst_ms g_ms wr_ms okw_ms ms_hR ms_hW ms_hWx ms_hTbl (Ox"300")
      (fun st v => rdms (wst_ms st v))
      m300_hRead (fun st v Hk => m300_hWrite st v (proj1 (proj2 Hk))) m300_check m300_ext m300_wcb m300_rcb m300_n344 m300_n144
      768 Spec.CSR.MStatus m300_lookup ms_hGet ms_hSet m300_perm op rs1 rd st s Hr Hc Hp Hm Hok).
  Qed.

  Theorem equiv_CSR_300_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblM st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> okw_ms st (csr_nv op (rdms st) (zero_extend' 32 imm))) ->
    exists st' s', run (execute_CSRImm (Ox"300") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_immM op (ridx rd) (uint imm) 768))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblM st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm Hok. exact (equiv_CSR_immM csr_tblM rdms wst_ms g_ms wr_ms okw_ms ms_hR ms_hW ms_hWx ms_hTbl (Ox"300")
      (fun st v => rdms (wst_ms st v))
      m300_hRead (fun st v Hk => m300_hWrite st v (proj1 (proj2 Hk))) m300_check m300_ext m300_wcb m300_rcb m300_n344 m300_n144
      768 Spec.CSR.MStatus m300_lookup ms_hGet ms_hSet m300_perm op imm rd st s Hr Hc Hp Hm Hok).
  Qed.
End Inst.
