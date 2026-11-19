(** * CSR : instance [pmpcfg0] (0x3A0) de l'équivalence générale

    [equiv_CSR_3A0_reg] et [equiv_CSR_3A0_imm] : les six instructions sur [pmpcfg0], en privilège Machine, avec
    [rel] et [csr_rel csr_tblA] conservées, sous deux préconditions sur la valeur écrite : les quatre octets de la
    valeur écrite valent moins de 16 (bits 7 à 4 nuls : ni verrou L, ni mode NA4/NAPOT), quand l'instruction écrit ;
    « non verrouillé » se déduit de [csr_rel].  Avec [SailCsrInst] ([pmpaddr0..3]), [pmp_csr_rel] est alors conservée
    par toutes les instructions CSR du noyau qui touchent la PMP.

    Axiomes : [functional_extensionality_dep] et [rv32d.get_16_random_bits]. *)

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
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec Aizelin.Sail.SailEquivCsr
  Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailVecLemmas Aizelin.Sail.SailCsrPmpAddr Aizelin.Sail.SailCsrPmpLock
  Aizelin.Sail.SailCsrPmp Aizelin.Sail.SailCsrPmpCfg Aizelin.Sail.SailCsrPmpCfgZ Aizelin.Sail.SailCsrPmpCfgReg
  Aizelin.Sail.SailCsrInst.
Import Defs.
Local Open Scope Z_scope.

Lemma m3A0_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"3A0") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3A0_ext (acc: CSRAccessType) : ext_check_CSR (Ox"3A0") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m3A0_lookup : Spec.CSR.lookupCSR 928 = Spec.CSR.PMPCfg0.
Proof. vm_compute. reflexivity. Qed.
Lemma m3A0_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 928 8 10)))
    (andb (Z.eqb (bitSlice 928 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 928)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m3A0_n344 : eq_vec (Ox"3A0" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3A0_n144 : eq_vec (Ox"3A0" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m3A0_wcb (st: sstate) v : run (csr_id_write_callback (Ox"3A0") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3A0_rcb (st: sstate) v : run (csr_id_read_callback (Ox"3A0") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m3A0_read : read_CSR (Ox"3A0") = pmpReadCfgReg 0.
Proof.
  unfold read_CSR. sel. unfold xlen. cbn [Z.eqb Pos.eqb andb orb]. cbv iota beta.
  match goal with |- context [uint (subrange_vec_dec ?a 3 0)] =>
    replace (uint (subrange_vec_dec a 3 0)) with 0 by (vm_compute; reflexivity) end.
  reflexivity.
Qed.
Lemma m3A0_write (v: mword 32) : write_CSR (Ox"3A0") v = (pmpWriteCfgReg 0 v >> pmpReadCfgReg 0 >>= fun w => returnM (Ok w)).
Proof.
  unfold write_CSR. sel. unfold xlen. cbn [Z.eqb Pos.eqb andb orb]. cbv iota beta.
  match goal with |- context [uint (subrange_vec_dec ?a 3 0)] =>
    replace (uint (subrange_vec_dec a 3 0)) with 0 by (vm_compute; reflexivity) end.
  reflexivity.
Qed.

Lemma cstep_other (s: sstate) (i: Z) (b: mword 8) (R: register) : (pmpcfg_n : register) <> R -> cstep s i b R = s R.
Proof. intros H. unfold cstep. apply supd_other. exact H. Qed.

Lemma cfg4_other (v: mword 32) (st: sstate) (R: register) : (pmpcfg_n : register) <> R -> cfg4 v st R = st R.
Proof. intros H. unfold cfg4. rewrite !cstep_other by exact H. reflexivity. Qed.

Lemma cfg4_acc (v: mword 32) (st: sstate) (j: Z) : 0 <= j < 4 ->
  vec_access_dec (cfg4 v st pmpcfg_n) j = lbyte (vb v j).
Proof.
  intros Hj. unfold cfg4.
  assert (J: j = 0 \/ j = 1 \/ j = 2 \/ j = 3) by lia.
  destruct J as [-> | [-> | [-> | ->]]]; rewrite !cstep_acc by lia; cbn [Z.eqb Pos.eqb]; reflexivity.
Qed.

Lemma cfg4_acc_other (v: mword 32) (st: sstate) (j: Z) : 4 <= j < 64 ->
  vec_access_dec (cfg4 v st pmpcfg_n) j = vec_access_dec (st pmpcfg_n) j.
Proof.
  intros Hj. unfold cfg4. rewrite !cstep_acc by lia.
  destruct (Z.eqb_spec 3 j); try lia. destruct (Z.eqb_spec 2 j); try lia.
  destruct (Z.eqb_spec 1 j); try lia. destruct (Z.eqb_spec 0 j); try lia. reflexivity.
Qed.

Lemma uint_lbyte (b: mword 8) : uint b < 16 -> uint (lbyte b) = legal_nib (uint b).
Proof.
  intros Hb. pose proof (uint_range b) as R. cbn in R. specialize (R ltac:(lia)).
  pose proof (legal_nib_range (uint b) ltac:(lia)) as L. unfold lbyte.
  rewrite uint_of_int by lia. rewrite Z.mod_small by (cbn; lia). reflexivity.
Qed.

Definition nibok (v: mword 32) : Prop :=
  uint (vb v 0) < 16 /\ uint (vb v 1) < 16 /\ uint (vb v 2) < 16 /\ uint (vb v 3) < 16.

Definition unlocked4 (st: sstate) : Prop := forall i, 0 <= i < 4 -> pmpLocked (vec_access_dec (st pmpcfg_n) i) = false.

Definition okwC (st: sstate) (v: mword 32) : Prop := nibok v /\ unlocked4 st.

Lemma z_bytes (z: Z) : 0 <= z < 4294967296 ->
  z = PmpSpec.pmp_cfg z 0 + 256 * PmpSpec.pmp_cfg z 1 + 65536 * PmpSpec.pmp_cfg z 2 + 16777216 * PmpSpec.pmp_cfg z 3.
Proof.
  intros H. unfold PmpSpec.pmp_cfg.
  assert (E: forall k, 0 <= k -> Z.land (Z.shiftr z k) 255 = (z / 2 ^ k) mod 256).
  { intros k Hk. rewrite Z.shiftr_div_pow2 by exact Hk. change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
    reflexivity. }
  rewrite (E (8 * Z.of_nat 0)), (E (8 * Z.of_nat 1)), (E (8 * Z.of_nat 2)), (E (8 * Z.of_nat 3)) by (cbn; lia).
  replace (2 ^ (8 * Z.of_nat 0)) with 1 by reflexivity. replace (2 ^ (8 * Z.of_nat 1)) with 256 by reflexivity.
  replace (2 ^ (8 * Z.of_nat 2)) with 65536 by reflexivity. replace (2 ^ (8 * Z.of_nat 3)) with 16777216 by reflexivity.
  lia.
Qed.

Lemma nibok_bytes (v: mword 32) : nibok v ->
  uint v mod 256 < 16 /\ (uint v / 256) mod 256 < 16 /\ (uint v / 65536) mod 256 < 16 /\ (uint v / 16777216) mod 256 < 16.
Proof.
  intros [B0 [B1 [B2 B3]]].
  rewrite (uint_vb v 0) in B0 by lia. rewrite (uint_vb v 1) in B1 by lia.
  rewrite (uint_vb v 2) in B2 by lia. rewrite (uint_vb v 3) in B3 by lia.
  replace (2 ^ (8 * 0)) with 1 in B0 by reflexivity. replace (2 ^ (8 * 1)) with 256 in B1 by reflexivity.
  replace (2 ^ (8 * 2)) with 65536 in B2 by reflexivity. replace (2 ^ (8 * 3)) with 16777216 in B3 by reflexivity.
  rewrite Z.div_1_r in B0. repeat split; assumption.
Qed.

Lemma cfg4_u (v: mword 32) (st: sstate) : nibok v ->
  uint (vec_access_dec (cfg4 v st pmpcfg_n) 0) = legal_nib (uint v mod 256)
  /\ uint (vec_access_dec (cfg4 v st pmpcfg_n) 1) = legal_nib ((uint v / 256) mod 256)
  /\ uint (vec_access_dec (cfg4 v st pmpcfg_n) 2) = legal_nib ((uint v / 65536) mod 256)
  /\ uint (vec_access_dec (cfg4 v st pmpcfg_n) 3) = legal_nib ((uint v / 16777216) mod 256).
Proof.
  intros N. destruct N as [B0 [B1 [B2 B3]]].
  rewrite !cfg4_acc by lia. repeat split.
  - rewrite (uint_lbyte _ B0), (uint_vb v 0) by lia. replace (2 ^ (8 * 0)) with 1 by reflexivity. rewrite Z.div_1_r. reflexivity.
  - rewrite (uint_lbyte _ B1), (uint_vb v 1) by lia. replace (2 ^ (8 * 1)) with 256 by reflexivity. reflexivity.
  - rewrite (uint_lbyte _ B2), (uint_vb v 2) by lia. replace (2 ^ (8 * 2)) with 65536 by reflexivity. reflexivity.
  - rewrite (uint_lbyte _ B3), (uint_vb v 3) by lia. replace (2 ^ (8 * 3)) with 16777216 by reflexivity. reflexivity.
Qed.

Lemma unlocked4_of_rel (st: sstate) (cs: PrivRegs) : csr_rel csr_tblP st cs -> unlocked4 st.
Proof.
  intros H i Hi.
  assert (Hj: (Z.to_nat i < 4)%nat) by lia.
  pose proof (proj1 (byte_L_false _ (byte_bit7 st cs (Z.to_nat i) Hj H))) as L.
  rewrite Z2Nat.id in L by lia. exact L.
Qed.

Section InstC.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma ef_getCSRField_PC0 (s: MPrivMachine) : exec_free (getCSRField PMPCfg0) s = ONormal (r_pmpcfg0 s.(mpcsrs)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Local Opaque PmpSpec.pmp_legal.
  Lemma ef_setCSRField_PC0 (v: Z) (s: MPrivMachine) :
    exec_free (setCSRField PMPCfg0 v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_pmpcfg0 s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. cbv. reflexivity. Qed.

  Lemma m3A0_hRead (st: sstate) : run (read_CSR (Ox"3A0")) st = Some ((fun st : sstate => rd_cfg (st pmpcfg_n)) st, st).
  Proof. rewrite m3A0_read. apply run_pmpReadCfgReg0. Qed.

  Lemma m3A0_hWrite (st: sstate) (v: mword 32) : okwC st v ->
    run (write_CSR (Ox"3A0") v) st = Some (Ok ((fun (st: sstate) (v: mword 32) => rd_cfg (cfg4 v st pmpcfg_n)) st v),
      (fun (st: sstate) (v: mword 32) => cfg4 v st) st v).
  Proof.
    intros [[B0 [B1 [B2 B3]]] Hu]. rewrite m3A0_write, run_bind, run_bind0, (run_pmpWriteCfgReg0 v st B0 B1 B2 B3 Hu).
    rewrite run_pmpReadCfgReg0, run_ret. reflexivity.
  Qed.

  Lemma m3A0_hR (st: sstate) cs : csr_rel csr_tblA st cs -> uint ((fun st : sstate => rd_cfg (st pmpcfg_n)) st) = r_pmpcfg0 cs.
  Proof.
    intros H. cbv beta. rewrite uint_rd_cfg.
    assert (b0: uint (vec_access_dec (st pmpcfg_n) 0) = PmpSpec.pmp_cfg (r_pmpcfg0 cs) 0) by exact (H (e_pcfg 0) ltac:(in_list)).
    assert (b1: uint (vec_access_dec (st pmpcfg_n) 1) = PmpSpec.pmp_cfg (r_pmpcfg0 cs) 1) by exact (H (e_pcfg 1) ltac:(in_list)).
    assert (b2: uint (vec_access_dec (st pmpcfg_n) 2) = PmpSpec.pmp_cfg (r_pmpcfg0 cs) 2) by exact (H (e_pcfg 2) ltac:(in_list)).
    assert (b3: uint (vec_access_dec (st pmpcfg_n) 3) = PmpSpec.pmp_cfg (r_pmpcfg0 cs) 3) by exact (H (e_pcfg 3) ltac:(in_list)).
    pose proof (H e_prange ltac:(in_list)) as rg. cbn in rg.
    rewrite Z.shiftr_div_pow2 in rg by lia. replace (2 ^ 32) with 4294967296 in rg by reflexivity.
    assert (Hz: 0 <= r_pmpcfg0 cs < 4294967296).
    { pose proof (Z.div_mod (r_pmpcfg0 cs) 4294967296 ltac:(lia)) as Hdm.
      pose proof (Z.mod_pos_bound (r_pmpcfg0 cs) 4294967296 ltac:(lia)) as Hb.
      rewrite <- rg in Hdm. lia. }
    rewrite b0, b1, b2, b3. pose proof (z_bytes _ Hz) as Z.
    lia.
  Qed.

  Lemma m3A0_hW (st: sstate) cs (v: mword 32) : csr_rel csr_tblA st cs -> okwC st v ->
    csr_rel csr_tblA (cfg4 v st) (set_pmpcfg0 cs (uint v)).
  Proof.
    intros H [N Hu] e He.
    pose proof (nibok_bytes v N) as [n0 [n1 [n2 n3]]].
    pose proof (cfg4_u v st N) as [u0 [u1 [u2 u3]]].
    assert (U: 0 <= uint v < 4294967296) by (pose proof (uint_range v) as R; cbn in R; specialize (R ltac:(lia)); cbn in R; lia).
    pose proof (pmp_legal_nibs (uint v) U n0 n1 n2 n3) as [p0 [p1 [p2 [p3 p4]]]].
    pose proof (PmpSpec.pmp_legal_range (uint v)) as PR.
    destruct He as [<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[<-|[]]]]]]]]]]]]]]]].
    all: cbn -[cfg4 apc vec_access_dec PmpSpec.pmp_cfg PmpSpec.pmp_legal PmpSpec.pmp_addr].
    1-4: rewrite cfg4_other by discriminate.
    1: exact (H e_mscratch ltac:(in_list)).
    1: exact (H e_mtval ltac:(in_list)).
    1: exact (H e_mepc ltac:(in_list)).
    1: exact (H e_mcause ltac:(in_list)).
    - exact (eq_trans u0 (eq_sym p0)).
    - exact (eq_trans u1 (eq_sym p1)).
    - exact (eq_trans u2 (eq_sym p2)).
    - exact (eq_trans u3 (eq_sym p3)).
    - rewrite cfg4_other by discriminate. exact (H (e_paddr 0) ltac:(in_list)).
    - rewrite cfg4_other by discriminate. exact (H (e_paddr 1) ltac:(in_list)).
    - rewrite cfg4_other by discriminate. exact (H (e_paddr 2) ltac:(in_list)).
    - rewrite cfg4_other by discriminate. exact (H (e_paddr 3) ltac:(in_list)).
    - exact (eq_sym p4).
    - rewrite cfg4_acc_other by lia. exact (H e_pl4 ltac:(in_list)).
    - rewrite Z.shiftr_div_pow2 by lia. replace (2 ^ 32) with 4294967296 by reflexivity.
      symmetry. apply Z.div_small. lia.
  Qed.

  Lemma m3A0_hWx (st: sstate) (v: mword 32) :
    (forall i, 1 <= i < 32 -> cfg4 v st (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i)))
    /\ cfg4 v st PC = st PC.
  Proof. split; [intros i Hi|]; apply cfg4_other; discriminate. Qed.

  Lemma m3A0_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.PMPCfg0) s = ONormal (r_pmpcfg0 s.(mpcsrs)) s.
  Proof. exact (ef_getCSRField_PC0 s). Qed.

  Lemma m3A0_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.PMPCfg0 v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_pmpcfg0 s.(mpcsrs) v) s.(mpmode)).
  Proof. exact (ef_setCSRField_PC0 v s). Qed.

  Theorem equiv_CSR_3A0_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> nibok (csr_nv op (rd_cfg (st pmpcfg_n)) (sget st (ridx rs1)))) ->
    exists st' s', run (execute_CSRReg (Ox"3A0") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 928))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm Hn.
    exact (equiv_CSR_reg csr_tblA (fun st : sstate => rd_cfg (st pmpcfg_n)) (fun (st: sstate) (v: mword 32) => cfg4 v st)
      r_pmpcfg0 set_pmpcfg0 okwC m3A0_hR m3A0_hW m3A0_hWx m340_hTbl (Ox"3A0") (fun (st: sstate) (v: mword 32) => rd_cfg (cfg4 v st pmpcfg_n))
      m3A0_hRead m3A0_hWrite m3A0_check m3A0_ext m3A0_wcb m3A0_rcb m3A0_n344 m3A0_n144
      928 Spec.CSR.PMPCfg0 m3A0_lookup m3A0_hGet m3A0_hSet m3A0_perm op rs1 rd st s Hr Hc Hp Hm
      (fun Hw => conj (Hn Hw) (unlocked4_of_rel st _ (rel_P_of_A st _ Hc)))).
  Qed.

  Theorem equiv_CSR_3A0_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblA st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> nibok (csr_nv op (rd_cfg (st pmpcfg_n)) (zero_extend' 32 imm))) ->
    exists st' s', run (execute_CSRImm (Ox"3A0") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 928))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblA st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm Hn.
    exact (equiv_CSR_imm csr_tblA (fun st : sstate => rd_cfg (st pmpcfg_n)) (fun (st: sstate) (v: mword 32) => cfg4 v st)
      r_pmpcfg0 set_pmpcfg0 okwC m3A0_hR m3A0_hW m3A0_hWx m340_hTbl (Ox"3A0") (fun (st: sstate) (v: mword 32) => rd_cfg (cfg4 v st pmpcfg_n))
      m3A0_hRead m3A0_hWrite m3A0_check m3A0_ext m3A0_wcb m3A0_rcb m3A0_n344 m3A0_n144
      928 Spec.CSR.PMPCfg0 m3A0_lookup m3A0_hGet m3A0_hSet m3A0_perm op imm rd st s Hr Hc Hp Hm
      (fun Hw => conj (Hn Hw) (unlocked4_of_rel st _ (rel_P_of_A st _ Hc)))).
  Qed.
End InstC.
