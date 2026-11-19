(** * CSR [mtvec] (0x305) : les six instructions, Sail contre spécification

    Table réduite [csr_tblV] : la seule entrée [e_mtvec] ([uint (mtvec)] face à [4 * r_mtvb] plus [r_mtvm]).
    Écriture : Sail ([set_mtvec], [legalize_tvec] : mode direct seul, le mode vectoriel et les modes réservés laissent le
    mode ancien) range la valeur dont le mode est conservé ; la spécification range [mtvb] = valeur / 4 et [mtvm] = 0.
    Précondition sur l'état : le mode de [mtvec] est nul ([uint mtvec mod 4 = 0]). *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List.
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
  Aizelin.Sail.SailBytes Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec
  Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrInst Aizelin.Sail.SailMret Aizelin.Sail.SailTrap Aizelin.Sail.SailDecode Aizelin.Sail.SailTrapSpec.
Import Defs.
Local Open Scope Z_scope.

Definition e_mtvec : csr_entry := (fun st : sstate => uint (st mtvec), fun cs => Z.lor (Z.shiftl (r_mtvb cs) 2) (r_mtvm cs)).
Definition csr_tblV : list csr_entry := e_mtvec :: nil.

(** Valeur rangée par [set_mtvec] quand le mode ancien est nul : le mode de la valeur écrite est effacé. *)
Definition tvl (v: mword 32) : mword 32 := update_subrange_vec_dec v 1 0 (zeros' (1 - (0 - 1))).

Lemma uint_tvl (v: mword 32) : uint (tvl v) = Z.land (uint v) (-4).
Proof.
  unfold tvl. rewrite (uint_update_sub v 1 0 (zeros' (1 - (0 - 1)))) by lia.
  assert (U: uint (zeros' (1 - (0 - 1)) : mword (1 - (0 - 1))) = 0) by (vm_compute; reflexivity).
  rewrite U. rewrite Z.shiftl_0_r, Z.lor_0_r. reflexivity.
Qed.

Lemma m305_check (acc: CSRAccessType) (st: sstate) : run (check_CSR_result (Ox"305") Machine acc) st = Some (CSR_Check_OK tt, st).
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m305_ext (acc: CSRAccessType) : ext_check_CSR (Ox"305") Machine acc = true.
Proof. destruct acc; vm_compute; reflexivity. Qed.
Lemma m305_lookup : Spec.CSR.lookupCSR 773 = Spec.CSR.MTVec.
Proof. vm_compute. reflexivity. Qed.
Lemma m305_perm (b: bool) : orb (orb (PrivMode_ltb Spec.Machine.Machine (decodePrivMode (bitSlice 773 8 10)))
    (andb (Z.eqb (bitSlice 773 10 12) 3) b)) (negb (ExecuteCSR.csr_exists 773)) = false.
Proof. destruct b; vm_compute; reflexivity. Qed.
Lemma m305_n344 : eq_vec (Ox"305" : mword 12) (Ox"344") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m305_n144 : eq_vec (Ox"305" : mword 12) (Ox"144") = false. Proof. vm_compute. reflexivity. Qed.
Lemma m305_wcb (st: sstate) v : run (csr_id_write_callback (Ox"305") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m305_rcb (st: sstate) v : run (csr_id_read_callback (Ox"305") v) st = Some (tt, st). Proof. vm_compute. reflexivity. Qed.
Lemma m305_read : read_CSR (Ox"305") = get_mtvec tt.
Proof. unfold read_CSR. sel. reflexivity. Qed.
Lemma m305_write (v: mword 32) : write_CSR (Ox"305") v = (set_mtvec v >>= fun w => returnM (Ok w)).
Proof. unfold write_CSR. sel. reflexivity. Qed.

Lemma tvf (m: mword 2) : trapVectorMode_forwards m
  = (if Z.eqb (uint m) 0 then TV_Direct else if Z.eqb (uint m) 1 then TV_Vector else TV_Reserved).
Proof.
  unfold trapVectorMode_forwards. cbv zeta.
  assert (u0: uint (('b"00") : mword 2) = 0) by (vm_compute; reflexivity).
  assert (u1: uint (('b"01") : mword 2) = 1) by (vm_compute; reflexivity).
  assert (u2: uint (('b"10") : mword 2) = 2) by (vm_compute; reflexivity).
  rewrite !SailMret.eq_vec_uint, u0, u1, u2.
  destruct (Z.eqb (uint m) 0) eqn:E0; [reflexivity|].
  destruct (Z.eqb (uint m) 1) eqn:E1; [reflexivity|].
  destruct (Z.eqb (uint m) 2) eqn:E2; reflexivity.
Qed.

Lemma land_m4_id (x: Z) : 0 <= x -> x mod 4 = 0 -> Z.land x (-4) = x.
Proof.
  intros Hx H. apply Z.bits_inj'. intros j Hj.
  rewrite Z.land_spec.
  change (-4) with (Z.lnot 3). rewrite tb_lnot by lia.
  destruct (Z_lt_dec j 2) as [A|A].
  - assert (Tb: Z.testbit x j = false).
    { rewrite <- (Z.mod_pow2_bits_low x 2 j) by lia. change (2 ^ 2) with 4. rewrite H. apply Z.bits_0. }
    rewrite Tb. reflexivity.
  - assert (T3: Z.testbit 3 j = false) by (apply (tb_hi' 3 2 j); lia).
    rewrite T3. cbn. apply Bool.andb_true_r.
Qed.

Lemma uint_mtvec_mode' (m: mword 32) : uint (_get_Mtvec_Mode m) = Z.shiftr (uint m) 0 mod 2 ^ 2.
Proof. exact (uint_subrange m 1 0 ltac:(lia) ltac:(lia)). Qed.

Lemma land_m4_mod (x: Z) : Z.land x (-4) mod 4 = 0.
Proof.
  change 4 with (2 ^ 2). rewrite <- Z.land_ones by lia. rewrite <- Z.land_assoc.
  assert (E: Z.land (-4) (Z.ones 2) = 0) by (vm_compute; reflexivity). rewrite E. apply Z.land_0_r.
Qed.

Lemma mode_tvl (v: mword 32) : uint (_get_Mtvec_Mode (tvl v)) = 0.
Proof. rewrite uint_mtvec_mode', Z.shiftr_0_r, uint_tvl. exact (land_m4_mod _). Qed.

Lemma tvl_id (v: mword 32) : uint (_get_Mtvec_Mode v) = 0 -> tvl v = v.
Proof.
  intros H. apply mw_ext_gen. rewrite uint_tvl. rewrite uint_mtvec_mode', Z.shiftr_0_r in H.
  change (2 ^ 2) with 4 in H. apply land_m4_id; [exact (proj1 (uint_range32 v)) | exact H].
Qed.

Lemma wrrd_mtvec (st: sstate) (x: mword 32) : run (write_reg mtvec x >> read_reg mtvec : monad exception (mword 32)) st = Some (x, supd st mtvec x).
Proof. rewrite run_bind0, run_wr. cbv iota. rewrite run_rd32, supd_same. reflexivity. Qed.

Lemma run_set_mtvec (st: sstate) (v: mword 32) : uint (st mtvec) mod 4 = 0 ->
  run (set_mtvec v) st = Some (tvl v, supd st mtvec (tvl v)).
Proof.
  intros H. unfold set_mtvec. rewrite run_bind, run_rd32. cbv iota. unfold legalize_tvec. cbv [Mk_Mtvec].
  assert (Hold : uint (_get_Mtvec_Mode (st mtvec)) = 0).
  { rewrite uint_mtvec_mode', Z.shiftr_0_r. exact H. }
  assert (Hz : _get_Mtvec_Mode (st mtvec) = zeros' 2).
  { apply mw_ext_gen. rewrite Hold. vm_compute. reflexivity. }
  rewrite Hz. unfold plat_mtvec_direct_mode_supported, plat_mtvec_vectored_mode_supported, xtvec_mode_reserved_behavior.
  change (_update_Mtvec_Mode v (zeros' 2)) with (tvl v).
  rewrite tvf.
  assert (Hal : (plat_mtvec_direct_base_alignment_exp >? 2) = false) by reflexivity.
  assert (Hal2 : (plat_mtvec_vectored_base_alignment_exp >? 2) = false) by reflexivity.
  assert (Htl : Z.eqb (uint (_get_Mtvec_Mode (tvl v))) 0 = true) by (rewrite mode_tvl; reflexivity).
  destruct (Z.eqb (uint (_get_Mtvec_Mode v)) 0) eqn:E0.
  - apply Z.eqb_eq in E0. assert (E0' : Z.eqb (uint (_get_Mtvec_Mode v)) 0 = true) by (apply Z.eqb_eq; exact E0).
    rewrite (tvl_id v E0). cbv iota.
    repeat (first [ rewrite run_bind | rewrite run_ret | rewrite wrrd_mtvec | rewrite tvf | rewrite E0' | rewrite Hal ]; cbv beta iota).
    reflexivity.
  - destruct (Z.eqb (uint (_get_Mtvec_Mode v)) 1) eqn:E1.
    + cbv iota.
      repeat (first [ rewrite run_bind | rewrite run_ret | rewrite wrrd_mtvec | rewrite tvf | rewrite Htl | rewrite Hal ]; cbv beta iota).
      reflexivity.
    + cbv iota.
      repeat (first [ rewrite run_bind | rewrite run_ret | rewrite wrrd_mtvec | rewrite tvf | rewrite Htl | rewrite Hal ]; cbv beta iota).
      reflexivity.
Qed.

Lemma xreg_ne_mtvec i : 1 <= i < 32 -> R_bitvector_32 (xreg i) <> R_bitvector_32 mtvec.
Proof.
  intros H E. injection E as E. apply (f_equal regnum) in E. rewrite regnum_xreg in E by lia. cbn in E. lia.
Qed.

Lemma shr_shl_land (u: Z) : Z.shiftl (Z.shiftl u (-2)) 2 = Z.land u (-4).
Proof.
  apply Z.bits_inj'. intros j Hj.
  change (Z.shiftl u (-2)) with (Z.shiftr u 2). rewrite tb_shl by lia. rewrite tb_shr_t by lia.
  rewrite Z.land_spec. change (-4) with (Z.lnot 3). rewrite tb_lnot by lia.
  destruct (Z_lt_dec j 2) as [A|A].
  - destruct (Z.leb 0 (j - 2)) eqn:E; [apply Z.leb_le in E; lia|].
    assert (T3: Z.testbit 3 j = true) by (rewrite <- (Z.ones_spec_low 2 j) by lia; reflexivity).
    rewrite T3. cbn. symmetry. apply Bool.andb_false_r.
  - destruct (Z.leb 0 (j - 2)) eqn:E; [|apply Z.leb_gt in E; lia].
    assert (T3: Z.testbit 3 j = false) by (apply (tb_hi' 3 2 j); lia).
    rewrite T3. cbn. rewrite Bool.andb_true_r. f_equal. lia.
Qed.

Definition g_tv (cs: PrivRegs) : Z := Z.lor (Z.shiftl (r_mtvb cs) 2) (r_mtvm cs).
Definition wr_tv (cs: PrivRegs) (v: Z) : PrivRegs := set_mtvb (set_mtvm cs 0) (Z.shiftl v (-2)).

Lemma m305_hR (st: sstate) cs : csr_rel csr_tblV st cs -> uint ((fun st : sstate => st mtvec) st) = g_tv cs.
Proof. intros H. exact (H e_mtvec (or_introl eq_refl)). Qed.

Lemma m305_hW (st: sstate) cs (v: mword 32) : csr_rel csr_tblV st cs ->
  csr_rel csr_tblV (supd st mtvec (tvl v)) (wr_tv cs (uint v)).
Proof.
  intros H e [<-|[]]. unfold e_mtvec. cbn [fst snd]. rewrite supd_same. rewrite uint_tvl. unfold wr_tv, g_tv. cbn [r_mtvb r_mtvm set_mtvb set_mtvm].
  rewrite Z.lor_0_r. symmetry. apply shr_shl_land.
Qed.

Lemma m305_hWx (st: sstate) (v: mword 32) :
  (forall i, 1 <= i < 32 -> supd st mtvec v (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i))) /\ supd st mtvec v PC = st PC.
Proof.
  split.
  - intros i Hi. apply supd_other. apply not_eq_sym, xreg_ne_mtvec. exact Hi.
  - apply supd_other. discriminate.
Qed.

Lemma m305_hTbl : forall e, In e csr_tblV -> forall (st: sstate) n (v: mword 32), 0 <= n < 32 -> fst e (sset st n v) = fst e st.
Proof.
  intros e [<-|[]] st n v Hn. unfold e_mtvec. cbn. unfold sset. destruct (Z.eqb_spec n 0) as [->|Hn0]; [reflexivity|].
  rewrite supd_other; [reflexivity|]. apply xreg_ne_mtvec. lia.
Qed.

Lemma m305_hRead (st: sstate) : run (read_CSR (Ox"305")) st = Some ((fun st : sstate => st mtvec) st, st).
Proof. rewrite m305_read. unfold get_mtvec. exact (run_rd32 mtvec st). Qed.

Lemma m305_hWrite (st: sstate) (v: mword 32) : uint (st mtvec) mod 4 = 0 ->
  run (write_CSR (Ox"305") v) st = Some (Ok ((fun (_: sstate) (v: mword 32) => tvl v) st v), (fun (st: sstate) (v: mword 32) => supd st mtvec (tvl v)) st v).
Proof.
  intros H. rewrite m305_write, run_bind, (run_set_mtvec st v H). cbv iota. rewrite run_ret. reflexivity.
Qed.

Section Inst.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Lemma ef_getCSRField_MTVecMode (s: MPrivMachine) : exec_free (getCSRField MTVecMode) s = ONormal (r_mtvm s.(mpcsrs)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_setCSRField_MTVecMode (v: Z) (s: MPrivMachine) :
    exec_free (setCSRField MTVecMode v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mtvm s.(mpcsrs) 0) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_setCSRField_MTVecBase (v: Z) (s: MPrivMachine) :
    exec_free (setCSRField MTVecBase v) s = ONormal tt (mkMPrivMachine s.(mpbase) (set_mtvb s.(mpcsrs) v) s.(mpmode)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Lemma m305_hGet (s: MPrivMachine) : exec_free (CSRGetSet.getCSR Spec.CSR.MTVec) s = ONormal (g_tv s.(mpcsrs)) s.
  Proof.
    change (CSRGetSet.getCSR Spec.CSR.MTVec) with (Monads.Bind (getCSRField MTVecBase) (fun base =>
      Monads.Bind (getCSRField MTVecMode) (fun mode => Monads.Return (Z.lor (Z.shiftl base 2) mode)))).
    rewrite exec_free_bind, ef_getCSRField_MTVecBase. cbv iota beta.
    rewrite exec_free_bind, ef_getCSRField_MTVecMode. cbv iota beta. reflexivity.
  Qed.

  Lemma m305_hSet (v: Z) (s: MPrivMachine) :
    exec_free (CSRGetSet.setCSR Spec.CSR.MTVec v) s = ONormal tt (mkMPrivMachine s.(mpbase) (wr_tv s.(mpcsrs) v) s.(mpmode)).
  Proof.
    change (CSRGetSet.setCSR Spec.CSR.MTVec v) with (Monads.Bind (setCSRField MTVecMode (bitSlice v 0 2)) (fun _ =>
      setCSRField MTVecBase (Z.shiftl v (-2)))).
    rewrite exec_free_bind, ef_setCSRField_MTVecMode. cbv iota beta. cbn [mpbase mpcsrs mpmode].
    rewrite ef_setCSRField_MTVecBase. reflexivity.
  Qed.

  Theorem equiv_CSR_305_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblV st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    uint (st mtvec) mod 4 = 0 ->
    exists st' s', run (execute_CSRReg (Ox"305") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 773))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblV st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm Hok. exact (equiv_CSR_reg csr_tblV (fun st : sstate => st mtvec) (fun (st: sstate) (v: mword 32) => supd st mtvec (tvl v))
      g_tv wr_tv (fun st _ => uint (st mtvec) mod 4 = 0) m305_hR (fun st cs v H _ => m305_hW st cs v H) (fun st v => m305_hWx st (tvl v)) m305_hTbl (Ox"305") (fun (_: sstate) (v: mword 32) => tvl v)
      m305_hRead (fun st v Hk => m305_hWrite st v Hk) m305_check m305_ext m305_wcb m305_rcb m305_n344 m305_n144
      773 Spec.CSR.MTVec m305_lookup m305_hGet m305_hSet m305_perm op rs1 rd st s Hr Hc Hp Hm (fun _ => Hok)).
  Qed.

  Theorem equiv_CSR_305_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    rel st s -> csr_rel csr_tblV st s.(mpcsrs) -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    uint (st mtvec) mod 4 = 0 ->
    exists st' s', run (execute_CSRImm (Ox"305") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 773))) s = ONormal tt s'
      /\ rel st' s' /\ csr_rel csr_tblV st' s'.(mpcsrs).
  Proof.
    intros Hr Hc Hp Hm Hok. exact (equiv_CSR_imm csr_tblV (fun st : sstate => st mtvec) (fun (st: sstate) (v: mword 32) => supd st mtvec (tvl v))
      g_tv wr_tv (fun st _ => uint (st mtvec) mod 4 = 0) m305_hR (fun st cs v H _ => m305_hW st cs v H) (fun st v => m305_hWx st (tvl v)) m305_hTbl (Ox"305") (fun (_: sstate) (v: mword 32) => tvl v)
      m305_hRead (fun st v Hk => m305_hWrite st v Hk) m305_check m305_ext m305_wcb m305_rcb m305_n344 m305_n144
      773 Spec.CSR.MTVec m305_lookup m305_hGet m305_hSet m305_perm op imm rd st s Hr Hc Hp Hm (fun _ => Hok)).
  Qed.
End Inst.
