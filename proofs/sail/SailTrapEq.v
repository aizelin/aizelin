(** * ECALL et EBREAK : équivalence Sail / spécification (entrée en trap)

    [equiv_ECALL], [equiv_EBREAK] : en privilège Machine ou User (des deux côtés), [execute_ECALL] / [execute_EBREAK] de
    Sail rendent [Trap], [handle_exception] fait l'entrée en trap, et [Execute.execute] de la spécification termine par
    [OEarly] (trap finalisé).  Après l'entrée (et le pas du pc, [PC] := [nextPC]), les états sont en relation : registres
    entiers, pc, [csr_rel csr_tblA], [mst_rel], [mtv_rel], privilège Machine. *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List Bool.
From Stdlib Require Import btauto.Btauto.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailDecode Aizelin.Sail.SailJump
  Aizelin.Sail.SailMret Aizelin.Sail.SailMretBits Aizelin.Sail.SailMretEq Aizelin.Sail.SailMretSpec Aizelin.Sail.SailTrap
  Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailDecodeBridge
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailEquivJump Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrInst.
Import Defs.
Local Open Scope Z_scope.

(** [mtvec] face à [r_mtvb] : base alignée sur 4, mode direct. *)
Definition mtv_rel (st: sstate) (cs: PrivRegs) : Prop :=
  uint (st mtvec) = 4 * r_mtvb cs /\ 0 <= r_mtvb cs < 2 ^ 30.

Lemma tb_upd_g {n} (w: mword n) (m o: Z) (b: mword (m - (o - 1))) (j: Z) : 0 <= o -> o <= m -> m < n -> 0 <= j ->
  Z.testbit (uint (update_subrange_vec_dec w m o b)) j
  = if (Z.leb o j && Z.leb j m)%bool then Z.testbit (uint b) (j - o) else Z.testbit (uint w) j.
Proof.
  intros Ho Hm Hn Hj. rewrite uint_update_sub by lia.
  pose proof (uint_range b) as Rb. specialize (Rb ltac:(lia)).
  rewrite Z.lor_spec, Z.land_spec, tb_lnot by lia. rewrite tb_shl by lia. rewrite tb_shl by lia. rewrite tb_ones_t by lia.
  destruct (Z_lt_dec j o) as [A|A].
  - simp_cmp. rewrite (Z.testbit_neg_r (uint b) (j - o)) by lia. cbn. btauto.
  - destruct (Z_le_dec j m) as [B|B].
    + simp_cmp. cbn. btauto.
    + simp_cmp. rewrite (tb_hi' (uint b) (m - (o - 1)) (j - o)) by lia. cbn. btauto.
Qed.

(** [mcause] après l'entrée en trap : le code, sans bit d'interruption. *)
Lemma trap_mcause_val (w: mword 32) (e: ExceptionType) (c: Z) :
  uint (zero_extend' (32 - 1) (exceptionType_bits_forwards e) : mword (32 - 1)) = c -> 0 <= c < 2 ^ 31 ->
  uint (trap_mcause w (exceptionType_bits_forwards e)) = c.
Proof.
  intros Hz Hc. unfold trap_mcause.
  apply Z.bits_inj'. intros j Hj.
  rewrite tb_upd_g by lia.
  pose proof (uint_range32 w) as Rw.
  destruct (Z.leb 0 j && Z.leb j (32 - 2))%bool eqn:E.
  - apply andb_prop in E as [E1 E2]. rewrite Z.leb_le in E1, E2.
    assert (Hz2 : @uint (32 - 2 - (0 - 1)) (zero_extend' (32 - 1) (exceptionType_bits_forwards e)) = c) by exact Hz.
    rewrite Hz2. rewrite Z.sub_0_r. reflexivity.
  - rewrite tb_upd_g by lia.
    destruct (Z.leb (32 - 1) j && Z.leb j (32 - 1))%bool eqn:E'.
    + apply andb_prop in E' as [E1 E2]. rewrite Z.leb_le in E1, E2. assert (j = 31) by lia. subst j.
      assert (Hu: @uint (32 - 1 - (32 - 1 - 1)) (bool_to_bit false) = 0) by (vm_compute; reflexivity).
      rewrite Hu. rewrite Z.bits_0. symmetry. apply (tb_hi' c 31 31); lia.
    + assert (Hj31: 32 <= j).
      { apply andb_false_iff in E. apply andb_false_iff in E'.
        destruct E as [E|E]; destruct E' as [E'|E'];
          repeat match goal with H: Z.leb ?a ?b = false |- _ => apply Z.leb_gt in H end; lia. }
      rewrite (tb_hi' (uint w) 32 j) by lia. symmetry. apply (tb_hi' c 31 j); lia.
Qed.

Definition pbit (p: Privilege) : bool := match p with Machine => true | _ => false end.

Lemma trap_ms_bits (w: mword 64) (p: Privilege) : (p = Machine \/ p = User) ->
  tb (trap_ms w p) 3 = false /\ tb (trap_ms w p) 7 = tb w 3 /\ tb (trap_ms w p) 11 = pbit p /\ tb (trap_ms w p) 12 = pbit p
  /\ tb (trap_ms w p) 17 = tb w 17 /\ tb (trap_ms w p) 39 = false.
Proof.
  intros Hp. unfold trap_ms, tb. repeat split.
  - destruct Hp as [H|H]; subst p; rewrite tb_upd by lia; rewrite tb_upd by lia; rewrite tb_upd by lia; rewrite tb_upd by lia; rewrite tb_upd by lia;
      vm_compute; reflexivity.
  - destruct Hp as [H|H]; subst p; rewrite tb_upd by lia; rewrite tb_upd by lia; rewrite tb_upd by lia; rewrite tb_upd by lia; rewrite tb_upd by lia;
      cbn; unfold _get_Mstatus_MIE; exact (tb_sub1 w 3 ltac:(lia) ltac:(lia)).
  - destruct Hp as [H|H]; subst p; rewrite tb_upd by lia; rewrite tb_upd by lia; rewrite tb_upd by lia; vm_compute; reflexivity.
  - destruct Hp as [H|H]; subst p; rewrite tb_upd by lia; rewrite tb_upd by lia; rewrite tb_upd by lia; vm_compute; reflexivity.
  - repeat (rewrite tb_ms_aux by lia). reflexivity.
  - destruct Hp as [H|H]; subst p; rewrite tb_upd by lia; rewrite tb_upd by lia; vm_compute; reflexivity.
Qed.

Lemma uint_mtvec_mode (m: mword 32) : uint (_get_Mtvec_Mode m) = Z.shiftr (uint m) 0 mod 2 ^ 2.
Proof. exact (uint_subrange m 1 0 ltac:(lia) ltac:(lia)). Qed.

Lemma uint_mtvec_base (m: mword 32) : uint (_get_Mtvec_Base m) = Z.shiftr (uint m) 2 mod 2 ^ 30.
Proof. exact (uint_subrange m 31 2 ltac:(lia) ltac:(lia)). Qed.

Lemma mode_zero (m: mword 32) : uint m mod 4 = 0 -> trapVectorMode_forwards (_get_Mtvec_Mode m) = TV_Direct.
Proof.
  intros H. unfold trapVectorMode_forwards. cbv zeta.
  match goal with |- context [eq_vec ?a ?b] =>
    assert (E0: eq_vec a b = true) by (rewrite SailMret.eq_vec_uint, uint_mtvec_mode, Z.shiftr_0_r; change (2 ^ 2) with 4; rewrite H; reflexivity);
    rewrite E0 end.
  reflexivity.
Qed.

Lemma tvec_val (m: mword 32) (b: Z) : uint m = 4 * b -> 0 <= b < 2 ^ 30 ->
  uint (concat_vec (_get_Mtvec_Base m) (('b"00") : mword 2)) = 4 * b.
Proof.
  intros H Hb. rewrite (uint_concat (a := 32 - 2) (b := 2) _ _ ltac:(lia) ltac:(lia)).
  rewrite uint_mtvec_base, H.
  assert (E: Z.shiftr (4 * b) 2 = b) by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; rewrite Z.mul_comm; apply Z.div_mul; lia).
  rewrite E, Z.mod_small by lia.
  assert (U: uint ((('b"00") : mword 2)) = 0) by (vm_compute; reflexivity). rewrite U.
  rewrite Z.lor_0_r. rewrite Z.shiftl_mul_pow2 by lia. lia.
Qed.

Lemma xreg_ne_named (i: Z) (r: register_bitvector_32) : 1 <= i < 32 ->
  (r = mcause \/ r = mtval \/ r = mtval2 \/ r = mtinst \/ r = mepc \/ r = nextPC \/ r = PC) ->
  xreg i <> r.
Proof.
  intros H Hr E. apply (f_equal regnum) in E. rewrite regnum_xreg in E by lia.
  destruct Hr as [Hr|[Hr|[Hr|[Hr|[Hr|[Hr|Hr]]]]]]; subst r; cbn in E; lia.
Qed.

Definition frame_trap (st st': sstate) : Prop :=
  forall r : register, r <> mcause -> r <> mstatus -> r <> mtval -> r <> mtval2 -> r <> mtinst -> r <> mepc
    -> r <> cur_privilege -> r <> nextPC -> r <> PC -> st' r = st r.

Lemma csr_rel_trap (st st2: sstate) (cs cs': PrivRegs) : frame_trap st st2 -> csr_rel csr_tblA st cs ->
  r_mscratch cs' = r_mscratch cs -> r_pmpcfg0 cs' = r_pmpcfg0 cs -> r_pmpaddr0 cs' = r_pmpaddr0 cs -> r_pmpaddr1 cs' = r_pmpaddr1 cs
  -> r_pmpaddr2 cs' = r_pmpaddr2 cs -> r_pmpaddr3 cs' = r_pmpaddr3 cs ->
  uint (st2 mtval) = r_mtval cs' -> uint (apc (st2 mepc)) = r_mepc cs' ->
  uint (st2 mcause) = Z.lor (Z.shiftl (r_mci cs') 31) (r_mcc cs') ->
  csr_rel csr_tblA st2 cs'.
Proof.
  intros Hf H F1 F2 F3 F4 F5 F6 Vt Ve Vc e He. pose proof (H e He) as Hh.
  cbn [csr_tblA In] in He.
  repeat (destruct He as [<-|He]); try contradiction;
    first [ exact Vt | exact Ve | exact Vc
          | (cbn -[apc] in Hh |- *; repeat (rewrite Hf by discriminate);
             repeat (first [rewrite F1 | rewrite F2 | rewrite F3 | rewrite F4 | rewrite F5 | rewrite F6]); exact Hh) ].
Qed.

Section Core.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation sregs := (@sregs Mem Registers).
  Local Notation spc := (@spc Mem Registers).
  Local Notation snpc := (@snpc Mem Registers).
  Local Notation sgetr := (@sgetr Mem Registers).
  Local Notation rel := (@rel Mem Registers).

  Definition pmode_of (p: Privilege) : PrivMode := match p with Machine => Spec.Machine.Machine | _ => Spec.Machine.User end.

  Theorem trap_core (st st1: sstate) (s s': MPrivMachine) (p: Privilege) (code: Z) :
    rel st s -> csr_rel csr_tblA st (mpcsrs s) -> mst_rel st (mpcsrs s) -> mtv_rel st (mpcsrs s) ->
    (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    (code = 3 \/ code = 8 \/ code = 11) -> trap_result s s' code ->
    st1 mstatus = trap_ms (st mstatus) p -> uint (st1 mcause) = code -> st1 mtval = zeros' 32 ->
    st1 mepc = st PC -> st1 cur_privilege = Machine ->
    st1 nextPC = concat_vec (_get_Mtvec_Base (st mtvec)) (('b"00") : mword 2) ->
    frame_trap st st1 ->
    let st2 := supd st1 PC (st1 nextPC) in
    rel st2 s' /\ csr_rel csr_tblA st2 (mpcsrs s') /\ mst_rel st2 (mpcsrs s') /\ mtv_rel st2 (mpcsrs s')
    /\ st2 cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine /\ st2 misa = st misa
    /\ tb (st2 mstatus) 39 = false /\ (r_mpp (mpcsrs s') = 0 \/ r_mpp (mpcsrs s') = 3).
  Proof.
    intros Hrel Hcsr Hmst Hmtv Hp Hcp Hmd Hcode Htr M1 C1 V1 E1 P1 T1 F1 st2.
    destruct Htr as (Hcs & Hm' & Hpc' & Hnpc' & Hreg).
    destruct (trap_fields (mpmode s) code (regToZ_unsigned (spc s)) (mpcsrs s)) as
      (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14 & G15 & G16).
    rewrite <- Hcs in G1, G2, G3, G4, G5, G6, G7, G8, G9, G10, G11, G12, G13, G14, G15, G16.
    assert (Hf2 : frame_trap st st2).
    { intros r H1 H2 H3 H4 H5 H6 H7 H8 H9. unfold st2. rewrite supd_other by (apply not_eq_sym; exact H9). apply F1; assumption. }
    assert (Hxr : forall i, 1 <= i < 32 -> st2 (R_bitvector_32 (xreg i)) = st (R_bitvector_32 (xreg i))).
    { intros i Hi. apply Hf2; try discriminate; intro E; injection E as E;
        first [ exact (xreg_ne_named i mcause Hi ltac:(tauto) E) | exact (xreg_ne_named i mtval Hi ltac:(tauto) E)
              | exact (xreg_ne_named i mtval2 Hi ltac:(tauto) E) | exact (xreg_ne_named i mtinst Hi ltac:(tauto) E)
              | exact (xreg_ne_named i mepc Hi ltac:(tauto) E) | exact (xreg_ne_named i nextPC Hi ltac:(tauto) E)
              | exact (xreg_ne_named i PC Hi ltac:(tauto) E) ]. }
    destruct Hrel as [Hr Hpcr].
    assert (HtvecU : uint (concat_vec (_get_Mtvec_Base (st mtvec)) (('b"00") : mword 2) : mword 32) = 4 * r_mtvb (mpcsrs s)).
    { destruct Hmtv as [H1 H2]. exact (tvec_val (st mtvec) _ H1 H2). }
    assert (Hst2mstatus : st2 mstatus = trap_ms (st mstatus) p).
    { unfold st2. rewrite supd_other by discriminate. exact M1. }
    destruct (trap_ms_bits (st mstatus) p Hp) as (B3 & B7 & B11 & B12 & B17 & B39).
    destruct Hmst as (Mm3 & Mm7 & Mmpp & Mm17).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
    - (* rel *)
      split.
      + intros i Hi. rewrite (Hxr i Hi). rewrite (Hr i Hi). unfold sgetr. rewrite Hreg. reflexivity.
      + unfold st2. rewrite supd_same. rewrite T1. rewrite Hpc'. apply to_mw_ext. rewrite HtvecU.
        change (ZToReg (r_mtvb (mpcsrs s) * 4)) with (Zmod.of_Z (2 ^ 32) (r_mtvb (mpcsrs s) * 4)).
        rewrite Zmod.unsigned_of_Z. destruct Hmtv as [H1 H2]. rewrite Z.mod_small; lia.
    - (* csr_rel *)
      refine (csr_rel_trap st st2 (mpcsrs s) (mpcsrs s') Hf2 Hcsr G1 G11 G12 G13 G14 G15 _ _ _).
      + rewrite G3. unfold st2. rewrite supd_other by discriminate. rewrite V1. vm_compute. reflexivity.
      + rewrite G2. unfold st2. rewrite supd_other by discriminate. rewrite E1. rewrite uint_apc. rewrite Hpcr, uint_to_mw. reflexivity.
      + rewrite G7, G6. unfold st2. rewrite supd_other by discriminate. rewrite C1. rewrite Z.shiftl_0_l, Z.lor_0_l. reflexivity.
    - (* mst_rel *)
      unfold mst_rel. rewrite Hst2mstatus.
      refine (conj _ (conj _ (conj _ _))).
      + rewrite B3, G8. reflexivity.
      + rewrite B7, G9. exact Mm3.
      + rewrite B11, B12, G10, Hmd. destruct Hp as [H|H]; subst p; vm_compute; reflexivity.
      + rewrite B17, G16. exact Mm17.
    - (* mtv_rel *)
      unfold mtv_rel. rewrite G4. destruct Hmtv as [H1 H2]. split; [|exact H2].
      rewrite (Hf2 (R_bitvector_32 mtvec)) by discriminate. exact H1.
    - unfold st2. rewrite supd_other by discriminate. exact P1.
    - exact Hm'.
    - rewrite (Hf2 (R_bitvector_32 misa)) by discriminate. reflexivity.
    - rewrite Hst2mstatus. exact B39.
    - rewrite G10, Hmd. destruct Hp as [H|H]; subst p; vm_compute; [right|left]; reflexivity.
  Qed.

  Lemma mtv_dir (st: sstate) (cs: PrivRegs) : mtv_rel st cs -> trapVectorMode_forwards (_get_Mtvec_Mode (st mtvec)) = TV_Direct.
  Proof.
    intros [H1 H2]. apply mode_zero. rewrite H1. rewrite Z.mul_comm. apply Z.mod_mul. lia.
  Qed.

  Definition code_of (p: Privilege) : Z := match p with Machine => 11 | _ => 8 end.

  Theorem equiv_ECALL (st: sstate) (s: MPrivMachine) (p: Privilege) :
    rel st s -> csr_rel csr_tblA st (mpcsrs s) -> mst_rel st (mpcsrs s) -> mtv_rel st (mpcsrs s) ->
    (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    exists st1 s', run (execute_ECALL tt) st = Some (Trap (p, ctx_ecall p, st PC), st)
      /\ run (handle_exception (ctx_ecall p)) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction Ecall)) s = OEarly s'
      /\ let st2 := supd st1 PC (st1 nextPC) in
         rel st2 s' /\ csr_rel csr_tblA st2 (mpcsrs s') /\ mst_rel st2 (mpcsrs s') /\ mtv_rel st2 (mpcsrs s')
         /\ st2 cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine /\ st2 misa = st misa
         /\ tb (st2 mstatus) 39 = false /\ (r_mpp (mpcsrs s') = 0 \/ r_mpp (mpcsrs s') = 3).
  Proof.
    intros Hrel Hcsr Hmst Hmtv Hp Hcp Hmd.
    destruct (hyps_ecall p) as (Hgen & Hval & Hgva).
    destruct (run_handle_exception (ctx_ecall p) None Hgen Hval Hgva eq_refl eq_refl st p Hp Hcp (mtv_dir st _ Hmtv))
      as (st1 & R1 & M1 & C1 & V1 & E1 & P1 & T1 & F1).
    assert (Hs : (mpmode s = Spec.Machine.Machine /\ code_of p = 11) \/ (mpmode s = Spec.Machine.User /\ code_of p = 8)).
    { destruct Hp as [H|H]; subst p; [left|right]; split; try exact Hmd; reflexivity. }
    destruct (exec_Ecall s (code_of p) Hs) as (s' & E & Tr).
    assert (Hcode : code_of p = 3 \/ code_of p = 8 \/ code_of p = 11) by (destruct Hp as [H|H]; subst p; cbn [code_of]; tauto).
    assert (HC : uint (st1 mcause) = code_of p).
    { rewrite C1. destruct Hp as [H|H]; subst p; (apply trap_mcause_val; [vm_compute; reflexivity | change (2 ^ 31) with 2147483648; cbn [code_of]; lia]). }
    exists st1, s'. refine (conj _ (conj _ (conj _ _))).
    - exact (run_execute_ECALL st p Hp Hcp).
    - exact R1.
    - exact E.
    - exact (trap_core st st1 s s' p (code_of p) Hrel Hcsr Hmst Hmtv Hp Hcp Hmd Hcode Tr M1 HC V1 E1 P1 T1 (fun r a b c d e f g h _ => F1 r a b c d e f g h)).
  Qed.

  Theorem equiv_EBREAK (st: sstate) (s: MPrivMachine) (p: Privilege) :
    rel st s -> csr_rel csr_tblA st (mpcsrs s) -> mst_rel st (mpcsrs s) -> mtv_rel st (mpcsrs s) ->
    (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    exists st1 s', run (execute_EBREAK tt) st = Some (Trap (p, ctx_ebreak (st PC), st PC), st)
      /\ run (handle_exception (ctx_ebreak (st PC))) st = Some (tt, st1)
      /\ exec_free (Execute.execute (CSRInstruction Ebreak)) s = OEarly s'
      /\ let st2 := supd st1 PC (st1 nextPC) in
         rel st2 s' /\ csr_rel csr_tblA st2 (mpcsrs s') /\ mst_rel st2 (mpcsrs s') /\ mtv_rel st2 (mpcsrs s')
         /\ st2 cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine /\ st2 misa = st misa
         /\ tb (st2 mstatus) 39 = false /\ (r_mpp (mpcsrs s') = 0 \/ r_mpp (mpcsrs s') = 3).
  Proof.
    intros Hrel Hcsr Hmst Hmtv Hp Hcp Hmd.
    destruct (hyps_ebreak (st PC)) as (Hgen & Hval & Hgva).
    destruct (run_handle_exception (ctx_ebreak (st PC)) None Hgen Hval Hgva eq_refl eq_refl st p Hp Hcp (mtv_dir st _ Hmtv))
      as (st1 & R1 & M1 & C1 & V1 & E1 & P1 & T1 & F1).
    destruct (exec_Ebreak s) as (s' & E & Tr).
    assert (HC : uint (st1 mcause) = 3).
    { rewrite C1. apply trap_mcause_val; [vm_compute; reflexivity | change (2 ^ 31) with 2147483648; lia]. }
    exists st1, s'. refine (conj _ (conj _ (conj _ _))).
    - exact (run_execute_EBREAK st p Hp Hcp).
    - exact R1.
    - exact E.
    - exact (trap_core st st1 s s' p 3 Hrel Hcsr Hmst Hmtv Hp Hcp Hmd ltac:(tauto) Tr M1 HC V1 E1 P1 T1 (fun r a b c d e f g h _ => F1 r a b c d e f g h)).
  Qed.
End Core.
