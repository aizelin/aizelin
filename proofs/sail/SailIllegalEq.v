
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
  Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailDecodeBridge Aizelin.Sail.SailTrapEq Aizelin.Sail.SailCsrPmp Aizelin.Sail.SailIllegalSail Aizelin.Sail.SailIllegalSpec
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailEquivJump Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrInst.
Import Defs.
Local Open Scope Z_scope.

Definition csr_tblN : list csr_entry :=
  e_mscratch :: e_mepc :: e_mcause ::
  e_pcfg 0 :: e_pcfg 1 :: e_pcfg 2 :: e_pcfg 3 :: e_paddr 0 :: e_paddr 1 :: e_paddr 2 :: e_paddr 3 :: e_plegal :: e_pl4 :: e_prange :: nil.

Lemma csr_rel_N_of_A st cs : csr_rel csr_tblA st cs -> csr_rel csr_tblN st cs.
Proof.
  intros H e He. apply H. cbn [csr_tblN In] in He. cbn [csr_tblA In].
  repeat (destruct He as [<-|He]); try contradiction; tauto.
Qed.

Lemma csr_rel_trap_N (st st2: sstate) (cs cs': PrivRegs) : frame_trap st st2 -> csr_rel csr_tblN st cs ->
  r_mscratch cs' = r_mscratch cs -> r_pmpcfg0 cs' = r_pmpcfg0 cs -> r_pmpaddr0 cs' = r_pmpaddr0 cs -> r_pmpaddr1 cs' = r_pmpaddr1 cs
  -> r_pmpaddr2 cs' = r_pmpaddr2 cs -> r_pmpaddr3 cs' = r_pmpaddr3 cs ->
  uint (apc (st2 mepc)) = r_mepc cs' ->
  uint (st2 mcause) = Z.lor (Z.shiftl (r_mci cs') 31) (r_mcc cs') ->
  csr_rel csr_tblN st2 cs'.
Proof.
  intros Hf H F1 F2 F3 F4 F5 F6 Ve Vc e He. pose proof (H e He) as Hh.
  cbn [csr_tblN In] in He.
  repeat (destruct He as [<-|He]); try contradiction;
    first [ exact Ve | exact Vc
          | (cbn -[apc] in Hh |- *; repeat (rewrite Hf by discriminate);
             repeat (first [rewrite F1 | rewrite F2 | rewrite F3 | rewrite F4 | rewrite F5 | rewrite F6]); exact Hh) ].
Qed.

Section CoreN.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation sregs := (@sregs Mem Registers).
  Local Notation spc := (@spc Mem Registers).
  Local Notation snpc := (@snpc Mem Registers).
  Local Notation sgetr := (@sgetr Mem Registers).
  Local Notation rel := (@rel Mem Registers).

  Theorem trap_core_N (st st1: sstate) (s s': MPrivMachine) (p: Privilege) (code: Z) :
    rel st s -> csr_rel csr_tblN st (mpcsrs s) -> mst_rel st (mpcsrs s) -> mtv_rel st (mpcsrs s) ->
    (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    (code = 2 \/ code = 3 \/ code = 8 \/ code = 11) -> trap_result s s' code ->
    st1 mstatus = trap_ms (st mstatus) p -> uint (st1 mcause) = code -> 
    st1 mepc = st PC -> st1 cur_privilege = Machine ->
    st1 nextPC = concat_vec (_get_Mtvec_Base (st mtvec)) (('b"00") : mword 2) ->
    frame_trap st st1 ->
    let st2 := supd st1 PC (st1 nextPC) in
    rel st2 s' /\ csr_rel csr_tblN st2 (mpcsrs s') /\ mst_rel st2 (mpcsrs s') /\ mtv_rel st2 (mpcsrs s')
    /\ st2 cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine /\ st2 misa = st misa
    /\ tb (st2 mstatus) 39 = false /\ (r_mpp (mpcsrs s') = 0 \/ r_mpp (mpcsrs s') = 3).
  Proof.
    intros Hrel Hcsr Hmst Hmtv Hp Hcp Hmd Hcode Htr M1 C1 E1 P1 T1 F1 st2.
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
      refine (csr_rel_trap_N st st2 (mpcsrs s) (mpcsrs s') Hf2 Hcsr G1 G11 G12 G13 G14 G15 _ _).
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

End CoreN.

Definition ctx_illegal (w: mword 32) : ExceptionContext :=
  {| ExceptionContext_trap := E_Illegal_Instr tt;
     ExceptionContext_excinfo_is_gva := false;
     ExceptionContext_excinfo := w;
     ExceptionContext_excinfo2 := None;
     ExceptionContext_excinst := None;
     ExceptionContext_excinst_offset := zeros' 5;
     ExceptionContext_ext := None |}.

Lemma hyps_illegal w : generate_trap_event (Exception (ctx_illegal w)) = returnM tt
  /\ xtval_exception_value (ExceptionContext_trap (ctx_illegal w)) (ExceptionContext_excinfo (ctx_illegal w)) = Some w
  /\ xtval_is_gva (ctx_illegal w) = false.
Proof. repeat split; reflexivity. Qed.

Lemma csrAccess_bitSlice (csr: mword 12) (c: Z) : uint csr = c -> uint (csrAccess csr) = bitSlice c 10 12.
Proof.
  intros H. rewrite bitSlice_alt by lia.
  assert (E: uint (csrAccess csr) = Z.shiftr (uint csr) 10 mod 2 ^ (11 - 10 + 1)) by exact (uint_subrange csr 11 10 ltac:(lia) ltac:(lia)).
  rewrite E, H, Z.shiftr_div_pow2 by lia. reflexivity.
Qed.

Section Illegal.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation sregs := (@sregs Mem Registers).
  Local Notation spc := (@spc Mem Registers).
  Local Notation snpc := (@snpc Mem Registers).
  Local Notation rel := (@rel Mem Registers).

  (** L'entrée en trap d'une instruction illégale (contexte de [step], absent de la sortie Rocq, supposé : excinfo = le mot). *)
  Theorem equiv_illegal_trap (st: sstate) (s s': MPrivMachine) (w: mword 32) :
    rel st s -> csr_rel csr_tblN st (mpcsrs s) -> mst_rel st (mpcsrs s) -> mtv_rel st (mpcsrs s) ->
    st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine -> trap_result s s' 2 ->
    exists st1, run (handle_exception (ctx_illegal w)) st = Some (tt, st1) /\ st1 mtval = w
      /\ let st2 := supd st1 PC (st1 nextPC) in
         rel st2 s' /\ csr_rel csr_tblN st2 (mpcsrs s') /\ mst_rel st2 (mpcsrs s') /\ mtv_rel st2 (mpcsrs s')
         /\ st2 cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine /\ st2 misa = st misa
         /\ tb (st2 mstatus) 39 = false /\ (r_mpp (mpcsrs s') = 0 \/ r_mpp (mpcsrs s') = 3).
  Proof.
    intros Hrel Hcsr Hmst Hmtv Hcp Hmd Tr.
    destruct (hyps_illegal w) as (Hgen & Hval & Hgva).
    destruct (run_handle_exception (ctx_illegal w) (Some w) Hgen Hval Hgva eq_refl eq_refl st Machine (or_introl eq_refl) Hcp (mtv_dir st _ Hmtv))
      as (st1 & R1 & M1 & C1 & V1 & E1 & P1 & T1 & F1).
    assert (HC : uint (st1 mcause) = 2).
    { rewrite C1. apply trap_mcause_val; [vm_compute; reflexivity | change (2 ^ 31) with 2147483648; lia]. }
    exists st1. refine (conj R1 (conj V1 _)).
    exact (trap_core_N st st1 s s' Machine 2 Hrel Hcsr Hmst Hmtv (or_introl eq_refl) Hcp Hmd ltac:(tauto) Tr M1 HC E1 P1 T1
             (fun r a b c d e f g h _ => F1 r a b c d e f g h)).
  Qed.

  Theorem equiv_CSRRW_ro (st: sstate) (s: MPrivMachine) (csr: mword 12) (c: Z) (rs1 rd: regidx) (w: mword 32) :
    uint csr = c -> uint (csrAccess csr) = 3 ->
    rel st s -> csr_rel csr_tblN st (mpcsrs s) -> mst_rel st (mpcsrs s) -> mtv_rel st (mpcsrs s) ->
    st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st1 s', run (execute_CSRReg csr rs1 rd CSRRW) st = Some (Illegal_Instruction tt, st)
      /\ run (handle_exception (ctx_illegal w)) st = Some (tt, st1) /\ st1 mtval = w
      /\ exec_free (Execute.execute (CSRInstruction (Csrrw (ridx rd) (ridx rs1) c))) s = OEarly s'
      /\ let st2 := supd st1 PC (st1 nextPC) in
         rel st2 s' /\ csr_rel csr_tblN st2 (mpcsrs s') /\ mst_rel st2 (mpcsrs s') /\ mtv_rel st2 (mpcsrs s')
         /\ st2 cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine /\ st2 misa = st misa
         /\ tb (st2 mstatus) 39 = false /\ (r_mpp (mpcsrs s') = 0 \/ r_mpp (mpcsrs s') = 3).
  Proof.
    intros Hc Hacc Hrel Hcsr Hmst Hmtv Hcp Hmd.
    assert (Hbs : bitSlice c 10 12 = 3) by (rewrite <- (csrAccess_bitSlice csr c Hc); exact Hacc).
    destruct (exec_Csrrw_ro (ridx rd) (ridx rs1) c s Hbs) as (s' & E & Tr).
    destruct (equiv_illegal_trap st s s' w Hrel Hcsr Hmst Hmtv Hcp Hmd Tr) as (st1 & R1 & V1 & Post).
    exists st1, s'. refine (conj _ (conj R1 (conj V1 (conj E Post)))).
    apply run_execute_CSRReg_ro; try assumption.
    destruct (generic_eq rd zreg); cbn [csr_access_type]; [left | right]; reflexivity.
  Qed.
End Illegal.
