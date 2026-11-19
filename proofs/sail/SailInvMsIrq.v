(** * Conservation de [InvM] par la prise d'une interruption

    [InvM_interrupt] : [handle_interrupt i Machine] de Sail (mcause = [2^31 + code], [mtval] = 0, [mepc] = pc) face à
    [irq_final] de la spécification ([mci] = 1, [mcc] = [irq_code], [mepc] = pc aligné, [MPIE] = [MIE], [MIE] = 0,
    [MPP] = mode).  Hypothèses nommées : le choix de l'interruption par la fonction [step] de Sail (absente de la sortie
    Rocq) et l'état [s'] de la spécification. *)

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
  Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailMret Aizelin.Sail.SailMretBits Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrap
  Aizelin.Sail.SailDecode Aizelin.Sail.SailMretSpec Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailTrapEq Aizelin.Sail.SailIllegalSpec
  Aizelin.Sail.SailIllegalEq Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs
  Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailTrapIrq Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailJump Aizelin.Sail.SailDecodeBridge Aizelin.Sail.SailCsrPmp Aizelin.Sail.SailIllegalSail Aizelin.Sail.SailEquivJump Aizelin.Sail.SailCsrInst.
Import Defs.
Local Open Scope Z_scope.

Lemma irq_fields (md: PrivMode) (pcz: Z) (cs: PrivRegs) :
  let r' := irq_final md pcz cs in
  r_mscratch r' = r_mscratch cs /\ r_mepc r' = Z.land pcz (-4) /\ r_mtval r' = 0 /\ r_mtvb r' = r_mtvb cs /\ r_mtvm r' = r_mtvm cs
  /\ r_mcc r' = irq_code cs /\ r_mci r' = 1 /\ r_mie r' = 0 /\ r_mpie r' = r_mie cs /\ r_mpp r' = encodePrivMode md
  /\ r_pmpcfg0 r' = r_pmpcfg0 cs /\ r_pmpaddr0 r' = r_pmpaddr0 cs /\ r_pmpaddr1 r' = r_pmpaddr1 cs /\ r_pmpaddr2 r' = r_pmpaddr2 cs
  /\ r_pmpaddr3 r' = r_pmpaddr3 cs /\ r_mprv r' = r_mprv cs.
Proof. destruct cs. cbv zeta. repeat split; reflexivity. Qed.

Lemma trap_mcause_i_val (w: mword 32) (cause: mword 6) (c: Z) :
  uint (zero_extend' (32 - 1) cause : mword (32 - 1)) = c -> 0 <= c < 2 ^ 31 ->
  uint (trap_mcause_i w cause) = Z.lor (Z.shiftl 1 31) c.
Proof.
  intros Hz Hc. unfold trap_mcause_i.
  apply Z.bits_inj'. intros j Hj.
  rewrite tb_upd_g by lia.
  pose proof (uint_range32 w) as Rw.
  destruct (Z.leb 0 j && Z.leb j (32 - 2))%bool eqn:E.
  - apply andb_prop in E as [E1 E2]. rewrite Z.leb_le in E1, E2.
    assert (Hz2 : @uint (32 - 2 - (0 - 1)) (zero_extend' (32 - 1) cause) = c) by exact Hz.
    rewrite Hz2. rewrite Z.sub_0_r. rewrite Z.lor_spec, tb_shl by lia.
    rewrite (Z.testbit_neg_r 1 (j - 31)) by lia. reflexivity.
  - rewrite tb_upd_g by lia.
    destruct (Z.leb (32 - 1) j && Z.leb j (32 - 1))%bool eqn:E'.
    + apply andb_prop in E' as [E1 E2]. rewrite Z.leb_le in E1, E2. assert (j = 31) by lia. subst j.
      assert (Hu: @uint (32 - 1 - (32 - 1 - 1)) (bool_to_bit true) = 1) by (vm_compute; reflexivity).
      rewrite Hu. rewrite Z.lor_spec, tb_shl by lia.
      rewrite (tb_hi' c 31 31) by lia. cbn. reflexivity.
    + assert (Hj31: 32 <= j).
      { apply andb_false_iff in E. apply andb_false_iff in E'.
        destruct E as [E|E]; destruct E' as [E'|E'];
          repeat match goal with H: Z.leb ?a ?b = false |- _ => apply Z.leb_gt in H end; lia. }
      rewrite (tb_hi' (uint w) 32 j) by lia. rewrite Z.lor_spec, tb_shl by lia.
      rewrite (tb_hi' c 31 j) by lia. rewrite (tb_hi' 1 1 (j - 31)) by (change (2 ^ 1) with 2; lia). reflexivity.
Qed.

Section Irq.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).
  Local Notation spc := (@spc Mem Registers).
  Local Notation snpc := (@snpc Mem Registers).
  Local Notation sregs := (@sregs Mem Registers).

  Definition irq_result (s s': MPrivMachine) : Prop :=
    mpcsrs s' = irq_final (mpmode s) (regToZ_unsigned (spc s)) (mpcsrs s)
    /\ mpmode s' = Spec.Machine.Machine
    /\ spc s' = ZToReg (r_mtvb (mpcsrs s) * 4) /\ snpc s' = Zmod.add (ZToReg (r_mtvb (mpcsrs s) * 4)) 4 /\ sregs s' = sregs s.

  Theorem trap_core_I (st st1: sstate) (s s': MPrivMachine) (p: Privilege) :
    rel st s -> csr_rel csr_tblN st (mpcsrs s) -> mst_rel st (mpcsrs s) -> mtv_rel st (mpcsrs s) ->
    (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    irq_result s s' ->
    st1 mstatus = trap_ms (st mstatus) p -> uint (st1 mcause) = Z.lor (Z.shiftl 1 31) (irq_code (mpcsrs s)) -> 
    st1 mepc = st PC -> st1 cur_privilege = Machine ->
    st1 nextPC = concat_vec (_get_Mtvec_Base (st mtvec)) (('b"00") : mword 2) ->
    frame_trap st st1 ->
    let st2 := supd st1 PC (st1 nextPC) in
    rel st2 s' /\ csr_rel csr_tblN st2 (mpcsrs s') /\ mst_rel st2 (mpcsrs s') /\ mtv_rel st2 (mpcsrs s')
    /\ st2 cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine /\ st2 misa = st misa
    /\ tb (st2 mstatus) 39 = false /\ (r_mpp (mpcsrs s') = 0 \/ r_mpp (mpcsrs s') = 3).
  Proof.
    intros Hrel Hcsr Hmst Hmtv Hp Hcp Hmd Htr M1 C1 E1 P1 T1 F1 st2.
    destruct Htr as (Hcs & Hm' & Hpc' & Hnpc' & Hreg).
    destruct (irq_fields (mpmode s) (regToZ_unsigned (spc s)) (mpcsrs s)) as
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
      + rewrite G7, G6. unfold st2. rewrite supd_other by discriminate. rewrite C1. reflexivity.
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



  Theorem InvM_interrupt (st: sstate) (s s': MPrivMachine) (p: Privilege) (i: InterruptType) :
    InvM st (mpcsrs s) -> rel st s -> (p = Machine \/ p = User) -> st cur_privilege = p -> mpmode s = pmode_of p ->
    uint (zero_extend' (32 - 1) (trapCause_bits (Interrupt i)) : mword (32 - 1)) = irq_code (mpcsrs s) ->
    (irq_code (mpcsrs s) = 3 \/ irq_code (mpcsrs s) = 7) -> irq_result s s' ->
    exists st1, run (handle_interrupt i Machine) st = Some (tt, st1)
      /\ rel (supd st1 PC (st1 nextPC)) s' /\ InvM (supd st1 PC (st1 nextPC)) (mpcsrs s')
      /\ (supd st1 PC (st1 nextPC)) cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine.
  Proof.
    intros Hi Hrel Hp Hcp Hmd Hcode H37 Hirq.
    destruct Hi as (Hinv & Hcl & Mtw). pose proof Hinv as (H1 & H2 & H3 & _).
    destruct (run_handle_interrupt i st p Hp Hcp (mtv_dir st _ H3)) as (st1 & R1 & M1 & C1 & V1 & E1 & P1 & T1 & F1).
    assert (HC : uint (st1 mcause) = Z.lor (Z.shiftl 1 31) (irq_code (mpcsrs s))).
    { rewrite C1. apply trap_mcause_i_val; [exact Hcode | change (2 ^ 31) with 2147483648; lia]. }
    destruct Hirq as (Hcs & Hm' & Hpc' & Hnpc' & Hreg).
    exists st1. refine (conj R1 _).
    pose proof (conj Hcs (conj Hm' (conj Hpc' (conj Hnpc' Hreg)))) as Hirq'.
    destruct (trap_core_I st st1 s s' p Hrel H1 H2 H3 Hp Hcp Hmd Hirq' M1 HC E1 P1 T1
                (fun r a b c d e f g h _ => F1 r a b c d e f g h)) as (Hr & Hcn & Hm & Hmtv & Hpv & Hmd' & Hmi & H39 & Hmpp).
    refine (conj Hr (conj _ (conj Hpv Hm'))).
    refine (conj (conj Hcn (conj Hm (conj Hmtv (conj Hmpp (conj H39 _))))) _).
    - rewrite Hmi. destruct Hinv as (_ & _ & _ & _ & _ & H6). exact H6.
    - destruct (trap_ms_clean (st mstatus) p Hp Hcl) as (C & T).
      assert (Hm2 : (supd st1 PC (st1 nextPC)) mstatus = trap_ms (st mstatus) p)
        by (rewrite (supd_other st1 PC (st1 nextPC) mstatus ltac:(discriminate)); exact M1).
      rewrite Hm2. refine (conj C _). rewrite T, Hcs. exact Mtw.
  Qed.
End Irq.
