
Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List Bool.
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
  Aizelin.Sail.SailBytes Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailDecode Aizelin.Sail.SailMret
  Aizelin.Sail.SailMretBits Aizelin.Sail.SailMretSpec
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailEquivJump Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrInst Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrapEq Aizelin.Sail.SailIllegalEq Aizelin.Sail.SailInv.
Import Defs.
Local Open Scope Z_scope.

Lemma mret_mtvb (cs: PrivRegs) : r_mtvb (mret_regs cs) = r_mtvb cs.
Proof. unfold mret_regs. destruct (Z.eqb (r_mpp cs) 3); cbv [set_mie set_mpie set_mpp set_mprv]; cbn; reflexivity. Qed.

Lemma csr_rel_mret_N (st st': sstate) (cs: PrivRegs) : frame3 st st' -> csr_rel csr_tblN st cs -> csr_rel csr_tblN st' (mret_regs cs).
Proof.
  intros Hf H e He. pose proof (H e He) as Hh.
  destruct (mret_regs_fields cs) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10).
  cbn [csr_tblN In] in He.
  repeat (destruct He as [<-|He]);
    first [ contradiction
          | (cbn -[apc mret_regs] in Hh |- *; repeat (rewrite Hf by discriminate);
             repeat (first [rewrite F1 | rewrite F2 | rewrite F3 | rewrite F4 | rewrite F5 | rewrite F6 | rewrite F7 | rewrite F8 | rewrite F9 | rewrite F10]);
             exact Hh) ].
Qed.

Section Eq.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation sregs := (@sregs Mem Registers).
  Local Notation spc := (@spc Mem Registers).
  Local Notation snpc := (@snpc Mem Registers).
  Local Notation sgetr := (@sgetr Mem Registers).
  Local Notation rel := (@rel Mem Registers).
  Local Notation rel2 := (@rel2 Mem Registers).

  Lemma mepc_next_N (st: sstate) (cs: PrivRegs) : csr_rel csr_tblN st cs ->
    apc (st mepc) = to_mw (ZToReg (r_mepc cs)).
  Proof.
    intros H. pose proof (H e_mepc ltac:(in_list)) as Hm. change (uint (apc (st mepc)) = r_mepc cs) in Hm.
    apply mw_ext. rewrite uint_to_mw, Hm.
    pose proof (uint_range32 (apc (st mepc))) as B. rewrite Hm in B.
    change (ZToReg (r_mepc cs)) with (Zmod.of_Z (2 ^ 32) (r_mepc cs)).
    rewrite Zmod.unsigned_of_Z. rewrite Z.mod_small; [reflexivity | lia].
  Qed.

  Theorem equiv_MRET_N (st: sstate) (s: MPrivMachine) :
    rel2 st s -> csr_rel csr_tblN st (mpcsrs s) -> mst_rel st (mpcsrs s) -> mtv_rel st (mpcsrs s) ->
    (r_mpp (mpcsrs s) = 0 \/ r_mpp (mpcsrs s) = 3) -> tb (st mstatus) 39 = false ->
    st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine -> st misa = misa_coeur ->
    exists st' s', run (execute_MRET tt) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction Mret)) s = ONormal tt s'
      /\ rel2 st' s' /\ csr_rel csr_tblN st' (mpcsrs s') /\ mst_rel st' (mpcsrs s')
      /\ ((st' cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine)
          \/ (st' cur_privilege = User /\ mpmode s' = Spec.Machine.User))
      /\ st' misa = st misa /\ tb (st' mstatus) 39 = false /\ (r_mpp (mpcsrs s') = 0 \/ r_mpp (mpcsrs s') = 3) /\ mtv_rel st' (mpcsrs s').
  Proof.
    intros Hrel Hcsr Hmst Hmtv Hmpp Hmpv Hp Hmode Hm.
    destruct (exec_Mret s Hmode) as (s' & E & Cs & Md & P & N & Rg).
    destruct Hmst as (M3 & M7 & Mpp & M17).
    assert (Hcase: (tb (st mstatus) 11 = false /\ tb (st mstatus) 12 = false /\ r_mpp (mpcsrs s) = 0)
                   \/ (tb (st mstatus) 11 = true /\ tb (st mstatus) 12 = true /\ r_mpp (mpcsrs s) = 3)).
    { destruct (tb (st mstatus) 11) eqn:B11, (tb (st mstatus) 12) eqn:B12; cbn [b2z] in Mpp;
        first [ left; repeat split; lia | right; repeat split; lia | exfalso; lia ]. }
    destruct Hcase as [(B11 & B12 & Ep) | (B11 & B12 & Ep)].
    - destruct (run_MRET_U st Hp Hm (uint_mpp_0 _ B11 B12) (mpv_zero _ Hmpv)) as (st' & R & Hms & Hpriv & Hnpc & Hfr).
      destruct (ms_U_bits (st mstatus)) as (T3 & T7 & T11 & T12 & T17 & T39 & Tother).
      exists st', s'. split; [exact R|]. split; [exact E|].
      assert (Hnx : st' nextPC = to_mw (snpc s')) by (rewrite Hnpc, N; exact (mepc_next_N st _ Hcsr)).
      assert (Hf3 : frame3 st st') by exact Hfr.
      refine (conj (rel2_mret st st' s s' Hrel Hf3 Rg P Hnx) _).
      repeat split.
      + rewrite Cs. exact (csr_rel_mret_N st st' _ Hf3 Hcsr).
      + rewrite Cs, Hms. rewrite T3. cbv [mret_regs]. rewrite Ep. cbn. exact M7.
      + rewrite Cs, Hms. rewrite T7. cbv [mret_regs]. rewrite Ep. cbn. reflexivity.
      + rewrite Cs, Hms. rewrite T11, T12. cbv [mret_regs]. rewrite Ep. cbn. reflexivity.
      + rewrite Cs, Hms. rewrite T17. cbv [mret_regs]. rewrite Ep. cbn. reflexivity.
      + right. split; [exact Hpriv|]. rewrite Md, Ep. vm_compute. reflexivity.
      + rewrite Hfr by discriminate. reflexivity.
      + rewrite Hms. exact T39.
      + rewrite Cs. left. cbv [mret_regs]. rewrite Ep. cbn. reflexivity.
      + rewrite Cs, mret_mtvb. rewrite (Hfr (R_bitvector_32 mtvec)) by discriminate. exact (proj1 Hmtv).
      + rewrite Cs, mret_mtvb. exact (proj1 (proj2 Hmtv)).
      + rewrite Cs, mret_mtvb. exact (proj2 (proj2 Hmtv)).
    - destruct (run_MRET_M st Hp Hm (uint_mpp_3 _ B11 B12)) as (st' & R & Hms & Hpriv & Hnpc & Hfr).
      destruct (ms_M_bits (st mstatus)) as (T3 & T7 & T11 & T12 & T17 & T39 & Tother).
      exists st', s'. split; [exact R|]. split; [exact E|].
      assert (Hnx : st' nextPC = to_mw (snpc s')) by (rewrite Hnpc, N; exact (mepc_next_N st _ Hcsr)).
      assert (Hf3 : frame3 st st') by exact Hfr.
      refine (conj (rel2_mret st st' s s' Hrel Hf3 Rg P Hnx) _).
      repeat split.
      + rewrite Cs. exact (csr_rel_mret_N st st' _ Hf3 Hcsr).
      + rewrite Cs, Hms. rewrite T3. cbv [mret_regs]. rewrite Ep. cbn. exact M7.
      + rewrite Cs, Hms. rewrite T7. cbv [mret_regs]. rewrite Ep. cbn. reflexivity.
      + rewrite Cs, Hms. rewrite T11, T12. cbv [mret_regs]. rewrite Ep. cbn. reflexivity.
      + rewrite Cs, Hms. rewrite T17. cbv [mret_regs]. rewrite Ep. cbn. exact M17.
      + left. split; [exact Hpriv|]. rewrite Md, Ep. vm_compute. reflexivity.
      + rewrite Hfr by discriminate. reflexivity.
      + rewrite Hms. exact T39.
      + rewrite Cs. left. cbv [mret_regs]. rewrite Ep. cbn. reflexivity.
      + rewrite Cs, mret_mtvb. rewrite (Hfr (R_bitvector_32 mtvec)) by discriminate. exact (proj1 Hmtv).
      + rewrite Cs, mret_mtvb. exact (proj1 (proj2 Hmtv)).
      + rewrite Cs, mret_mtvb. exact (proj2 (proj2 Hmtv)).
  Qed.


  Theorem Inv_MRET (st: sstate) (s: MPrivMachine) :
    Inv st (mpcsrs s) -> rel2 st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_MRET tt) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction Mret)) s = ONormal tt s'
      /\ rel2 st' s' /\ Inv st' (mpcsrs s')
      /\ ((st' cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine)
          \/ (st' cur_privilege = User /\ mpmode s' = Spec.Machine.User)).
  Proof.
    intros (H1 & H2 & H3 & H4 & H5 & H6) Hrel Hp Hmd.
    destruct (equiv_MRET_N st s Hrel H1 H2 H3 H4 H5 Hp Hmd H6) as (st' & s' & R & E & Hr & Hc & Hm & Hpm & Hmi & H39 & Hmpp & Ht).
    exists st', s'. refine (conj R (conj E (conj Hr (conj _ Hpm)))).
    refine (conj Hc (conj Hm (conj Ht (conj Hmpp (conj H39 _))))). rewrite Hmi. exact H6.
  Qed.
End Eq.
