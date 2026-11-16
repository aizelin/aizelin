(** * MRET : équivalence Sail / spécification, mode Machine

    [equiv_MRET] : en privilège Machine des deux côtés, [execute_MRET] de Sail et [Mret] de la spécification (riscv-coq,
    patché : [patches/riscv-coq/0006]) conservent [rel2], [csr_rel csr_tblA] et la relation sur les bits de [mstatus]
    que [MRET] lit ou écrit ([mst_rel] : MIE, MPIE, MPP, MPRV).  Le privilège d'arrivée est celui de [MPP] des deux
    côtés (User ou Machine).

    Hypothèses (toutes dites par le théorème) : [rel2], [csr_rel csr_tblA] (pour [mepc]), [mst_rel], [MPP] légal
    (0 ou 3, ce que la spécification impose à l'écriture), bit [MPV] de [mstatus] nul (le cœur n'a pas l'extension H),
    [misa] égal à la constante du cœur, privilège Machine des deux côtés.

    Axiomes : ceux de [SailCsrInst] ([functional_extensionality_dep], [get_16_random_bits] via [execute]). *)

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
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailEquivJump Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrInst.
Import Defs.
Local Open Scope Z_scope.

Definition b2z (b: bool) : Z := if b then 1 else 0.

(** Bits de [mstatus] que [MRET] lit et écrit, face aux champs de la spécification. *)
Definition mst_rel (st: sstate) (cs: PrivRegs) : Prop :=
  b2z (tb (st mstatus) 3) = r_mie cs /\ b2z (tb (st mstatus) 7) = r_mpie cs
  /\ b2z (tb (st mstatus) 11) + 2 * b2z (tb (st mstatus) 12) = r_mpp cs /\ b2z (tb (st mstatus) 17) = r_mprv cs.

Definition frame3 (st st': sstate) : Prop :=
  forall r : register, r <> mstatus -> r <> cur_privilege -> r <> nextPC -> st' r = st r.

Lemma uint_sub1 (w: mword 64) (k: Z) : 0 <= k -> k < 64 -> uint (subrange_vec_dec w k k) = b2z (tb w k).
Proof.
  intros Hk Hk64. rewrite uint_subrange by lia. replace (k - k + 1) with 1 by lia. change (2 ^ 1) with 2.
  set (a := Z.shiftr (uint w) k).
  assert (Ha: Z.testbit a 0 = tb w k) by (unfold a, tb; rewrite Z.shiftr_spec by lia; f_equal; lia).
  rewrite <- Z.bit0_mod. rewrite Ha. unfold b2z. destruct (tb w k); reflexivity.
Qed.

Lemma uint_mpp_val (w: mword 64) : uint (_get_Mstatus_MPP w) = Z.shiftr (uint w) 11 mod 2 ^ 2.
Proof. exact (uint_subrange w 12 11 ltac:(lia) ltac:(lia)). Qed.

Lemma uint_mpp_0 (w: mword 64) : tb w 11 = false -> tb w 12 = false -> uint (_get_Mstatus_MPP w) = 0.
Proof.
  intros H11 H12. rewrite uint_mpp_val.
  apply Z.bits_inj'. intros j Hj. rewrite tb_wrap by lia. rewrite tb_shr_t by lia. rewrite Z.bits_0.
  destruct (Z_lt_dec j 2) as [A|A].
  - simp_cmp. cbn. replace j with (j + 11 - 11) by lia. destruct (Z.eq_dec j 0) as [->|N0]; [exact H11|].
    assert (j = 1) by lia. subst. exact H12.
  - simp_cmp. cbn. reflexivity.
Qed.

Lemma uint_mpp_3 (w: mword 64) : tb w 11 = true -> tb w 12 = true -> uint (_get_Mstatus_MPP w) = 3.
Proof.
  intros H11 H12. rewrite uint_mpp_val.
  apply Z.bits_inj'. intros j Hj. rewrite tb_wrap by lia. rewrite tb_shr_t by lia.
  destruct (Z_lt_dec j 2) as [A|A].
  - simp_cmp. cbn. destruct (Z.eq_dec j 0) as [->|N0]; [exact H11|].
    assert (j = 1) by lia. subst. exact H12.
  - simp_cmp. cbn. symmetry. apply (tb_hi' 3 2 j); lia.
Qed.

Lemma mret_regs_fields (cs: PrivRegs) :
  r_mscratch (mret_regs cs) = r_mscratch cs /\ r_mepc (mret_regs cs) = r_mepc cs /\ r_mtval (mret_regs cs) = r_mtval cs
  /\ r_mcc (mret_regs cs) = r_mcc cs /\ r_mci (mret_regs cs) = r_mci cs /\ r_pmpcfg0 (mret_regs cs) = r_pmpcfg0 cs
  /\ r_pmpaddr0 (mret_regs cs) = r_pmpaddr0 cs /\ r_pmpaddr1 (mret_regs cs) = r_pmpaddr1 cs
  /\ r_pmpaddr2 (mret_regs cs) = r_pmpaddr2 cs /\ r_pmpaddr3 (mret_regs cs) = r_pmpaddr3 cs.
Proof.
  unfold mret_regs. destruct (Z.eqb (r_mpp cs) 3); cbv [set_mie set_mpie set_mpp set_mprv]; cbn; repeat split; reflexivity.
Qed.

Lemma csr_rel_mret (st st': sstate) (cs: PrivRegs) : frame3 st st' -> csr_rel csr_tblA st cs -> csr_rel csr_tblA st' (mret_regs cs).
Proof.
  intros Hf H e He. pose proof (H e He) as Hh.
  destruct (mret_regs_fields cs) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10).
  cbn [csr_tblA In] in He.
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

  Lemma xreg_ne_mstatus i : R_bitvector_32 (xreg i) <> R_bitvector_64 mstatus. Proof. discriminate. Qed.

  Lemma rel2_mret (st st': sstate) (s s': MPrivMachine) : rel2 st s -> frame3 st st' -> sregs s' = sregs s -> spc s' = spc s ->
    st' nextPC = to_mw (snpc s') -> rel2 st' s'.
  Proof.
    intros [[Hr Hpc] _] Hf R P Hn. split; [split|exact Hn].
    - intros i Hi. rewrite Hf; try discriminate.
      + rewrite Hr by exact Hi. unfold sgetr. rewrite R. reflexivity.
      + apply xreg_ne_nextPC. exact Hi.
    - rewrite Hf by discriminate. rewrite Hpc, P. reflexivity.
  Qed.

  Lemma mepc_next (st: sstate) (cs: PrivRegs) : csr_rel csr_tblA st cs ->
    apc (st mepc) = to_mw (ZToReg (r_mepc cs)).
  Proof.
    intros H. pose proof (H e_mepc ltac:(in_list)) as Hm. change (uint (apc (st mepc)) = r_mepc cs) in Hm.
    apply mw_ext. rewrite uint_to_mw, Hm.
    pose proof (uint_range32 (apc (st mepc))) as B. rewrite Hm in B.
    change (ZToReg (r_mepc cs)) with (Zmod.of_Z (2 ^ 32) (r_mepc cs)).
    rewrite Zmod.unsigned_of_Z. rewrite Z.mod_small; [reflexivity | lia].
  Qed.

  Lemma mpv_zero (w: mword 64) : tb w 39 = false -> uint (_get_Mstatus_MPV w) = 0.
  Proof.
    intros H. assert (E: uint (_get_Mstatus_MPV w) = b2z (tb w 39)) by (exact (uint_sub1 w 39 ltac:(lia) ltac:(lia))).
    rewrite E, H. reflexivity.
  Qed.

  Theorem equiv_MRET (st: sstate) (s: MPrivMachine) :
    rel2 st s -> csr_rel csr_tblA st (mpcsrs s) -> mst_rel st (mpcsrs s) ->
    (r_mpp (mpcsrs s) = 0 \/ r_mpp (mpcsrs s) = 3) -> tb (st mstatus) 39 = false ->
    st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine -> st misa = misa_coeur ->
    exists st' s', run (execute_MRET tt) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction Mret)) s = ONormal tt s'
      /\ rel2 st' s' /\ csr_rel csr_tblA st' (mpcsrs s') /\ mst_rel st' (mpcsrs s')
      /\ ((st' cur_privilege = Machine /\ mpmode s' = Spec.Machine.Machine)
          \/ (st' cur_privilege = User /\ mpmode s' = Spec.Machine.User))
      /\ st' misa = st misa /\ tb (st' mstatus) 39 = false /\ (r_mpp (mpcsrs s') = 0 \/ r_mpp (mpcsrs s') = 3).
  Proof.
    intros Hrel Hcsr Hmst Hmpp Hmpv Hp Hmode Hm.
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
      assert (Hnx : st' nextPC = to_mw (snpc s')) by (rewrite Hnpc, N; exact (mepc_next st _ Hcsr)).
      assert (Hf3 : frame3 st st') by exact Hfr.
      refine (conj (rel2_mret st st' s s' Hrel Hf3 Rg P Hnx) _).
      repeat split.
      + rewrite Cs. exact (csr_rel_mret st st' _ Hf3 Hcsr).
      + rewrite Cs, Hms. rewrite T3. cbv [mret_regs]. rewrite Ep. cbn. exact M7.
      + rewrite Cs, Hms. rewrite T7. cbv [mret_regs]. rewrite Ep. cbn. reflexivity.
      + rewrite Cs, Hms. rewrite T11, T12. cbv [mret_regs]. rewrite Ep. cbn. reflexivity.
      + rewrite Cs, Hms. rewrite T17. cbv [mret_regs]. rewrite Ep. cbn. reflexivity.
      + right. split; [exact Hpriv|]. rewrite Md, Ep. vm_compute. reflexivity.
      + rewrite Hfr by discriminate. reflexivity.
      + rewrite Hms. exact T39.
      + rewrite Cs. left. cbv [mret_regs]. rewrite Ep. cbn. reflexivity.
    - destruct (run_MRET_M st Hp Hm (uint_mpp_3 _ B11 B12)) as (st' & R & Hms & Hpriv & Hnpc & Hfr).
      destruct (ms_M_bits (st mstatus)) as (T3 & T7 & T11 & T12 & T17 & T39 & Tother).
      exists st', s'. split; [exact R|]. split; [exact E|].
      assert (Hnx : st' nextPC = to_mw (snpc s')) by (rewrite Hnpc, N; exact (mepc_next st _ Hcsr)).
      assert (Hf3 : frame3 st st') by exact Hfr.
      refine (conj (rel2_mret st st' s s' Hrel Hf3 Rg P Hnx) _).
      repeat split.
      + rewrite Cs. exact (csr_rel_mret st st' _ Hf3 Hcsr).
      + rewrite Cs, Hms. rewrite T3. cbv [mret_regs]. rewrite Ep. cbn. exact M7.
      + rewrite Cs, Hms. rewrite T7. cbv [mret_regs]. rewrite Ep. cbn. reflexivity.
      + rewrite Cs, Hms. rewrite T11, T12. cbv [mret_regs]. rewrite Ep. cbn. reflexivity.
      + rewrite Cs, Hms. rewrite T17. cbv [mret_regs]. rewrite Ep. cbn. exact M17.
      + left. split; [exact Hpriv|]. rewrite Md, Ep. vm_compute. reflexivity.
      + rewrite Hfr by discriminate. reflexivity.
      + rewrite Hms. exact T39.
      + rewrite Cs. left. cbv [mret_regs]. rewrite Ep. cbn. reflexivity.
  Qed.
End Eq.
