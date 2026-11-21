(** * Témoin d'état du chargement en mode Machine : toutes les hypothèses de [InvM_decexec_LW_M] vraies ensemble

    [st_m] : l'état du reset de [SailResetWit] ([st_reset], privilège Machine, PMP éteinte : [pmp_hi_off], [InvM st_reset cs_reset]) avec la région PMA [ram_region] et [x1] = 0x4000.
    [s_memM n] : la machine de la spécification [s_mem n] de [SailDecExecWit2] ([x1] = 0x4000, [pc] = 0, mémoire de [n] octets nuls à 0x4000) avec [cs_reset] et le mode Machine.
    Avec la mémoire de Sail [mem0] (octets nuls) : [InvM], [rel], [mrel], privilège Machine, [MPRV] = 0, alignement, région PMA qui apparie (lisible), [is_aligned_paddr],
    [htif_tohost_base = None], [pmp_hi_off], [pmp_gate] (vrai : aucune entrée PMP, mode Machine) et [load_Z] réussi.  [wit_decexec_LW_M] instancie [InvM_decexec_LW_M] sur [lw x0, 0(x1)] ([0x0000A003]).

    Seul le chargement [LW] est instancié en mode Machine ; les autres accès (LB, LH, LBU, LHU, SW, SB, SH) se déduisent de la même construction (mécaniques, non faits).

    Axiomes : ceux de [SailDecExecD], [SailResetWit] et [SailDecExecWit2]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Map.OfListWord coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Spec.Decode riscv.Spec.Execute.
Require Import riscv.Spec.Machine.
Require processor.PmpSpec.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailExec
  Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailRegs
  Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailHiOff
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailReset Aizelin.Sail.SailResetWit
  Aizelin.Sail.SailDecExecD Aizelin.Sail.SailDecExecWit2.
Import Defs.
Local Open Scope Z_scope.

Definition st_m0 : sstate := supd st_reset pma_regions (ram_region :: nil).
Definition st_m : sstate := sset st_m0 1 (to_mw (ZToReg 16384 : W)).

Lemma st_m0_other (r: register) : r <> pma_regions -> st_m0 r = st_reset r.
Proof. intros H. unfold st_m0. apply supd_other. exact (not_eq_sym H). Qed.

Lemma st_m_other (r: register) : r <> xreg 1 -> st_m r = st_m0 r.
Proof. intros H. unfold st_m, sset. cbn. apply supd_other. exact (not_eq_sym H). Qed.

Lemma st_m_prot : prot_same st_reset st_m.
Proof.
  intros r Hr. unfold st_m. rewrite (prot_same_sset st_m0 1 _ r Hr). unfold st_m0. apply supd_other.
  intros E. subst r. unfold prot in Hr. repeat (destruct Hr as [Hr|Hr]); discriminate.
Qed.

Lemma st_m_InvM : InvM st_m cs_reset.
Proof. exact (invM_noncsr st_reset st_m cs_reset st_m_prot reset_InvM). Qed.

Lemma m_hi_off : pmp_hi_off st_m.
Proof. exact (hi_off_prot_same st_reset st_m st_m_prot reset_hi_off). Qed.

Lemma m_priv : st_m cur_privilege = Machine.
Proof.
  rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. exact (proj1 (proj2 st_reset_hyps)).
Qed.

Lemma m_mprv : eq_vec (_get_Mstatus_MPRV (st_m mstatus)) (('b"1") : mword 1) = false.
Proof.
  rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. to_st0. vm_compute. reflexivity.
Qed.

Lemma m_htif : st_m htif_tohost_base = None.
Proof.
  rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. exact (proj1 (proj2 (proj2 st_reset_hyps))).
Qed.

Lemma m_regions : st_m pma_regions = ram_region :: nil.
Proof.
  rewrite st_m_other by discriminate. unfold st_m0. apply supd_same.
Qed.

Section WitM.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition s_memM (n: nat) : MPrivMachine := mkMPrivMachine (mpbase (s_mem n)) cs_reset Spec.Machine.Machine.

  Lemma s_memM_mem (n: nat) : getMem (MetricRiscvMachine.getMachine (mpbase (s_memM n))) = m_n n.
  Proof. reflexivity. Qed.

  Lemma rel_witM (n: nat) : rel st_m (s_memM n).
  Proof.
    split.
    - intros i Hi. apply mw_ext_gen. rewrite uint_to_mw.
      destruct (Z.eq_dec i 1) as [->|Hne].
      + change (sgetr (s_memM n) 1) with (sgetr (s_mem n) 1). rewrite sgetr_1. unfold st_m, sset. cbn. rewrite supd_same. rewrite uint_to_mw. reflexivity.
      + change (sgetr (s_memM n) i) with (sgetr (s_mem n) i). rewrite (sgetr_other n i Hi Hne).
        assert (H: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16
          \/ i = 17 \/ i = 18 \/ i = 19 \/ i = 20 \/ i = 21 \/ i = 22 \/ i = 23 \/ i = 24 \/ i = 25 \/ i = 26 \/ i = 27 \/ i = 28 \/ i = 29 \/ i = 30 \/ i = 31) by lia.
        repeat (destruct H as [->|H]).
        all: try subst i.
        all: try (exfalso; apply Hne; reflexivity).
        all: (rewrite st_m_other;
              [ rewrite st_m0_other by discriminate; rewrite st0_x_zero; [vm_compute; reflexivity | lia]
              | intro E; cbv [xreg] in E; cbn in E; first [discriminate E | congruence | (injection E as E1; discriminate E1)] ]).
    - apply mw_ext_gen. rewrite uint_to_mw. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. to_st0.
      unfold spc, s_memM, s_mem. cbn [mpbase MetricRiscvMachine.getMachine RiscvMachine.getPc]. vm_compute. reflexivity.
  Qed.

  Lemma addr_eq_LWM : (sgetr (s_memM 4) (ridx (Regidx (subrange_vec_dec (Ox"0000A003" : mword 32) 19 15))) + Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec (Ox"0000A003" : mword 32) 31 20)))%Zmod = a_wit.
  Proof. exact addr_eq_LW. Qed.

  Lemma va_eq_LWM : add_vec (sget st_m (ridx (Regidx (subrange_vec_dec (Ox"0000A003" : mword 32) 19 15)))) (sign_extend' 32 (subrange_vec_dec (Ox"0000A003" : mword 32) 31 20)) = (to_bits 32 16384 : mword 32).
  Proof.
    assert (E1: ridx (Regidx (subrange_vec_dec (Ox"0000A003" : mword 32) 19 15)) = 1) by (vm_compute; reflexivity).
    rewrite E1. unfold sget. cbn [Z.eqb]. unfold st_m, sset. cbn. rewrite supd_same.
    apply mw_ext_gen. vm_compute. reflexivity.
  Qed.

  Lemma wit_decexec_LW_M :
    exists st' s', runm (encdec_backwards (Ox"0000A003" : mword 32) >>= fun i => execute i) (st_m, mem0) = Some (RETIRE_SUCCESS, (st', mem0))
      /\ exec_free (Execute.execute (decode RV32IM (uint (Ox"0000A003" : mword 32)))) (s_memM 4) = ONormal tt s'
      /\ rel st' s' /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase (s_memM 4))) /\ InvM st' (mpcsrs s').
  Proof.
    pose proof (InvM_decexec_LW_M (Ox"0000A003" : mword 32) st_m mem0 (s_memM 4) ram_region 0) as H. cbv zeta in H.
    refine (H _ (rel_witM 4) _ _ _ _ _ _ _ _ _ _ _ _).
    - unfold known. vm_compute. reflexivity.
    - rewrite s_memM_mem. exact (mrel0 4).
    - exact m_priv.
    - exact m_mprv.
    - rewrite va_eq_LWM. vm_compute. reflexivity.
    - exact m_hi_off.
    - rewrite va_eq_LWM. rewrite m_regions. vm_compute. reflexivity.
    - reflexivity.
    - rewrite va_eq_LWM. vm_compute. reflexivity.
    - exact m_htif.
    - rewrite addr_eq_LWM. change (mpcsrs (s_memM 4)) with cs_reset. change (mpmode (s_memM 4)) with Spec.Machine.Machine. unfold a_wit. vm_compute. reflexivity.
    - rewrite s_memM_mem, addr_eq_LWM. exact (load0 4 ltac:(lia)).
    - change (mpcsrs (s_memM 4)) with cs_reset. exact st_m_InvM.
  Qed.
End WitM.
