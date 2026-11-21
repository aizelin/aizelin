(** * Témoin du lien de fetch en mode Machine, à l'adresse de reset

    [fetch_wit_M] instancie [SailFetchLinkM.fetch_link_M] à l'état du reset ([st_m] de [SailDecExecWitM] : mode Machine, PMP éteinte, région PMA [ram_region] exécutable, [pc] = 0) avec la mémoire de
    Sail [mem0] (octets nuls) et une machine de la spécification [s_F] : mêmes registres et même [pc] (0) que [s_memM], [mpcsrs] = [cs_reset], mode Machine, quatre octets nuls à l'adresse 0 et
    les adresses 0 à 3 exécutables.  Toutes les hypothèses du lien sont vraies ensemble (le théorème n'est donc pas vide) ; le mot lu des deux côtés est 0.

    Le mode User n'a pas de témoin de fetch (lacune nommée) : [fetch_link_U] n'est pas instancié.

    Axiomes : ceux de [SailFetchLinkM], [SailDecExecWitM]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Map.OfListWord coqutil.Word.Bitwidth coqutil.Word.Bitwidth32 coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Spec.Decode riscv.Spec.Execute.
Require Import riscv.Spec.Machine riscv.Spec.Primitives.
Require processor.PmpSpec.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailExec
  Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailRegs
  Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailHiOff
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailReset Aizelin.Sail.SailResetWit
  Aizelin.Sail.SailDecExecD Aizelin.Sail.SailDecExecWit2 Aizelin.Sail.SailDecExecWitM
  Aizelin.Sail.SailFetchOkM Aizelin.Sail.SailFetchLink Aizelin.Sail.SailFetchLinkM.
Import Defs.
Local Open Scope Z_scope.

Section WitF.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Definition m_F : Mem := map.of_list_word_at (ZToReg 0 : W) (List.repeat Byte.x00 4).
  Definition s_F : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine r_wit (ZToReg 0) (ZToReg 4) m_F (ZToReg 0 :: ZToReg 1 :: ZToReg 2 :: ZToReg 3 :: nil) nil None) EmptyMetricLog)
      cs_reset Spec.Machine.Machine.

  Lemma mrel_F : @mrel Mem mem0 m_F.
  Proof.
    intros a b Ha H. unfold mem0. unfold m_F in H.
    rewrite (map.get_of_list_word_at (ltac:(lia) : 0 < 32)) in H.
    apply nth_error_In in H. apply List.repeat_spec in H. subst b. reflexivity.
  Qed.

  Lemma load_F : Memory.load_Z (width := 32) m_F (ZToReg 0 : W) 4 = Some 0.
  Proof.
    unfold Memory.load_Z, m_F.
    rewrite (Memory.load_bytes_bytes_at (ltac:(lia) : 0 < 32) (List.repeat Byte.x00 4) (ZToReg 0 : W) 4 (List.repeat_length _ _)).
    - rewrite le_comb_zero. reflexivity.
    - lia.
  Qed.

  Lemma m_pc : st_m PC = st_reset PC.
  Proof. rewrite st_m_other by discriminate. rewrite st_m0_other by discriminate. reflexivity. Qed.

  Theorem fetch_wit_M :
    exists ilo ihi: mword (8 * 2),
      runm (fetch tt) (st_m, mem0) = Some ((if isRVC ilo then F_RVC ilo else F_Base (concat_vec ihi ilo)), (st_m, mem0))
      /\ uint (concat_vec ihi ilo) = 0
      /\ exists m1, exec_free (Spec.Machine.loadWord Fetch (spc s_F)) s_F
           = ONormal (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) 0)
               (mkMPrivMachine (mkMetricRiscvMachine s_F.(mpbase).(MetricRiscvMachine.getMachine) m1) s_F.(mpcsrs) s_F.(mpmode)).
  Proof.
    refine (fetch_link_M st_m mem0 s_F ram_region ram_region 0 st_m_InvM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
    - exact (rel_witM 4).
    - exact mrel_F.
    - exact m_priv.
    - rewrite m_pc. to_st0. vm_compute. reflexivity.
    - exact m_htif.
    - exact m_hi_off.
    - rewrite m_regions, m_pc. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pc. to_st0. vm_compute. reflexivity.
    - rewrite m_regions, m_pc. to_st0. vm_compute. reflexivity.
    - reflexivity.
    - rewrite m_pc. to_st0. vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - vm_compute. reflexivity.
    - exact load_F.
  Qed.
End WitF.
