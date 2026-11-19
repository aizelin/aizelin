(** * Non-vacuité des théorèmes [InvM_decexec_*] des branchements et sauts : un état concret qui satisfait toutes leurs hypothèses

    [st_wit] (l'état de reset de [SailReset] avec [nextPC] = 4) et [s_wit] (une machine de la spécification à registres vides, [pc] = 0, [nextPc] = 4, [mpcsrs] = [cs_reset],
    mode Machine) vérifient ensemble [InvM], [rel2] et [snpc s = spc s + 4] ; pour les mots [0x00000063] (BEQ), [0x0000006F] (JAL) et [0x00000067] (JALR) la cible du
    saut est alignée.  [wit_decexec_BEQ], [wit_decexec_JAL] et [wit_decexec_JALR] instancient les théorèmes de [SailDecExecB] sur ces objets : leurs hypothèses sont donc
    vraies ensemble, la conclusion en découle.

    Les accès mémoire n'ont pas de témoin d'état ici : les hypothèses de [InvM_decexec_<accès>_{M,U}] exigent en plus une mémoire de la spécification et une mémoire de Sail en
    relation ([mrel]), un chargement ou un rangement réussi, [pmp_gate] et [pmpCheck] sur le même accès ; [SailResetWit] ne montre que le côté Sail ([st_u], [u_allow]).
    Lacune nommée.

    Axiomes : ceux de [SailDecExecB] et [SailResetWit]. *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.BitSlice riscv.Spec.Decode riscv.Spec.Execute.
Require Import riscv.Spec.Machine.
Require processor.PmpSpec.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailExec
  Aizelin.Sail.SailArith Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailRegs
  Aizelin.Sail.SailEquivJump Aizelin.Sail.SailJump Aizelin.Sail.SailJalrBits
  Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailReset Aizelin.Sail.SailResetWit
  Aizelin.Sail.SailDecExecB.
Import Defs.
Local Open Scope Z_scope.

Definition st_wit : sstate := supd st_reset nextPC (to_mw (ZToReg 4 : W)).

Lemma st_wit_prot : prot_same st_reset st_wit.
Proof.
  intros r Hr. unfold st_wit. apply supd_other. intros E. subst r.
  unfold prot in Hr. repeat (destruct Hr as [Hr|Hr]); discriminate.
Qed.

Lemma st_wit_InvM : InvM st_wit cs_reset.
Proof. exact (invM_noncsr st_reset st_wit cs_reset st_wit_prot reset_InvM). Qed.

Section Wit.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel2 := (@rel2 Mem Registers).

  Definition s_wit : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (mkRiscvMachine map.empty (ZToReg 0) (ZToReg 4) map.empty nil nil None) EmptyMetricLog) cs_reset Spec.Machine.Machine.

  Lemma s_wit_csrs : mpcsrs s_wit = cs_reset.
  Proof. reflexivity. Qed.

  Lemma s_wit_snpc : snpc s_wit = Zmod.add (spc s_wit) (ZToReg 4).
  Proof. reflexivity. Qed.

  Lemma st_wit_x (i: Z) : 1 <= i < 32 -> uint (st_wit (xreg i)) = 0.
  Proof.
    intros Hi.
    assert (H: i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16
      \/ i = 17 \/ i = 18 \/ i = 19 \/ i = 20 \/ i = 21 \/ i = 22 \/ i = 23 \/ i = 24 \/ i = 25 \/ i = 26 \/ i = 27 \/ i = 28 \/ i = 29 \/ i = 30 \/ i = 31) by lia.
    unfold st_wit.
    repeat (destruct H as [->|H]).
    all: try (subst i).
    all: (rewrite supd_other by discriminate; vm_compute; reflexivity).
  Qed.

  Lemma s_wit_rel2 : rel2 st_wit s_wit.
  Proof.
    split.
    - split.
      + intros i Hi. apply mw_ext_gen. rewrite uint_to_mw, (st_wit_x i Hi).
        unfold sgetr, s_wit. cbn [mpbase MetricRiscvMachine.getMachine RiscvMachine.getRegs]. unfold MinimalMMIO.getReg.
        destruct (((0 <? i) && (i <? 32))%bool); [|vm_compute; reflexivity].
        unfold sregs. cbn [mpbase MetricRiscvMachine.getMachine RiscvMachine.getRegs]. rewrite map.get_empty. vm_compute. reflexivity.
      + apply mw_ext_gen. rewrite uint_to_mw. unfold st_wit. rewrite supd_other by discriminate.
        unfold spc, s_wit. cbn [mpbase MetricRiscvMachine.getMachine RiscvMachine.getPc]. vm_compute. reflexivity.
    - unfold st_wit. rewrite supd_same. reflexivity.
  Qed.
End Wit.

Section Wit2.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel2 := (@rel2 Mem Registers).

  Lemma wit_decexec_BEQ :
    exists st' s', run (encdec_backwards (Ox"00000063" : mword 32) >>= fun i => execute i) st_wit = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint (Ox"00000063" : mword 32)))) s_wit = ONormal tt s'
      /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    refine (InvM_decexec_BEQ (Ox"00000063") st_wit s_wit _ _ s_wit_rel2 _).
    - unfold known. vm_compute. reflexivity.
    - rewrite s_wit_csrs. exact st_wit_InvM.
    - intros _. vm_compute. reflexivity.
  Qed.

  Lemma wit_decexec_JAL :
    exists st' s', run (encdec_backwards (Ox"0000006F" : mword 32) >>= fun i => execute i) st_wit = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint (Ox"0000006F" : mword 32)))) s_wit = ONormal tt s'
      /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    refine (InvM_decexec_JAL (Ox"0000006F") st_wit s_wit _ _ s_wit_rel2 s_wit_snpc _).
    - unfold known. vm_compute. reflexivity.
    - rewrite s_wit_csrs. exact st_wit_InvM.
    - vm_compute. reflexivity.
  Qed.

  Lemma wit_decexec_JALR :
    exists st' s', run (encdec_backwards (Ox"00000067" : mword 32) >>= fun i => execute i) st_wit = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint (Ox"00000067" : mword 32)))) s_wit = ONormal tt s'
      /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    refine (InvM_decexec_JALR (Ox"00000067") st_wit s_wit _ _ s_wit_rel2 s_wit_snpc _).
    - unfold known. vm_compute. reflexivity.
    - rewrite s_wit_csrs. exact st_wit_InvM.
    - vm_compute. reflexivity.
  Qed.
End Wit2.

(** Accès mémoire, mode User, chargement de 4 octets à l'adresse 0x4000 : les hypothèses de [InvM_decexec_LW_U] qui ne portent pas sur la mémoire sont vraies ensemble à
    [st_u] / [cs_u] de [SailResetWit] (la même PMP, la même région PMA que pour [u_allow] et [u_pma_16384]) : [InvM], privilège User, [MPRV] = 0, [htif_tohost_base = None],
    région PMA lisible qui apparie l'accès, adresse physique alignée, et [pmp_gate] de la spécification vrai pour [cs_u] en mode User.  Restent hors de ce témoin :
    une machine de la spécification [s] avec [rel st s], [mrel mem (getMem s)] et [load_Z] réussi à cette adresse (mémoire de la spécification et registre de base à construire) ;
    sans elles le témoin d'état des accès mémoire n'est pas complet : lacune nommée. *)
Lemma wit_mem_partial_U :
  InvM st_u cs_u /\ st_u cur_privilege = User
  /\ eq_vec (_get_Mstatus_MPRV (st_u mstatus)) (('b"1") : mword 1) = false
  /\ st_u htif_tohost_base = None
  /\ matching_pma_region (st_u pma_regions) (Physaddr (zero_extend' 34 (to_bits 32 16384 : mword 32))) 4 = Some ram_region
  /\ (ram_region.(PMA_Region_attributes)).(PMA_readable) = true
  /\ is_aligned_paddr (Physaddr (zero_extend' 34 (to_bits 32 16384 : mword 32))) 4 = true
  /\ pmp_gate Execute cs_u Spec.Machine.User (ld_access Execute) 16384 4 = true.
Proof.
  refine (conj u_InvM (conj u_priv (conj _ (conj _ (conj _ (conj eq_refl (conj _ _))))))).
  - rewrite !st_u_other by discriminate. vm_compute. reflexivity.
  - rewrite !st_u_other by discriminate. vm_compute. reflexivity.
  - rewrite u_regions. vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
Qed.
