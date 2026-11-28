(** * Le pas complet de CSRRWI, CSRRSI et CSRRCI en mode Machine sur les CSR de table (engendré par scripts/sail-gen-csr-fr.py)

    [sail_step_<op>i_<num>_M] (<op> = csrrw, csrrs, csrrc) : instance de [SailStepCsrI.sail_step_csri_M] pour mscratch (340), mepc (341), mcause (342), pmpaddr0..3 (3B0..3B3) et pmpcfg0 (3A0), avec
    [InvM_CSR_<num>_imm_fr] ([SailInvTblFr]).  La précondition d'écriture est celle de l'équivalence d'exécution (valeur de mcause acceptée, pmpaddr sous 2^30, octets de pmpcfg0
    sous 16), vérifiée sur l'immédiat.

    Axiomes : ceux de [SailStepCsr] et [SailInvTblFr]. *)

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
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv
  Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailEquivCsrGen Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailCsrCause Aizelin.Sail.SailCsrPmpAddr Aizelin.Sail.SailCsrPmpCfg
  Aizelin.Sail.SailCsrPmpCfgZ Aizelin.Sail.SailCsrPmpCfgReg Aizelin.Sail.SailCsrInstCfg Aizelin.Sail.SailStepA Aizelin.Sail.SailStepCsr Aizelin.Sail.SailStepCsrI Aizelin.Sail.SailStepCsrInst Aizelin.Sail.SailInvTblFr
  Aizelin.Sail.SailDecCsr_CSRRWI Aizelin.Sail.SailDecCsr_CSRRSI Aizelin.Sail.SailDecCsr_CSRRCI Aizelin.Sail.SailStepCsrDec.
Import Defs.
Local Open Scope Z_scope.

Definition prei_340_csrrw (_: sstate) (_: mword 5) : Prop := True.

Lemma stabi_340_csrrw (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_340_csrrw st0 imm -> prei_340_csrrw st1 imm.
Proof. intros _ P. exact P. Qed.

Definition prei_340_csrrs (_: sstate) (_: mword 5) : Prop := True.

Lemma stabi_340_csrrs (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_340_csrrs st0 imm -> prei_340_csrrs st1 imm.
Proof. intros _ P. exact P. Qed.

Definition prei_340_csrrc (_: sstate) (_: mword 5) : Prop := True.

Lemma stabi_340_csrrc (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_340_csrrc st0 imm -> prei_340_csrrc st1 imm.
Proof. intros _ P. exact P. Qed.

Definition prei_341_csrrw (_: sstate) (_: mword 5) : Prop := True.

Lemma stabi_341_csrrw (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_341_csrrw st0 imm -> prei_341_csrrw st1 imm.
Proof. intros _ P. exact P. Qed.

Definition prei_341_csrrs (_: sstate) (_: mword 5) : Prop := True.

Lemma stabi_341_csrrs (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_341_csrrs st0 imm -> prei_341_csrrs st1 imm.
Proof. intros _ P. exact P. Qed.

Definition prei_341_csrrc (_: sstate) (_: mword 5) : Prop := True.

Lemma stabi_341_csrrc (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_341_csrrc st0 imm -> prei_341_csrrc st1 imm.
Proof. intros _ P. exact P. Qed.

Definition prei_342_csrrw (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRW (eq_vec imm (zeros' 5)) -> okw_cause (csr_nv CSRRW (st mcause) (zero_extend' 32 imm))).

Lemma stabi_342_csrrw (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_342_csrrw st0 imm -> prei_342_csrrw st1 imm.
Proof. intros H P. unfold prei_342_csrrw in *. rewrite (H mcause ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_342_csrrs (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRS (eq_vec imm (zeros' 5)) -> okw_cause (csr_nv CSRRS (st mcause) (zero_extend' 32 imm))).

Lemma stabi_342_csrrs (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_342_csrrs st0 imm -> prei_342_csrrs st1 imm.
Proof. intros H P. unfold prei_342_csrrs in *. rewrite (H mcause ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_342_csrrc (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRC (eq_vec imm (zeros' 5)) -> okw_cause (csr_nv CSRRC (st mcause) (zero_extend' 32 imm))).

Lemma stabi_342_csrrc (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_342_csrrc st0 imm -> prei_342_csrrc st1 imm.
Proof. intros H P. unfold prei_342_csrrc in *. rewrite (H mcause ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_3B0_csrrw (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRW (eq_vec imm (zeros' 5)) -> uint (csr_nv CSRRW (vec_access_dec (st pmpaddr_n) 0) (zero_extend' 32 imm)) < 2 ^ 30).

Lemma stabi_3B0_csrrw (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_3B0_csrrw st0 imm -> prei_3B0_csrrw st1 imm.
Proof. intros H P. unfold prei_3B0_csrrw in *. rewrite (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_3B0_csrrs (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRS (eq_vec imm (zeros' 5)) -> uint (csr_nv CSRRS (vec_access_dec (st pmpaddr_n) 0) (zero_extend' 32 imm)) < 2 ^ 30).

Lemma stabi_3B0_csrrs (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_3B0_csrrs st0 imm -> prei_3B0_csrrs st1 imm.
Proof. intros H P. unfold prei_3B0_csrrs in *. rewrite (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_3B0_csrrc (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRC (eq_vec imm (zeros' 5)) -> uint (csr_nv CSRRC (vec_access_dec (st pmpaddr_n) 0) (zero_extend' 32 imm)) < 2 ^ 30).

Lemma stabi_3B0_csrrc (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_3B0_csrrc st0 imm -> prei_3B0_csrrc st1 imm.
Proof. intros H P. unfold prei_3B0_csrrc in *. rewrite (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_3B1_csrrw (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRW (eq_vec imm (zeros' 5)) -> uint (csr_nv CSRRW (vec_access_dec (st pmpaddr_n) 1) (zero_extend' 32 imm)) < 2 ^ 30).

Lemma stabi_3B1_csrrw (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_3B1_csrrw st0 imm -> prei_3B1_csrrw st1 imm.
Proof. intros H P. unfold prei_3B1_csrrw in *. rewrite (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_3B1_csrrs (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRS (eq_vec imm (zeros' 5)) -> uint (csr_nv CSRRS (vec_access_dec (st pmpaddr_n) 1) (zero_extend' 32 imm)) < 2 ^ 30).

Lemma stabi_3B1_csrrs (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_3B1_csrrs st0 imm -> prei_3B1_csrrs st1 imm.
Proof. intros H P. unfold prei_3B1_csrrs in *. rewrite (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_3B1_csrrc (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRC (eq_vec imm (zeros' 5)) -> uint (csr_nv CSRRC (vec_access_dec (st pmpaddr_n) 1) (zero_extend' 32 imm)) < 2 ^ 30).

Lemma stabi_3B1_csrrc (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_3B1_csrrc st0 imm -> prei_3B1_csrrc st1 imm.
Proof. intros H P. unfold prei_3B1_csrrc in *. rewrite (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_3B2_csrrw (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRW (eq_vec imm (zeros' 5)) -> uint (csr_nv CSRRW (vec_access_dec (st pmpaddr_n) 2) (zero_extend' 32 imm)) < 2 ^ 30).

Lemma stabi_3B2_csrrw (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_3B2_csrrw st0 imm -> prei_3B2_csrrw st1 imm.
Proof. intros H P. unfold prei_3B2_csrrw in *. rewrite (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_3B2_csrrs (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRS (eq_vec imm (zeros' 5)) -> uint (csr_nv CSRRS (vec_access_dec (st pmpaddr_n) 2) (zero_extend' 32 imm)) < 2 ^ 30).

Lemma stabi_3B2_csrrs (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_3B2_csrrs st0 imm -> prei_3B2_csrrs st1 imm.
Proof. intros H P. unfold prei_3B2_csrrs in *. rewrite (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_3B2_csrrc (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRC (eq_vec imm (zeros' 5)) -> uint (csr_nv CSRRC (vec_access_dec (st pmpaddr_n) 2) (zero_extend' 32 imm)) < 2 ^ 30).

Lemma stabi_3B2_csrrc (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_3B2_csrrc st0 imm -> prei_3B2_csrrc st1 imm.
Proof. intros H P. unfold prei_3B2_csrrc in *. rewrite (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_3B3_csrrw (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRW (eq_vec imm (zeros' 5)) -> uint (csr_nv CSRRW (vec_access_dec (st pmpaddr_n) 3) (zero_extend' 32 imm)) < 2 ^ 30).

Lemma stabi_3B3_csrrw (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_3B3_csrrw st0 imm -> prei_3B3_csrrw st1 imm.
Proof. intros H P. unfold prei_3B3_csrrw in *. rewrite (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_3B3_csrrs (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRS (eq_vec imm (zeros' 5)) -> uint (csr_nv CSRRS (vec_access_dec (st pmpaddr_n) 3) (zero_extend' 32 imm)) < 2 ^ 30).

Lemma stabi_3B3_csrrs (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_3B3_csrrs st0 imm -> prei_3B3_csrrs st1 imm.
Proof. intros H P. unfold prei_3B3_csrrs in *. rewrite (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_3B3_csrrc (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRC (eq_vec imm (zeros' 5)) -> uint (csr_nv CSRRC (vec_access_dec (st pmpaddr_n) 3) (zero_extend' 32 imm)) < 2 ^ 30).

Lemma stabi_3B3_csrrc (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_3B3_csrrc st0 imm -> prei_3B3_csrrc st1 imm.
Proof. intros H P. unfold prei_3B3_csrrc in *. rewrite (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_3A0_csrrw (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRW (eq_vec imm (zeros' 5)) -> nibok (csr_nv CSRRW (rd_cfg (st pmpcfg_n)) (zero_extend' 32 imm))).

Lemma stabi_3A0_csrrw (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_3A0_csrrw st0 imm -> prei_3A0_csrrw st1 imm.
Proof. intros H P. unfold prei_3A0_csrrw in *. rewrite (H pmpcfg_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_3A0_csrrs (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRS (eq_vec imm (zeros' 5)) -> nibok (csr_nv CSRRS (rd_cfg (st pmpcfg_n)) (zero_extend' 32 imm))).

Lemma stabi_3A0_csrrs (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_3A0_csrrs st0 imm -> prei_3A0_csrrs st1 imm.
Proof. intros H P. unfold prei_3A0_csrrs in *. rewrite (H pmpcfg_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition prei_3A0_csrrc (st: sstate) (imm: mword 5) : Prop := (wr_needed CSRRC (eq_vec imm (zeros' 5)) -> nibok (csr_nv CSRRC (rd_cfg (st pmpcfg_n)) (zero_extend' 32 imm))).

Lemma stabi_3A0_csrrc (imm: mword 5) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> prei_3A0_csrrc st0 imm -> prei_3A0_csrrc st1 imm.
Proof. intros H P. unfold prei_3A0_csrrc in *. rewrite (H pmpcfg_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Section InstSI.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Definition sail_step_csrrwi_340_M := @sail_step_csri_M Mem Registers (Ox"340") 832 prei_340_csrrw CSRRW 0x5073 (eq_refl : Z.land 0x5073 3 = 3)
    (fun w st Hk => dec_CSRRWI w st Hk) (fun z Hk => rdec_CSRRWI z Hk) uint_ox_340 stabi_340_csrrw
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_340_imm_fr CSRRW imm rd st0 s0 HI Hr Hp Hm).

  Definition sail_step_csrrsi_340_M := @sail_step_csri_M Mem Registers (Ox"340") 832 prei_340_csrrs CSRRS 0x6073 (eq_refl : Z.land 0x6073 3 = 3)
    (fun w st Hk => dec_CSRRSI w st Hk) (fun z Hk => rdec_CSRRSI z Hk) uint_ox_340 stabi_340_csrrs
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_340_imm_fr CSRRS imm rd st0 s0 HI Hr Hp Hm).

  Definition sail_step_csrrci_340_M := @sail_step_csri_M Mem Registers (Ox"340") 832 prei_340_csrrc CSRRC 0x7073 (eq_refl : Z.land 0x7073 3 = 3)
    (fun w st Hk => dec_CSRRCI w st Hk) (fun z Hk => rdec_CSRRCI z Hk) uint_ox_340 stabi_340_csrrc
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_340_imm_fr CSRRC imm rd st0 s0 HI Hr Hp Hm).

  Definition sail_step_csrrwi_341_M := @sail_step_csri_M Mem Registers (Ox"341") 833 prei_341_csrrw CSRRW 0x5073 (eq_refl : Z.land 0x5073 3 = 3)
    (fun w st Hk => dec_CSRRWI w st Hk) (fun z Hk => rdec_CSRRWI z Hk) uint_ox_341 stabi_341_csrrw
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_341_imm_fr CSRRW imm rd st0 s0 HI Hr Hp Hm).

  Definition sail_step_csrrsi_341_M := @sail_step_csri_M Mem Registers (Ox"341") 833 prei_341_csrrs CSRRS 0x6073 (eq_refl : Z.land 0x6073 3 = 3)
    (fun w st Hk => dec_CSRRSI w st Hk) (fun z Hk => rdec_CSRRSI z Hk) uint_ox_341 stabi_341_csrrs
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_341_imm_fr CSRRS imm rd st0 s0 HI Hr Hp Hm).

  Definition sail_step_csrrci_341_M := @sail_step_csri_M Mem Registers (Ox"341") 833 prei_341_csrrc CSRRC 0x7073 (eq_refl : Z.land 0x7073 3 = 3)
    (fun w st Hk => dec_CSRRCI w st Hk) (fun z Hk => rdec_CSRRCI z Hk) uint_ox_341 stabi_341_csrrc
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_341_imm_fr CSRRC imm rd st0 s0 HI Hr Hp Hm).

  Definition sail_step_csrrwi_342_M := @sail_step_csri_M Mem Registers (Ox"342") 834 prei_342_csrrw CSRRW 0x5073 (eq_refl : Z.land 0x5073 3 = 3)
    (fun w st Hk => dec_CSRRWI w st Hk) (fun z Hk => rdec_CSRRWI z Hk) uint_ox_342 stabi_342_csrrw
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_342_imm_fr CSRRW imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrsi_342_M := @sail_step_csri_M Mem Registers (Ox"342") 834 prei_342_csrrs CSRRS 0x6073 (eq_refl : Z.land 0x6073 3 = 3)
    (fun w st Hk => dec_CSRRSI w st Hk) (fun z Hk => rdec_CSRRSI z Hk) uint_ox_342 stabi_342_csrrs
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_342_imm_fr CSRRS imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrci_342_M := @sail_step_csri_M Mem Registers (Ox"342") 834 prei_342_csrrc CSRRC 0x7073 (eq_refl : Z.land 0x7073 3 = 3)
    (fun w st Hk => dec_CSRRCI w st Hk) (fun z Hk => rdec_CSRRCI z Hk) uint_ox_342 stabi_342_csrrc
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_342_imm_fr CSRRC imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrwi_3B0_M := @sail_step_csri_M Mem Registers (Ox"3B0") 944 prei_3B0_csrrw CSRRW 0x5073 (eq_refl : Z.land 0x5073 3 = 3)
    (fun w st Hk => dec_CSRRWI w st Hk) (fun z Hk => rdec_CSRRWI z Hk) uint_ox_3B0 stabi_3B0_csrrw
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B0_imm_fr CSRRW imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrsi_3B0_M := @sail_step_csri_M Mem Registers (Ox"3B0") 944 prei_3B0_csrrs CSRRS 0x6073 (eq_refl : Z.land 0x6073 3 = 3)
    (fun w st Hk => dec_CSRRSI w st Hk) (fun z Hk => rdec_CSRRSI z Hk) uint_ox_3B0 stabi_3B0_csrrs
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B0_imm_fr CSRRS imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrci_3B0_M := @sail_step_csri_M Mem Registers (Ox"3B0") 944 prei_3B0_csrrc CSRRC 0x7073 (eq_refl : Z.land 0x7073 3 = 3)
    (fun w st Hk => dec_CSRRCI w st Hk) (fun z Hk => rdec_CSRRCI z Hk) uint_ox_3B0 stabi_3B0_csrrc
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B0_imm_fr CSRRC imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrwi_3B1_M := @sail_step_csri_M Mem Registers (Ox"3B1") 945 prei_3B1_csrrw CSRRW 0x5073 (eq_refl : Z.land 0x5073 3 = 3)
    (fun w st Hk => dec_CSRRWI w st Hk) (fun z Hk => rdec_CSRRWI z Hk) uint_ox_3B1 stabi_3B1_csrrw
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B1_imm_fr CSRRW imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrsi_3B1_M := @sail_step_csri_M Mem Registers (Ox"3B1") 945 prei_3B1_csrrs CSRRS 0x6073 (eq_refl : Z.land 0x6073 3 = 3)
    (fun w st Hk => dec_CSRRSI w st Hk) (fun z Hk => rdec_CSRRSI z Hk) uint_ox_3B1 stabi_3B1_csrrs
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B1_imm_fr CSRRS imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrci_3B1_M := @sail_step_csri_M Mem Registers (Ox"3B1") 945 prei_3B1_csrrc CSRRC 0x7073 (eq_refl : Z.land 0x7073 3 = 3)
    (fun w st Hk => dec_CSRRCI w st Hk) (fun z Hk => rdec_CSRRCI z Hk) uint_ox_3B1 stabi_3B1_csrrc
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B1_imm_fr CSRRC imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrwi_3B2_M := @sail_step_csri_M Mem Registers (Ox"3B2") 946 prei_3B2_csrrw CSRRW 0x5073 (eq_refl : Z.land 0x5073 3 = 3)
    (fun w st Hk => dec_CSRRWI w st Hk) (fun z Hk => rdec_CSRRWI z Hk) uint_ox_3B2 stabi_3B2_csrrw
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B2_imm_fr CSRRW imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrsi_3B2_M := @sail_step_csri_M Mem Registers (Ox"3B2") 946 prei_3B2_csrrs CSRRS 0x6073 (eq_refl : Z.land 0x6073 3 = 3)
    (fun w st Hk => dec_CSRRSI w st Hk) (fun z Hk => rdec_CSRRSI z Hk) uint_ox_3B2 stabi_3B2_csrrs
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B2_imm_fr CSRRS imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrci_3B2_M := @sail_step_csri_M Mem Registers (Ox"3B2") 946 prei_3B2_csrrc CSRRC 0x7073 (eq_refl : Z.land 0x7073 3 = 3)
    (fun w st Hk => dec_CSRRCI w st Hk) (fun z Hk => rdec_CSRRCI z Hk) uint_ox_3B2 stabi_3B2_csrrc
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B2_imm_fr CSRRC imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrwi_3B3_M := @sail_step_csri_M Mem Registers (Ox"3B3") 947 prei_3B3_csrrw CSRRW 0x5073 (eq_refl : Z.land 0x5073 3 = 3)
    (fun w st Hk => dec_CSRRWI w st Hk) (fun z Hk => rdec_CSRRWI z Hk) uint_ox_3B3 stabi_3B3_csrrw
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B3_imm_fr CSRRW imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrsi_3B3_M := @sail_step_csri_M Mem Registers (Ox"3B3") 947 prei_3B3_csrrs CSRRS 0x6073 (eq_refl : Z.land 0x6073 3 = 3)
    (fun w st Hk => dec_CSRRSI w st Hk) (fun z Hk => rdec_CSRRSI z Hk) uint_ox_3B3 stabi_3B3_csrrs
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B3_imm_fr CSRRS imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrci_3B3_M := @sail_step_csri_M Mem Registers (Ox"3B3") 947 prei_3B3_csrrc CSRRC 0x7073 (eq_refl : Z.land 0x7073 3 = 3)
    (fun w st Hk => dec_CSRRCI w st Hk) (fun z Hk => rdec_CSRRCI z Hk) uint_ox_3B3 stabi_3B3_csrrc
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B3_imm_fr CSRRC imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrwi_3A0_M := @sail_step_csri_M Mem Registers (Ox"3A0") 928 prei_3A0_csrrw CSRRW 0x5073 (eq_refl : Z.land 0x5073 3 = 3)
    (fun w st Hk => dec_CSRRWI w st Hk) (fun z Hk => rdec_CSRRWI z Hk) uint_ox_3A0 stabi_3A0_csrrw
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3A0_imm_fr CSRRW imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrsi_3A0_M := @sail_step_csri_M Mem Registers (Ox"3A0") 928 prei_3A0_csrrs CSRRS 0x6073 (eq_refl : Z.land 0x6073 3 = 3)
    (fun w st Hk => dec_CSRRSI w st Hk) (fun z Hk => rdec_CSRRSI z Hk) uint_ox_3A0 stabi_3A0_csrrs
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3A0_imm_fr CSRRS imm rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrci_3A0_M := @sail_step_csri_M Mem Registers (Ox"3A0") 928 prei_3A0_csrrc CSRRC 0x7073 (eq_refl : Z.land 0x7073 3 = 3)
    (fun w st Hk => dec_CSRRCI w st Hk) (fun z Hk => rdec_CSRRCI z Hk) uint_ox_3A0 stabi_3A0_csrrc
    (fun imm rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3A0_imm_fr CSRRC imm rd st0 s0 HI Hr Hp Hm Hpre).

End InstSI.
