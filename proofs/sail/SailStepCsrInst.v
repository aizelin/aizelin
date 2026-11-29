(** * Le pas complet de CSRRW, CSRRS et CSRRC en mode Machine sur les CSR de table (engendré par scripts/sail-gen-csr-fr.py)

    [sail_step_<op>_<num>_M] (<op> = csrrw, csrrs, csrrc) : instance de [SailStepCsr.sail_step_csr_M] pour mscratch (340), mepc (341), mcause (342), pmpaddr0..3 (3B0..3B3) et pmpcfg0 (3A0), avec
    [InvM_CSR_<num>_reg_fr] ([SailInvTblFr]).  La précondition d'écriture est celle de l'équivalence d'exécution (valeur de mcause acceptée, pmpaddr sous 2^30, octets de pmpcfg0
    sous 16), vérifiée sur la valeur du registre source.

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
  Aizelin.Sail.SailCsrPmpCfgZ Aizelin.Sail.SailCsrPmpCfgReg Aizelin.Sail.SailCsrInstCfg Aizelin.Sail.SailStepA Aizelin.Sail.SailStepCsr Aizelin.Sail.SailInvTblFr
  Aizelin.Sail.SailDecCsr_CSRRW Aizelin.Sail.SailDecCsr_CSRRS Aizelin.Sail.SailDecCsr_CSRRC Aizelin.Sail.SailStepCsrDec.
Import Defs.
Local Open Scope Z_scope.

Lemma uint_ox_340 : uint (Ox"340" : mword 12) = 832.
Proof. vm_compute. reflexivity. Qed.

Definition pre_340_csrrw (_: sstate) (_: regidx) : Prop := True.

Lemma stab_340_csrrw (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_340_csrrw st0 rs1 -> pre_340_csrrw st1 rs1.
Proof. intros _ P. exact P. Qed.

Definition pre_340_csrrs (_: sstate) (_: regidx) : Prop := True.

Lemma stab_340_csrrs (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_340_csrrs st0 rs1 -> pre_340_csrrs st1 rs1.
Proof. intros _ P. exact P. Qed.

Definition pre_340_csrrc (_: sstate) (_: regidx) : Prop := True.

Lemma stab_340_csrrc (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_340_csrrc st0 rs1 -> pre_340_csrrc st1 rs1.
Proof. intros _ P. exact P. Qed.

Lemma uint_ox_341 : uint (Ox"341" : mword 12) = 833.
Proof. vm_compute. reflexivity. Qed.

Definition pre_341_csrrw (_: sstate) (_: regidx) : Prop := True.

Lemma stab_341_csrrw (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_341_csrrw st0 rs1 -> pre_341_csrrw st1 rs1.
Proof. intros _ P. exact P. Qed.

Definition pre_341_csrrs (_: sstate) (_: regidx) : Prop := True.

Lemma stab_341_csrrs (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_341_csrrs st0 rs1 -> pre_341_csrrs st1 rs1.
Proof. intros _ P. exact P. Qed.

Definition pre_341_csrrc (_: sstate) (_: regidx) : Prop := True.

Lemma stab_341_csrrc (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_341_csrrc st0 rs1 -> pre_341_csrrc st1 rs1.
Proof. intros _ P. exact P. Qed.

Lemma uint_ox_342 : uint (Ox"342" : mword 12) = 834.
Proof. vm_compute. reflexivity. Qed.

Definition pre_342_csrrw (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRW (generic_eq rs1 zreg) -> okw_cause (csr_nv CSRRW (st mcause) (sget st (ridx rs1)))).

Lemma stab_342_csrrw (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_342_csrrw st0 rs1 -> pre_342_csrrw st1 rs1.
Proof. intros H P. unfold pre_342_csrrw in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H mcause ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition pre_342_csrrs (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRS (generic_eq rs1 zreg) -> okw_cause (csr_nv CSRRS (st mcause) (sget st (ridx rs1)))).

Lemma stab_342_csrrs (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_342_csrrs st0 rs1 -> pre_342_csrrs st1 rs1.
Proof. intros H P. unfold pre_342_csrrs in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H mcause ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition pre_342_csrrc (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRC (generic_eq rs1 zreg) -> okw_cause (csr_nv CSRRC (st mcause) (sget st (ridx rs1)))).

Lemma stab_342_csrrc (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_342_csrrc st0 rs1 -> pre_342_csrrc st1 rs1.
Proof. intros H P. unfold pre_342_csrrc in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H mcause ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Lemma uint_ox_3B0 : uint (Ox"3B0" : mword 12) = 944.
Proof. vm_compute. reflexivity. Qed.

Definition pre_3B0_csrrw (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRW (generic_eq rs1 zreg) -> uint (csr_nv CSRRW (vec_access_dec (st pmpaddr_n) 0) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B0_csrrw (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B0_csrrw st0 rs1 -> pre_3B0_csrrw st1 rs1.
Proof. intros H P. unfold pre_3B0_csrrw in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition pre_3B0_csrrs (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRS (generic_eq rs1 zreg) -> uint (csr_nv CSRRS (vec_access_dec (st pmpaddr_n) 0) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B0_csrrs (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B0_csrrs st0 rs1 -> pre_3B0_csrrs st1 rs1.
Proof. intros H P. unfold pre_3B0_csrrs in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition pre_3B0_csrrc (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRC (generic_eq rs1 zreg) -> uint (csr_nv CSRRC (vec_access_dec (st pmpaddr_n) 0) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B0_csrrc (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B0_csrrc st0 rs1 -> pre_3B0_csrrc st1 rs1.
Proof. intros H P. unfold pre_3B0_csrrc in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Lemma uint_ox_3B1 : uint (Ox"3B1" : mword 12) = 945.
Proof. vm_compute. reflexivity. Qed.

Definition pre_3B1_csrrw (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRW (generic_eq rs1 zreg) -> uint (csr_nv CSRRW (vec_access_dec (st pmpaddr_n) 1) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B1_csrrw (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B1_csrrw st0 rs1 -> pre_3B1_csrrw st1 rs1.
Proof. intros H P. unfold pre_3B1_csrrw in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition pre_3B1_csrrs (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRS (generic_eq rs1 zreg) -> uint (csr_nv CSRRS (vec_access_dec (st pmpaddr_n) 1) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B1_csrrs (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B1_csrrs st0 rs1 -> pre_3B1_csrrs st1 rs1.
Proof. intros H P. unfold pre_3B1_csrrs in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition pre_3B1_csrrc (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRC (generic_eq rs1 zreg) -> uint (csr_nv CSRRC (vec_access_dec (st pmpaddr_n) 1) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B1_csrrc (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B1_csrrc st0 rs1 -> pre_3B1_csrrc st1 rs1.
Proof. intros H P. unfold pre_3B1_csrrc in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Lemma uint_ox_3B2 : uint (Ox"3B2" : mword 12) = 946.
Proof. vm_compute. reflexivity. Qed.

Definition pre_3B2_csrrw (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRW (generic_eq rs1 zreg) -> uint (csr_nv CSRRW (vec_access_dec (st pmpaddr_n) 2) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B2_csrrw (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B2_csrrw st0 rs1 -> pre_3B2_csrrw st1 rs1.
Proof. intros H P. unfold pre_3B2_csrrw in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition pre_3B2_csrrs (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRS (generic_eq rs1 zreg) -> uint (csr_nv CSRRS (vec_access_dec (st pmpaddr_n) 2) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B2_csrrs (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B2_csrrs st0 rs1 -> pre_3B2_csrrs st1 rs1.
Proof. intros H P. unfold pre_3B2_csrrs in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition pre_3B2_csrrc (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRC (generic_eq rs1 zreg) -> uint (csr_nv CSRRC (vec_access_dec (st pmpaddr_n) 2) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B2_csrrc (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B2_csrrc st0 rs1 -> pre_3B2_csrrc st1 rs1.
Proof. intros H P. unfold pre_3B2_csrrc in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Lemma uint_ox_3B3 : uint (Ox"3B3" : mword 12) = 947.
Proof. vm_compute. reflexivity. Qed.

Definition pre_3B3_csrrw (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRW (generic_eq rs1 zreg) -> uint (csr_nv CSRRW (vec_access_dec (st pmpaddr_n) 3) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B3_csrrw (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B3_csrrw st0 rs1 -> pre_3B3_csrrw st1 rs1.
Proof. intros H P. unfold pre_3B3_csrrw in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition pre_3B3_csrrs (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRS (generic_eq rs1 zreg) -> uint (csr_nv CSRRS (vec_access_dec (st pmpaddr_n) 3) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B3_csrrs (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B3_csrrs st0 rs1 -> pre_3B3_csrrs st1 rs1.
Proof. intros H P. unfold pre_3B3_csrrs in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition pre_3B3_csrrc (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRC (generic_eq rs1 zreg) -> uint (csr_nv CSRRC (vec_access_dec (st pmpaddr_n) 3) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B3_csrrc (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B3_csrrc st0 rs1 -> pre_3B3_csrrc st1 rs1.
Proof. intros H P. unfold pre_3B3_csrrc in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Lemma uint_ox_3A0 : uint (Ox"3A0" : mword 12) = 928.
Proof. vm_compute. reflexivity. Qed.

Definition pre_3A0_csrrw (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRW (generic_eq rs1 zreg) -> nibok (csr_nv CSRRW (rd_cfg (st pmpcfg_n)) (sget st (ridx rs1)))).

Lemma stab_3A0_csrrw (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3A0_csrrw st0 rs1 -> pre_3A0_csrrw st1 rs1.
Proof. intros H P. unfold pre_3A0_csrrw in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpcfg_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition pre_3A0_csrrs (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRS (generic_eq rs1 zreg) -> nibok (csr_nv CSRRS (rd_cfg (st pmpcfg_n)) (sget st (ridx rs1)))).

Lemma stab_3A0_csrrs (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3A0_csrrs st0 rs1 -> pre_3A0_csrrs st1 rs1.
Proof. intros H P. unfold pre_3A0_csrrs in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpcfg_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Definition pre_3A0_csrrc (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRC (generic_eq rs1 zreg) -> nibok (csr_nv CSRRC (rd_cfg (st pmpcfg_n)) (sget st (ridx rs1)))).

Lemma stab_3A0_csrrc (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3A0_csrrc st0 rs1 -> pre_3A0_csrrc st1 rs1.
Proof. intros H P. unfold pre_3A0_csrrc in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpcfg_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Section InstS.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Definition sail_step_340_csrrw_M := @sail_step_csr_M Mem Registers (Ox"340") 832 pre_340_csrrw CSRRW 0x1073 (eq_refl : Z.land 0x1073 3 = 3)
    (fun w st Hk => dec_CSRRW w st Hk) (fun z Hk => rdec_CSRRW z Hk) uint_ox_340 stab_340_csrrw
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_340_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm).

  Definition sail_step_340_csrrs_M := @sail_step_csr_M Mem Registers (Ox"340") 832 pre_340_csrrs CSRRS 0x2073 (eq_refl : Z.land 0x2073 3 = 3)
    (fun w st Hk => dec_CSRRS w st Hk) (fun z Hk => rdec_CSRRS z Hk) uint_ox_340 stab_340_csrrs
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_340_reg_fr CSRRS rs1 rd st0 s0 HI Hr Hp Hm).

  Definition sail_step_340_csrrc_M := @sail_step_csr_M Mem Registers (Ox"340") 832 pre_340_csrrc CSRRC 0x3073 (eq_refl : Z.land 0x3073 3 = 3)
    (fun w st Hk => dec_CSRRC w st Hk) (fun z Hk => rdec_CSRRC z Hk) uint_ox_340 stab_340_csrrc
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_340_reg_fr CSRRC rs1 rd st0 s0 HI Hr Hp Hm).

  Definition sail_step_341_csrrw_M := @sail_step_csr_M Mem Registers (Ox"341") 833 pre_341_csrrw CSRRW 0x1073 (eq_refl : Z.land 0x1073 3 = 3)
    (fun w st Hk => dec_CSRRW w st Hk) (fun z Hk => rdec_CSRRW z Hk) uint_ox_341 stab_341_csrrw
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_341_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm).

  Definition sail_step_341_csrrs_M := @sail_step_csr_M Mem Registers (Ox"341") 833 pre_341_csrrs CSRRS 0x2073 (eq_refl : Z.land 0x2073 3 = 3)
    (fun w st Hk => dec_CSRRS w st Hk) (fun z Hk => rdec_CSRRS z Hk) uint_ox_341 stab_341_csrrs
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_341_reg_fr CSRRS rs1 rd st0 s0 HI Hr Hp Hm).

  Definition sail_step_341_csrrc_M := @sail_step_csr_M Mem Registers (Ox"341") 833 pre_341_csrrc CSRRC 0x3073 (eq_refl : Z.land 0x3073 3 = 3)
    (fun w st Hk => dec_CSRRC w st Hk) (fun z Hk => rdec_CSRRC z Hk) uint_ox_341 stab_341_csrrc
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_341_reg_fr CSRRC rs1 rd st0 s0 HI Hr Hp Hm).

  Definition sail_step_342_csrrw_M := @sail_step_csr_M Mem Registers (Ox"342") 834 pre_342_csrrw CSRRW 0x1073 (eq_refl : Z.land 0x1073 3 = 3)
    (fun w st Hk => dec_CSRRW w st Hk) (fun z Hk => rdec_CSRRW z Hk) uint_ox_342 stab_342_csrrw
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_342_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_342_csrrs_M := @sail_step_csr_M Mem Registers (Ox"342") 834 pre_342_csrrs CSRRS 0x2073 (eq_refl : Z.land 0x2073 3 = 3)
    (fun w st Hk => dec_CSRRS w st Hk) (fun z Hk => rdec_CSRRS z Hk) uint_ox_342 stab_342_csrrs
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_342_reg_fr CSRRS rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_342_csrrc_M := @sail_step_csr_M Mem Registers (Ox"342") 834 pre_342_csrrc CSRRC 0x3073 (eq_refl : Z.land 0x3073 3 = 3)
    (fun w st Hk => dec_CSRRC w st Hk) (fun z Hk => rdec_CSRRC z Hk) uint_ox_342 stab_342_csrrc
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_342_reg_fr CSRRC rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_3B0_csrrw_M := @sail_step_csr_M Mem Registers (Ox"3B0") 944 pre_3B0_csrrw CSRRW 0x1073 (eq_refl : Z.land 0x1073 3 = 3)
    (fun w st Hk => dec_CSRRW w st Hk) (fun z Hk => rdec_CSRRW z Hk) uint_ox_3B0 stab_3B0_csrrw
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B0_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_3B0_csrrs_M := @sail_step_csr_M Mem Registers (Ox"3B0") 944 pre_3B0_csrrs CSRRS 0x2073 (eq_refl : Z.land 0x2073 3 = 3)
    (fun w st Hk => dec_CSRRS w st Hk) (fun z Hk => rdec_CSRRS z Hk) uint_ox_3B0 stab_3B0_csrrs
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B0_reg_fr CSRRS rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_3B0_csrrc_M := @sail_step_csr_M Mem Registers (Ox"3B0") 944 pre_3B0_csrrc CSRRC 0x3073 (eq_refl : Z.land 0x3073 3 = 3)
    (fun w st Hk => dec_CSRRC w st Hk) (fun z Hk => rdec_CSRRC z Hk) uint_ox_3B0 stab_3B0_csrrc
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B0_reg_fr CSRRC rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_3B1_csrrw_M := @sail_step_csr_M Mem Registers (Ox"3B1") 945 pre_3B1_csrrw CSRRW 0x1073 (eq_refl : Z.land 0x1073 3 = 3)
    (fun w st Hk => dec_CSRRW w st Hk) (fun z Hk => rdec_CSRRW z Hk) uint_ox_3B1 stab_3B1_csrrw
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B1_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_3B1_csrrs_M := @sail_step_csr_M Mem Registers (Ox"3B1") 945 pre_3B1_csrrs CSRRS 0x2073 (eq_refl : Z.land 0x2073 3 = 3)
    (fun w st Hk => dec_CSRRS w st Hk) (fun z Hk => rdec_CSRRS z Hk) uint_ox_3B1 stab_3B1_csrrs
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B1_reg_fr CSRRS rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_3B1_csrrc_M := @sail_step_csr_M Mem Registers (Ox"3B1") 945 pre_3B1_csrrc CSRRC 0x3073 (eq_refl : Z.land 0x3073 3 = 3)
    (fun w st Hk => dec_CSRRC w st Hk) (fun z Hk => rdec_CSRRC z Hk) uint_ox_3B1 stab_3B1_csrrc
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B1_reg_fr CSRRC rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_3B2_csrrw_M := @sail_step_csr_M Mem Registers (Ox"3B2") 946 pre_3B2_csrrw CSRRW 0x1073 (eq_refl : Z.land 0x1073 3 = 3)
    (fun w st Hk => dec_CSRRW w st Hk) (fun z Hk => rdec_CSRRW z Hk) uint_ox_3B2 stab_3B2_csrrw
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B2_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_3B2_csrrs_M := @sail_step_csr_M Mem Registers (Ox"3B2") 946 pre_3B2_csrrs CSRRS 0x2073 (eq_refl : Z.land 0x2073 3 = 3)
    (fun w st Hk => dec_CSRRS w st Hk) (fun z Hk => rdec_CSRRS z Hk) uint_ox_3B2 stab_3B2_csrrs
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B2_reg_fr CSRRS rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_3B2_csrrc_M := @sail_step_csr_M Mem Registers (Ox"3B2") 946 pre_3B2_csrrc CSRRC 0x3073 (eq_refl : Z.land 0x3073 3 = 3)
    (fun w st Hk => dec_CSRRC w st Hk) (fun z Hk => rdec_CSRRC z Hk) uint_ox_3B2 stab_3B2_csrrc
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B2_reg_fr CSRRC rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_3B3_csrrw_M := @sail_step_csr_M Mem Registers (Ox"3B3") 947 pre_3B3_csrrw CSRRW 0x1073 (eq_refl : Z.land 0x1073 3 = 3)
    (fun w st Hk => dec_CSRRW w st Hk) (fun z Hk => rdec_CSRRW z Hk) uint_ox_3B3 stab_3B3_csrrw
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B3_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_3B3_csrrs_M := @sail_step_csr_M Mem Registers (Ox"3B3") 947 pre_3B3_csrrs CSRRS 0x2073 (eq_refl : Z.land 0x2073 3 = 3)
    (fun w st Hk => dec_CSRRS w st Hk) (fun z Hk => rdec_CSRRS z Hk) uint_ox_3B3 stab_3B3_csrrs
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B3_reg_fr CSRRS rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_3B3_csrrc_M := @sail_step_csr_M Mem Registers (Ox"3B3") 947 pre_3B3_csrrc CSRRC 0x3073 (eq_refl : Z.land 0x3073 3 = 3)
    (fun w st Hk => dec_CSRRC w st Hk) (fun z Hk => rdec_CSRRC z Hk) uint_ox_3B3 stab_3B3_csrrc
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B3_reg_fr CSRRC rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_3A0_csrrw_M := @sail_step_csr_M Mem Registers (Ox"3A0") 928 pre_3A0_csrrw CSRRW 0x1073 (eq_refl : Z.land 0x1073 3 = 3)
    (fun w st Hk => dec_CSRRW w st Hk) (fun z Hk => rdec_CSRRW z Hk) uint_ox_3A0 stab_3A0_csrrw
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3A0_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_3A0_csrrs_M := @sail_step_csr_M Mem Registers (Ox"3A0") 928 pre_3A0_csrrs CSRRS 0x2073 (eq_refl : Z.land 0x2073 3 = 3)
    (fun w st Hk => dec_CSRRS w st Hk) (fun z Hk => rdec_CSRRS z Hk) uint_ox_3A0 stab_3A0_csrrs
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3A0_reg_fr CSRRS rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_3A0_csrrc_M := @sail_step_csr_M Mem Registers (Ox"3A0") 928 pre_3A0_csrrc CSRRC 0x3073 (eq_refl : Z.land 0x3073 3 = 3)
    (fun w st Hk => dec_CSRRC w st Hk) (fun z Hk => rdec_CSRRC z Hk) uint_ox_3A0 stab_3A0_csrrc
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3A0_reg_fr CSRRC rs1 rd st0 s0 HI Hr Hp Hm Hpre).

End InstS.
