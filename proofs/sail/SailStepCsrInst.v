(** * Le pas complet de CSRRW en mode Machine sur les CSR de table (engendré par scripts/sail-gen-csr-fr.py)

    [sail_step_csrrw_<num>_M] : instance de [SailStepCsr.sail_step_csrrw_M] pour mscratch (340), mepc (341), mcause (342), pmpaddr0..3 (3B0..3B3) et pmpcfg0 (3A0), avec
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
  Aizelin.Sail.SailCsrPmpCfgZ Aizelin.Sail.SailCsrPmpCfgReg Aizelin.Sail.SailCsrInstCfg Aizelin.Sail.SailStepA Aizelin.Sail.SailStepCsr Aizelin.Sail.SailInvTblFr.
Import Defs.
Local Open Scope Z_scope.

Definition pre_340 (_: sstate) (_: regidx) : Prop := True.

Lemma stab_340 (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_340 st0 rs1 -> pre_340 st1 rs1.
Proof. intros _ P. exact P. Qed.

Lemma uint_ox_340 : uint (Ox"340" : mword 12) = 832.
Proof. vm_compute. reflexivity. Qed.

Definition pre_341 (_: sstate) (_: regidx) : Prop := True.

Lemma stab_341 (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_341 st0 rs1 -> pre_341 st1 rs1.
Proof. intros _ P. exact P. Qed.

Lemma uint_ox_341 : uint (Ox"341" : mword 12) = 833.
Proof. vm_compute. reflexivity. Qed.

Definition pre_342 (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRW (generic_eq rs1 zreg) -> okw_cause (csr_nv CSRRW (st mcause) (sget st (ridx rs1)))).

Lemma stab_342 (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_342 st0 rs1 -> pre_342 st1 rs1.
Proof. intros H P. unfold pre_342 in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H mcause ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Lemma uint_ox_342 : uint (Ox"342" : mword 12) = 834.
Proof. vm_compute. reflexivity. Qed.

Definition pre_3B0 (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRW (generic_eq rs1 zreg) -> uint (csr_nv CSRRW (vec_access_dec (st pmpaddr_n) 0) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B0 (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B0 st0 rs1 -> pre_3B0 st1 rs1.
Proof. intros H P. unfold pre_3B0 in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Lemma uint_ox_3B0 : uint (Ox"3B0" : mword 12) = 944.
Proof. vm_compute. reflexivity. Qed.

Definition pre_3B1 (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRW (generic_eq rs1 zreg) -> uint (csr_nv CSRRW (vec_access_dec (st pmpaddr_n) 1) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B1 (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B1 st0 rs1 -> pre_3B1 st1 rs1.
Proof. intros H P. unfold pre_3B1 in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Lemma uint_ox_3B1 : uint (Ox"3B1" : mword 12) = 945.
Proof. vm_compute. reflexivity. Qed.

Definition pre_3B2 (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRW (generic_eq rs1 zreg) -> uint (csr_nv CSRRW (vec_access_dec (st pmpaddr_n) 2) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B2 (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B2 st0 rs1 -> pre_3B2 st1 rs1.
Proof. intros H P. unfold pre_3B2 in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Lemma uint_ox_3B2 : uint (Ox"3B2" : mword 12) = 946.
Proof. vm_compute. reflexivity. Qed.

Definition pre_3B3 (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRW (generic_eq rs1 zreg) -> uint (csr_nv CSRRW (vec_access_dec (st pmpaddr_n) 3) (sget st (ridx rs1))) < 2 ^ 30).

Lemma stab_3B3 (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3B3 st0 rs1 -> pre_3B3 st1 rs1.
Proof. intros H P. unfold pre_3B3 in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpaddr_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Lemma uint_ox_3B3 : uint (Ox"3B3" : mword 12) = 947.
Proof. vm_compute. reflexivity. Qed.

Definition pre_3A0 (st: sstate) (rs1: regidx) : Prop := (wr_needed CSRRW (generic_eq rs1 zreg) -> nibok (csr_nv CSRRW (rd_cfg (st pmpcfg_n)) (sget st (ridx rs1)))).

Lemma stab_3A0 (rs1: regidx) (st0 st1: sstate) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre_3A0 st0 rs1 -> pre_3A0 st1 rs1.
Proof. intros H P. unfold pre_3A0 in *. rewrite (sget_stab st0 st1 (ridx rs1) H), (H pmpcfg_n ltac:(discriminate) ltac:(discriminate)). exact P. Qed.

Lemma uint_ox_3A0 : uint (Ox"3A0" : mword 12) = 928.
Proof. vm_compute. reflexivity. Qed.

Section InstS.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.

  Definition sail_step_csrrw_340_M := @sail_step_csrrw_M Mem Registers (Ox"340") 832 pre_340 uint_ox_340 stab_340
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_340_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm).

  Definition sail_step_csrrw_341_M := @sail_step_csrrw_M Mem Registers (Ox"341") 833 pre_341 uint_ox_341 stab_341
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_341_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm).

  Definition sail_step_csrrw_342_M := @sail_step_csrrw_M Mem Registers (Ox"342") 834 pre_342 uint_ox_342 stab_342
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_342_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrw_3B0_M := @sail_step_csrrw_M Mem Registers (Ox"3B0") 944 pre_3B0 uint_ox_3B0 stab_3B0
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B0_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrw_3B1_M := @sail_step_csrrw_M Mem Registers (Ox"3B1") 945 pre_3B1 uint_ox_3B1 stab_3B1
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B1_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrw_3B2_M := @sail_step_csrrw_M Mem Registers (Ox"3B2") 946 pre_3B2 uint_ox_3B2 stab_3B2
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B2_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrw_3B3_M := @sail_step_csrrw_M Mem Registers (Ox"3B3") 947 pre_3B3 uint_ox_3B3 stab_3B3
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3B3_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm Hpre).

  Definition sail_step_csrrw_3A0_M := @sail_step_csrrw_M Mem Registers (Ox"3A0") 928 pre_3A0 uint_ox_3A0 stab_3A0
    (fun rs1 rd st0 s0 HI Hr Hp Hm Hpre => InvM_CSR_3A0_reg_fr CSRRW rs1 rd st0 s0 HI Hr Hp Hm Hpre).

End InstS.
