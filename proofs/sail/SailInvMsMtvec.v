(** * Conservation de [InvM] par les Zicsr sur [mtvec]

    [InvM_CSR_305_reg] et [InvM_CSR_305_imm] : comme [Inv_CSR_305_reg] et [Inv_CSR_305_imm] ([SailInvMtvec]), avec [InvM] au lieu de
    [Inv] : [mstatus] ne bouge pas côté Sail, les champs [mie], [mpie], [mpp], [mprv], [tw] ne bougent pas côté spécification.
    Hypothèse en plus de [InvM] : [r_mtvm = 0] (la spécification ne range que 0 dans [mtvm]), conservée.

    Axiomes : ceux de [SailInvMtvec]. *)

Set Default Timeout 900.
From Stdlib Require Import ZArith Lia List.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailBytes Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec
  Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrInst Aizelin.Sail.SailMret Aizelin.Sail.SailMretBits Aizelin.Sail.SailMretEq Aizelin.Sail.SailTrap
  Aizelin.Sail.SailDecode Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailTrapEq Aizelin.Sail.SailIllegalEq Aizelin.Sail.SailFrame
  Aizelin.Sail.SailInv Aizelin.Sail.SailCsrMtvec Aizelin.Sail.SailInvMtvec Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailInvMs.
Import Defs.
Local Open Scope Z_scope.

Lemma wr_tv_tw (cs: PrivRegs) (u: Z) : r_tw (wr_tv cs u) = r_tw cs.
Proof. destruct cs. reflexivity. Qed.

Section InvMtv.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.
  Local Notation rel := (@rel Mem Registers).

  Lemma InvM_of_Inv_mtv (st st': sstate) (cs cs': PrivRegs) :
    InvM st cs -> Inv st' cs' -> st' mstatus = st mstatus -> r_tw cs' = r_tw cs -> InvM st' cs'.
  Proof.
    intros (_ & Hc & Htw) Hi Hm Hw. refine (conj Hi (conj _ _)).
    - rewrite Hm. exact Hc.
    - rewrite Hm, Hw. exact Htw.
  Qed.

  Theorem InvM_CSR_305_reg (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> r_mtvm (mpcsrs s) = 0 -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"305") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 773))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s') /\ r_mtvm (mpcsrs s') = 0.
  Proof.
    intros HI Hm0 Hrel Hp Hm. pose proof (proj1 HI) as Hinv.
    destruct (Inv_CSR_305_reg op rs1 rd st s Hinv Hm0 Hrel Hp Hm) as (st' & s' & R & E & Hr & Hi' & Hm0').
    pose proof Hinv as (_ & _ & H3 & _). pose proof (tv_ok st _ H3) as Hok.
    assert (R' : run (execute_CSRReg (Ox"305") rs1 rd op) st = Some (RETIRE_SUCCESS, csr_res (fun st : sstate => st mtvec) (fun (st: sstate) (v: mword 32) => supd st mtvec (tvl v)) op (sget st (ridx rs1)) rd (generic_eq rs1 zreg) st)).
    { exact (run_CSRReg_gen (Ox"305") (fun st : sstate => st mtvec) (fun (_: sstate) (v: mword 32) => tvl v) (fun (st: sstate) (v: mword 32) => supd st mtvec (tvl v))
        (fun st _ => uint (st mtvec) mod 4 = 0) m305_hRead (fun st v Hk => m305_hWrite st v Hk) m305_check m305_ext m305_wcb m305_rcb m305_n344 m305_n144
        rs1 rd op st Hp (fun _ => Hok)). }
    pose proof R as R0. rewrite R' in R. injection R as Hst'.
    assert (Fm : st' mstatus = st mstatus).
    { rewrite <- Hst'. apply csr_res_prot; [exact prot_mstatus | discriminate]. }
    assert (Hcs : mpcsrs s' = mpcsrs s \/ exists u, mpcsrs s' = wr_tv (mpcsrs s) u).
    { destruct op; cbv [csr_ci_reg] in E.
      - rewrite (gen_Csrrw 773 Spec.CSR.MTVec g_tv wr_tv m305_lookup m305_hGet m305_hSet m305_perm (ridx rd) (ridx rs1) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases.
      - rewrite (gen_Csrrs 773 Spec.CSR.MTVec g_tv wr_tv m305_lookup m305_hGet m305_hSet m305_perm (ridx rd) (ridx rs1) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases.
      - rewrite (gen_Csrrc 773 Spec.CSR.MTVec g_tv wr_tv m305_lookup m305_hGet m305_hSet m305_perm (ridx rd) (ridx rs1) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases. }
    assert (Hw : r_tw (mpcsrs s') = r_tw (mpcsrs s)).
    { destruct Hcs as [E'|[u E']]; rewrite E'; [reflexivity | apply wr_tv_tw]. }
    exists st', s'. refine (conj R0 (conj E (conj Hr (conj _ Hm0')))).
    exact (InvM_of_Inv_mtv st st' _ _ HI Hi' Fm Hw).
  Qed.

  Theorem InvM_CSR_305_imm (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st (mpcsrs s) -> r_mtvm (mpcsrs s) = 0 -> rel st s -> st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"305") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 773))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' (mpcsrs s') /\ r_mtvm (mpcsrs s') = 0.
  Proof.
    intros HI Hm0 Hrel Hp Hm. pose proof (proj1 HI) as Hinv.
    destruct (Inv_CSR_305_imm op imm rd st s Hinv Hm0 Hrel Hp Hm) as (st' & s' & R & E & Hr & Hi' & Hm0').
    pose proof Hinv as (_ & _ & H3 & _). pose proof (tv_ok st _ H3) as Hok.
    assert (R' : run (execute_CSRImm (Ox"305") imm rd op) st = Some (RETIRE_SUCCESS, csr_res (fun st : sstate => st mtvec) (fun (st: sstate) (v: mword 32) => supd st mtvec (tvl v)) op (zero_extend' 32 imm) rd (eq_vec imm (zeros' 5)) st)).
    { exact (run_CSRImm_gen (Ox"305") (fun st : sstate => st mtvec) (fun (_: sstate) (v: mword 32) => tvl v) (fun (st: sstate) (v: mword 32) => supd st mtvec (tvl v))
        (fun st _ => uint (st mtvec) mod 4 = 0) m305_hRead (fun st v Hk => m305_hWrite st v Hk) m305_check m305_ext m305_wcb m305_rcb m305_n344 m305_n144
        imm rd op st Hp (fun _ => Hok)). }
    pose proof R as R0. rewrite R' in R. injection R as Hst'.
    assert (Fm : st' mstatus = st mstatus).
    { rewrite <- Hst'. apply csr_res_prot; [exact prot_mstatus | discriminate]. }
    assert (Hcs : mpcsrs s' = mpcsrs s \/ exists u, mpcsrs s' = wr_tv (mpcsrs s) u).
    { destruct op; cbv [csr_ci_imm] in E.
      - rewrite (gen_Csrrwi 773 Spec.CSR.MTVec g_tv wr_tv m305_lookup m305_hGet m305_hSet m305_perm (ridx rd) (uint imm) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases.
      - rewrite (gen_Csrrsi 773 Spec.CSR.MTVec g_tv wr_tv m305_lookup m305_hGet m305_hSet m305_perm (ridx rd) (uint imm) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases.
      - rewrite (gen_Csrrci 773 Spec.CSR.MTVec g_tv wr_tv m305_lookup m305_hGet m305_hSet m305_perm (ridx rd) (uint imm) s Hm) in E.
        injection E as Hs'. rewrite <- Hs'. spec_cases. }
    assert (Hw : r_tw (mpcsrs s') = r_tw (mpcsrs s)).
    { destruct Hcs as [E'|[u E']]; rewrite E'; [reflexivity | apply wr_tv_tw]. }
    exists st', s'. refine (conj R0 (conj E (conj Hr (conj _ Hm0')))).
    exact (InvM_of_Inv_mtv st st' _ _ HI Hi' Fm Hw).
  Qed.
End InvMtv.
