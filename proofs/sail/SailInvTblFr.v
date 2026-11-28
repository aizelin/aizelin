(** * Zicsr sur les CSR de table avec cadre (pas complet) : [InvM_CSR_<num>_reg_fr] et [InvM_CSR_<num>_imm_fr] (engendré par scripts/sail-gen-csr-fr.py)

    [InvM_CSR_<num>_reg] ([SailInvTblInst]) et, en plus, le cadre : [PC], [nextPC], [minstret], [minstret_increment] inchangés côté Sail ; pc, pc suivant, mode, mémoire et
    adresses exécutables inchangés côté spécification.  Instances de [SailInvTbl.inv_CSR_reg_fr] et [SailInvTbl.inv_CSR_imm_fr].

    Axiomes : ceux de [SailInvTbl] et [SailCsrInst]. *)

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
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailCsr Aizelin.Sail.SailCsrSpec Aizelin.Sail.SailEquivCsr
  Aizelin.Sail.SailCsrGen Aizelin.Sail.SailCsrSpecGen Aizelin.Sail.SailCsrBr Aizelin.Sail.SailEquivCsrGen
  Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailCsrCause Aizelin.Sail.SailVecLemmas Aizelin.Sail.SailCsrPmpAddr Aizelin.Sail.SailCsrPmpLock
  Aizelin.Sail.SailCsrPmp Aizelin.Sail.SailCsrPmpCfg Aizelin.Sail.SailCsrPmpCfgZ Aizelin.Sail.SailCsrPmpCfgReg
  Aizelin.Sail.SailCsrInst Aizelin.Sail.SailCsrInstCfg Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs
  Aizelin.Sail.SailInvTbl.
Import Defs.
Local Open Scope Z_scope.

Section InstI.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers}.

  Theorem InvM_CSR_340_reg_fr (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"340") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 832))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hr Hp Hm. exact (inv_CSR_reg_fr (fun st : sstate => st mscratch) (fun (st: sstate) (v: mword 32) => supd st mscratch v)
      r_mscratch set_mscratch (fun _ _ => True) m340_hR (fun st cs v H _ => m340_hW st cs v H) m340_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"340") (fun (_: sstate) (v: mword 32) => v)
      m340_hRead (fun st v _ => m340_hWrite st v) m340_check m340_ext csr340_write_cb' csr340_read_cb' e340_344 e340_144
      832 Spec.CSR.MScratch m340_lookup m340_hGet m340_hSet m340_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op rs1 rd st s HI Hr Hp Hm (fun _ => I)).
  Qed.

  Theorem InvM_CSR_341_reg_fr (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRReg (Ox"341") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 833))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hr Hp Hm. exact (inv_CSR_reg_fr (fun st : sstate => apc (st mepc)) (fun (st: sstate) (v: mword 32) => supd st mepc (apc v))
      r_mepc set_mepc (fun _ _ => True) m341_hR (fun st cs v H _ => m341_hW st cs v H) m341_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"341") (fun (_: sstate) (v: mword 32) => apc v)
      m341_hRead (fun st v _ => m341_hWrite st v) m341_check m341_ext m341_wcb m341_rcb m341_n344 m341_n144
      833 Spec.CSR.MEPC m341_lookup m341_hGet m341_hSet m341_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op rs1 rd st s HI Hr Hp Hm (fun _ => I)).
  Qed.

  Theorem InvM_CSR_342_reg_fr (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> okw_cause (csr_nv op (st mcause) (sget st (ridx rs1)))) ->
    exists st' s', run (execute_CSRReg (Ox"342") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 834))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    exact (inv_CSR_reg_fr (fun st : sstate => st mcause) (fun (st: sstate) (v: mword 32) => supd st mcause v)
      (fun cs => Z.lor (Z.shiftl (r_mci cs) 31) (r_mcc cs)) wr_cause (fun _ v => okw_cause v) m342_hR m342_hW m342_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"342")
      (fun (_: sstate) (v: mword 32) => v)
      m342_hRead m342_hWrite m342_check m342_ext m342_wcb m342_rcb m342_n344 m342_n144
      834 Spec.CSR.MCause m342_lookup ef_getCSR_MCause ef_setCSR_MCause m342_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op rs1 rd st s).
  Qed.

  Theorem InvM_CSR_3B0_reg_fr (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 0) (sget st (ridx rs1))) < 2 ^ 30) ->
    exists st' s', run (execute_CSRReg (Ox"3B0") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 944))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hr Hp Hm Hlt.
    exact (inv_CSR_reg_fr (fun st : sstate => vec_access_dec (st pmpaddr_n) 0) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 0 v))
      r_pmpaddr0 set_pmpaddr0 okwA0 mA0_hR mA0_hW mA0_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"3B0") (fun (_: sstate) (v: mword 32) => v)
      mA0_hRead mA0_hWrite mA0_check mA0_ext mA0_wcb mA0_rcb mA0_n344 mA0_n144
      944 Spec.CSR.PMPAddr0 mA0_lookup mA0_hGet mA0_hSet mA0_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op rs1 rd st s HI Hr Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 0 st _ ltac:(lia) (csr_rel_P_of_N st _ (proj1 (proj1 HI)))))).
  Qed.

  Theorem InvM_CSR_3B1_reg_fr (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 1) (sget st (ridx rs1))) < 2 ^ 30) ->
    exists st' s', run (execute_CSRReg (Ox"3B1") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 945))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hr Hp Hm Hlt.
    exact (inv_CSR_reg_fr (fun st : sstate => vec_access_dec (st pmpaddr_n) 1) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 1 v))
      r_pmpaddr1 set_pmpaddr1 okwA1 mA1_hR mA1_hW mA1_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"3B1") (fun (_: sstate) (v: mword 32) => v)
      mA1_hRead mA1_hWrite mA1_check mA1_ext mA1_wcb mA1_rcb mA1_n344 mA1_n144
      945 Spec.CSR.PMPAddr1 mA1_lookup mA1_hGet mA1_hSet mA1_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op rs1 rd st s HI Hr Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 1 st _ ltac:(lia) (csr_rel_P_of_N st _ (proj1 (proj1 HI)))))).
  Qed.

  Theorem InvM_CSR_3B2_reg_fr (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 2) (sget st (ridx rs1))) < 2 ^ 30) ->
    exists st' s', run (execute_CSRReg (Ox"3B2") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 946))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hr Hp Hm Hlt.
    exact (inv_CSR_reg_fr (fun st : sstate => vec_access_dec (st pmpaddr_n) 2) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 2 v))
      r_pmpaddr2 set_pmpaddr2 okwA2 mA2_hR mA2_hW mA2_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"3B2") (fun (_: sstate) (v: mword 32) => v)
      mA2_hRead mA2_hWrite mA2_check mA2_ext mA2_wcb mA2_rcb mA2_n344 mA2_n144
      946 Spec.CSR.PMPAddr2 mA2_lookup mA2_hGet mA2_hSet mA2_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op rs1 rd st s HI Hr Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 2 st _ ltac:(lia) (csr_rel_P_of_N st _ (proj1 (proj1 HI)))))).
  Qed.

  Theorem InvM_CSR_3B3_reg_fr (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 3) (sget st (ridx rs1))) < 2 ^ 30) ->
    exists st' s', run (execute_CSRReg (Ox"3B3") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 947))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hr Hp Hm Hlt.
    exact (inv_CSR_reg_fr (fun st : sstate => vec_access_dec (st pmpaddr_n) 3) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 3 v))
      r_pmpaddr3 set_pmpaddr3 okwA3 mA3_hR mA3_hW mA3_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"3B3") (fun (_: sstate) (v: mword 32) => v)
      mA3_hRead mA3_hWrite mA3_check mA3_ext mA3_wcb mA3_rcb mA3_n344 mA3_n144
      947 Spec.CSR.PMPAddr3 mA3_lookup mA3_hGet mA3_hSet mA3_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op rs1 rd st s HI Hr Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 3 st _ ltac:(lia) (csr_rel_P_of_N st _ (proj1 (proj1 HI)))))).
  Qed.

  Theorem InvM_CSR_3A0_reg_fr (op: csrop) (rs1 rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (generic_eq rs1 zreg) -> nibok (csr_nv op (rd_cfg (st pmpcfg_n)) (sget st (ridx rs1)))) ->
    exists st' s', run (execute_CSRReg (Ox"3A0") rs1 rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) 928))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hr Hp Hm Hn.
    exact (inv_CSR_reg_fr (fun st : sstate => rd_cfg (st pmpcfg_n)) (fun (st: sstate) (v: mword 32) => cfg4 v st)
      r_pmpcfg0 set_pmpcfg0 okwC m3A0_hR m3A0_hW m3A0_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"3A0") (fun (st: sstate) (v: mword 32) => rd_cfg (cfg4 v st pmpcfg_n))
      m3A0_hRead m3A0_hWrite m3A0_check m3A0_ext m3A0_wcb m3A0_rcb m3A0_n344 m3A0_n144
      928 Spec.CSR.PMPCfg0 m3A0_lookup m3A0_hGet m3A0_hSet m3A0_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op rs1 rd st s HI Hr Hp Hm
      (fun Hw => conj (Hn Hw) (unlocked4_of_rel st _ (csr_rel_P_of_N st _ (proj1 (proj1 HI)))))).
  Qed.

  Theorem InvM_CSR_340_imm_fr (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"340") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 832))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hr Hp Hm. exact (inv_CSR_imm_fr (fun st : sstate => st mscratch) (fun (st: sstate) (v: mword 32) => supd st mscratch v)
      r_mscratch set_mscratch (fun _ _ => True) m340_hR (fun st cs v H _ => m340_hW st cs v H) m340_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"340") (fun (_: sstate) (v: mword 32) => v)
      m340_hRead (fun st v _ => m340_hWrite st v) m340_check m340_ext csr340_write_cb' csr340_read_cb' e340_344 e340_144
      832 Spec.CSR.MScratch m340_lookup m340_hGet m340_hSet m340_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op imm rd st s HI Hr Hp Hm (fun _ => I)).
  Qed.

  Theorem InvM_CSR_341_imm_fr (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    exists st' s', run (execute_CSRImm (Ox"341") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 833))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hr Hp Hm. exact (inv_CSR_imm_fr (fun st : sstate => apc (st mepc)) (fun (st: sstate) (v: mword 32) => supd st mepc (apc v))
      r_mepc set_mepc (fun _ _ => True) m341_hR (fun st cs v H _ => m341_hW st cs v H) m341_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"341") (fun (_: sstate) (v: mword 32) => apc v)
      m341_hRead (fun st v _ => m341_hWrite st v) m341_check m341_ext m341_wcb m341_rcb m341_n344 m341_n144
      833 Spec.CSR.MEPC m341_lookup m341_hGet m341_hSet m341_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op imm rd st s HI Hr Hp Hm (fun _ => I)).
  Qed.

  Theorem InvM_CSR_342_imm_fr (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> okw_cause (csr_nv op (st mcause) (zero_extend' 32 imm))) ->
    exists st' s', run (execute_CSRImm (Ox"342") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 834))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    exact (inv_CSR_imm_fr (fun st : sstate => st mcause) (fun (st: sstate) (v: mword 32) => supd st mcause v)
      (fun cs => Z.lor (Z.shiftl (r_mci cs) 31) (r_mcc cs)) wr_cause (fun _ v => okw_cause v) m342_hR m342_hW m342_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"342")
      (fun (_: sstate) (v: mword 32) => v)
      m342_hRead m342_hWrite m342_check m342_ext m342_wcb m342_rcb m342_n344 m342_n144
      834 Spec.CSR.MCause m342_lookup ef_getCSR_MCause ef_setCSR_MCause m342_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op imm rd st s).
  Qed.

  Theorem InvM_CSR_3B0_imm_fr (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 0) (zero_extend' 32 imm)) < 2 ^ 30) ->
    exists st' s', run (execute_CSRImm (Ox"3B0") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 944))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hr Hp Hm Hlt.
    exact (inv_CSR_imm_fr (fun st : sstate => vec_access_dec (st pmpaddr_n) 0) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 0 v))
      r_pmpaddr0 set_pmpaddr0 okwA0 mA0_hR mA0_hW mA0_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"3B0") (fun (_: sstate) (v: mword 32) => v)
      mA0_hRead mA0_hWrite mA0_check mA0_ext mA0_wcb mA0_rcb mA0_n344 mA0_n144
      944 Spec.CSR.PMPAddr0 mA0_lookup mA0_hGet mA0_hSet mA0_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op imm rd st s HI Hr Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 0 st _ ltac:(lia) (csr_rel_P_of_N st _ (proj1 (proj1 HI)))))).
  Qed.

  Theorem InvM_CSR_3B1_imm_fr (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 1) (zero_extend' 32 imm)) < 2 ^ 30) ->
    exists st' s', run (execute_CSRImm (Ox"3B1") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 945))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hr Hp Hm Hlt.
    exact (inv_CSR_imm_fr (fun st : sstate => vec_access_dec (st pmpaddr_n) 1) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 1 v))
      r_pmpaddr1 set_pmpaddr1 okwA1 mA1_hR mA1_hW mA1_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"3B1") (fun (_: sstate) (v: mword 32) => v)
      mA1_hRead mA1_hWrite mA1_check mA1_ext mA1_wcb mA1_rcb mA1_n344 mA1_n144
      945 Spec.CSR.PMPAddr1 mA1_lookup mA1_hGet mA1_hSet mA1_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op imm rd st s HI Hr Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 1 st _ ltac:(lia) (csr_rel_P_of_N st _ (proj1 (proj1 HI)))))).
  Qed.

  Theorem InvM_CSR_3B2_imm_fr (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 2) (zero_extend' 32 imm)) < 2 ^ 30) ->
    exists st' s', run (execute_CSRImm (Ox"3B2") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 946))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hr Hp Hm Hlt.
    exact (inv_CSR_imm_fr (fun st : sstate => vec_access_dec (st pmpaddr_n) 2) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 2 v))
      r_pmpaddr2 set_pmpaddr2 okwA2 mA2_hR mA2_hW mA2_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"3B2") (fun (_: sstate) (v: mword 32) => v)
      mA2_hRead mA2_hWrite mA2_check mA2_ext mA2_wcb mA2_rcb mA2_n344 mA2_n144
      946 Spec.CSR.PMPAddr2 mA2_lookup mA2_hGet mA2_hSet mA2_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op imm rd st s HI Hr Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 2 st _ ltac:(lia) (csr_rel_P_of_N st _ (proj1 (proj1 HI)))))).
  Qed.

  Theorem InvM_CSR_3B3_imm_fr (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> uint (csr_nv op (vec_access_dec (st pmpaddr_n) 3) (zero_extend' 32 imm)) < 2 ^ 30) ->
    exists st' s', run (execute_CSRImm (Ox"3B3") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 947))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hr Hp Hm Hlt.
    exact (inv_CSR_imm_fr (fun st : sstate => vec_access_dec (st pmpaddr_n) 3) (fun (st: sstate) (v: mword 32) => supd st pmpaddr_n (vec_update_dec (st pmpaddr_n) 3 v))
      r_pmpaddr3 set_pmpaddr3 okwA3 mA3_hR mA3_hW mA3_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"3B3") (fun (_: sstate) (v: mword 32) => v)
      mA3_hRead mA3_hWrite mA3_check mA3_ext mA3_wcb mA3_rcb mA3_n344 mA3_n144
      947 Spec.CSR.PMPAddr3 mA3_lookup mA3_hGet mA3_hSet mA3_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op imm rd st s HI Hr Hp Hm
      (fun Hw => conj (Hlt Hw) (lockfree_of_rel 3 st _ ltac:(lia) (csr_rel_P_of_N st _ (proj1 (proj1 HI)))))).
  Qed.

  Theorem InvM_CSR_3A0_imm_fr (op: csrop) (imm: mword 5) (rd: regidx) (st: sstate) (s: MPrivMachine) :
    InvM st s.(mpcsrs) -> rel st s -> st cur_privilege = Machine -> s.(mpmode) = Spec.Machine.Machine ->
    (wr_needed op (eq_vec imm (zeros' 5)) -> nibok (csr_nv op (rd_cfg (st pmpcfg_n)) (zero_extend' 32 imm))) ->
    exists st' s', run (execute_CSRImm (Ox"3A0") imm rd op) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_imm op (ridx rd) (uint imm) 928))) s = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st PC /\ st' nextPC = st nextPC /\ st' minstret = st minstret /\ st' minstret_increment = st minstret_increment
      /\ spc s' = spc s /\ snpc s' = snpc s /\ mpmode s' = mpmode s
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s)).
  Proof.
    intros HI Hr Hp Hm Hn.
    exact (inv_CSR_imm_fr (fun st : sstate => rd_cfg (st pmpcfg_n)) (fun (st: sstate) (v: mword 32) => cfg4 v st)
      r_pmpcfg0 set_pmpcfg0 okwC m3A0_hR m3A0_hW m3A0_hWx m340_hTbl (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) (fun cs u => ltac:(destruct cs; repeat split; reflexivity)) (fun cs x u => ltac:(destruct cs; reflexivity)) (fun cs x => ltac:(destruct cs; reflexivity)) (Ox"3A0") (fun (st: sstate) (v: mword 32) => rd_cfg (cfg4 v st pmpcfg_n))
      m3A0_hRead m3A0_hWrite m3A0_check m3A0_ext m3A0_wcb m3A0_rcb m3A0_n344 m3A0_n144
      928 Spec.CSR.PMPCfg0 m3A0_lookup m3A0_hGet m3A0_hSet m3A0_perm (fun st v => ltac:(cbv beta; repeat split; first [apply supd_other | apply cfg4_other]; discriminate)) op imm rd st s HI Hr Hp Hm
      (fun Hw => conj (Hn Hw) (unlocked4_of_rel st _ (csr_rel_P_of_N st _ (proj1 (proj1 HI)))))).
  Qed.
End InstI.
