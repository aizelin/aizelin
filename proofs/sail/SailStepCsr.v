(** * Le pas complet de CSRRW, CSRRS ou CSRRC en mode Machine sur un CSR de table

    Pour tout mot [W] lu par le fetch en mode Machine dont les bits 0 à 14 sont ceux de [csrrw] (masque 0x707F, valeur 0x1073) et dont le numéro de CSR est 0x340 (mscratch), registres
    source et destination quelconques : [sail_step] (transcription du pas de Sail, [SailStepA]) et [exec_free (run1 RV32IM)] aboutissent à des états en relation, avec [InvM] conservé,
    le privilège Machine, [snpc = spc + 4], et [minstret] incrémenté côté Sail comme pour toute instruction retirée (écart déjà nommé avec la spécification qui lit 0).

    Le décodage de Sail est [SailDecCsr_CSRRW.dec_CSRRW] (sans axiome), celui de riscv-coq [SailStepCsrDec.rdec_CSRRW], l'exécution [SailInvTblFr.InvM_CSR_340_reg_fr] (cadre :
    ni [PC], ni [nextPC], ni [minstret] touchés, ni le pc, le pc suivant, le mode et la mémoire de la spécification).  Aucune condition sur la valeur écrite (mscratch : tout mot).

    Axiomes : ceux de [SailInvTblFr] et [SailStepB]. *)

Set Default Timeout 600.
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.FreeMonad riscv.Utility.Monads riscv.Spec.Decode riscv.Spec.Execute riscv.Spec.Machine riscv.Spec.Primitives.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.Run.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeZLemmas
  Aizelin.Sail.SailExec Aizelin.Sail.SailEquivJump
  Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailHiOff
  Aizelin.Sail.SailInvTblFr Aizelin.Sail.SailDecodeZ Aizelin.Sail.SailDecodeBridge Aizelin.Sail.SailEquivCsrGen
  Aizelin.Sail.SailDecExecA Aizelin.Sail.SailStepSpec Aizelin.Sail.SailStepSpecRun Aizelin.Sail.SailFetchLinkM Aizelin.Sail.SailStepA Aizelin.Sail.SailStepB Aizelin.Sail.SailStepMret.
Import Defs.
Local Open Scope Z_scope.

(** La queue pour un résultat [RETIRE_SUCCESS] de l'exécution de [ast] (l'état d'arrivée [st'] est quelconque) : [PC] reçoit [nextPC] de [st'], [minstret] s'incrémente selon
    [minstret_increment] de [st'], le reste est [st']. *)
Lemma run_tail_csr (w: mword 32) (st1 st': sstate) (ast: instruction) :
  is_lpad_instruction ast = false ->
  (forall st: sstate, run (encdec_backwards w) st = Some (ast, st)) ->
  eq_vec (st1 elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
  run (execute ast) (supd st1 nextPC (add_vec_int (st1 PC) 4)) = Some (RETIRE_SUCCESS, st') ->
  exists st3, run (sail_tail w) st1 = Some (tt, st3) /\ (forall r: register, r <> PC -> r <> minstret -> st3 r = st' r) /\ st3 PC = st' nextPC
    /\ st3 minstret = (if st' minstret_increment then add_vec_int (st' minstret) 1 else st' minstret).
Proof.
  intros Hl Hd Hlp R.
  rewrite run_sail_tail. unfold sail_tail_core, ext_decode. rewrite run_bind, (Hd st1). cbv iota beta.
  assert (Eand: run (and_boolM (is_landing_pad_expected tt) (returnM (negb (is_lpad_instruction ast)))) st1 = Some (false, st1)).
  { unfold and_boolM. rewrite run_bind, (run_elp _ Hlp). cbv iota beta. reflexivity. }
  rewrite run_bind, Eand. cbv iota beta.
  rewrite run_bind0, run_setnext. cbv iota beta.
  rewrite run_bind, R. unfold RETIRE_SUCCESS. cbv iota beta.
  rewrite run_bind, run_ret. cbv iota beta.
  rewrite run_bind0, run_tick.
  destruct (run_minstret (supd st' PC (st' nextPC))) as (st3 & E3 & F3 & M3).
  rewrite E3. exists st3. split; [reflexivity|]. split; [|split].
  - intros r H1 H2. rewrite (F3 r H2). apply supd_other. exact (not_eq_sym H1).
  - rewrite (F3 PC ltac:(discriminate)). apply supd_same.
  - rewrite M3. rewrite !supd_other by discriminate. reflexivity.
Qed.

Lemma nwfr_leak_csr (op: csrop) (rd rs1 c: Z) : nwfr (LeakageOfInstr.leakage_of_instr getRegister (CSRInstruction (csr_ci_reg op rd rs1 c))).
Proof. destruct op; cbn; nwfi. Qed.

Lemma uint_ox340 : uint (Ox"340" : mword 12) = 832.
Proof. vm_compute. reflexivity. Qed.

Lemma execute_CSRReg_dispatch (c: mword 12) (a b: regidx) (op: csrop) : execute (CSRReg (c, a, b, op)) = execute_CSRReg c a b op.
Proof. reflexivity. Qed.

Lemma sget_stab (st0 st1: sstate) (n: Z) : (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> sget st1 n = sget st0 n.
Proof.
  intros H. unfold sget. destruct (Z.eqb n 0); [reflexivity|].
  refine (H (R_bitvector_32 (xreg n)) _ _).
  - apply not_eq_sym. apply xreg_ne. right; left; reflexivity.
  - apply not_eq_sym. apply xreg_ne. left; reflexivity.
Qed.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).
  Local Notation rel2 := (@rel2 Mem Registers).

  (** Instance de CSR : numéro [c] (champ de 12 bits), même numéro [cnum] côté spécification, précondition [pre] sur l'écriture (stable quand seuls [nextPC] et [minstret_increment]
      changent), et le théorème d'exécution avec cadre ([SailInvTbl.inv_CSR_reg_fr]). *)
  Variable c : mword 12.
  Variable cnum : Z.
  Variable pre : sstate -> regidx -> Prop.
  (** L'opération [op] (CSRRW, CSRRS ou CSRRC), la valeur [kv] de l'instruction sous le masque 0x707F, et les décodages de Sail ([Hdec]) et de riscv-coq ([Hrdec]). *)
  Variable op : csrop.
  Variable kv : Z.
  Hypothesis Hkv3 : Z.land kv 3 = 3.
  Hypothesis Hdec : forall (w: mword 32) (st: sstate), known w 0x707F kv ->
    run (encdec_backwards w) st = Some (CSRReg (subrange_vec_dec w 31 20, Regidx (subrange_vec_dec w 19 15), Regidx (subrange_vec_dec w 11 7), op), st).
  Hypothesis Hrdec : forall z: Z, knownz z 0x707F kv ->
    decode RV32IM z = CSRInstruction (csr_ci_reg op (bitSlice z 7 12) (bitSlice z 15 20) (bitSlice z 20 32)).
  Hypothesis Hcn : uint c = cnum.
  Hypothesis Hstab : forall rs1 st0 st1, (forall r: register, r <> nextPC -> r <> minstret_increment -> st1 r = st0 r) -> pre st0 rs1 -> pre st1 rs1.
  Hypothesis Hinst : forall (rs1 rd: regidx) (st0: sstate) (s0: MPrivMachine),
    InvM st0 s0.(mpcsrs) -> rel st0 s0 -> st0 cur_privilege = Machine -> s0.(mpmode) = Spec.Machine.Machine -> pre st0 rs1 ->
    exists st' s', run (execute_CSRReg c rs1 rd op) st0 = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) cnum))) s0 = ONormal tt s'
      /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
      /\ st' PC = st0 PC /\ st' nextPC = st0 nextPC /\ st' minstret = st0 minstret /\ st' minstret_increment = st0 minstret_increment
      /\ spc s' = spc s0 /\ snpc s' = snpc s0 /\ mpmode s' = mpmode s0
      /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s0))
      /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s0)).

  Theorem sail_step_csr_M (st: sstate) (mem: pmem) (s: MPrivMachine) (reg1 reg2: PMA_Region) (z: Z) :
    InvM st (mpcsrs s) -> rel st s -> @mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine -> mpmode s = Spec.Machine.Machine -> uint (st PC) mod 4 = 0 -> st htif_tohost_base = None -> pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (st PC))) 2 = Some reg1 ->
    (reg1.(PMA_Region_attributes)).(PMA_executable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 (st PC))) 2 = true ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 (add_vec_int (st PC) 2))) 2 = Some reg2 ->
    (reg2.(PMA_Region_attributes)).(PMA_executable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 (add_vec_int (st PC) 2))) 2 = true ->
    pmp_gate Fetch s.(mpcsrs) s.(mpmode) (ld_access Fetch) (regToZ_unsigned (spc s)) 4 = true ->
    isXAddr4B (spc s) (getXAddrs s.(mpbase).(MetricRiscvMachine.getMachine)) = true ->
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) (spc s) 4 = Some z ->
    snpc s = Zmod.add (spc s) 4 ->
    knownz z 0x707F kv -> bitSlice z 20 32 = cnum -> (forall rs1: regidx, ridx rs1 = bitSlice z 15 20 -> pre st rs1) ->
    eq_vec (st elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
    exists st'' s'', runm sail_step (st, mem) = Some (tt, (st'', mem))
      /\ exec_free (run1 RV32IM) s = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ mpmode s'' = Spec.Machine.Machine /\ st'' cur_privilege = Machine
      /\ exists b, run sail_pro st = Some (tt, supd st minstret_increment b)
           /\ st'' minstret = (if b then add_vec_int (st minstret) 1 else st minstret).
  Proof.
    intros HI Hrel Hmr Hc Hsm Ha Hh Hhi Hm1 Hr1 Hal1 Hm2 Hr2 Hal2 Hg Hx Hl Hsn Hzk Hcsr Hpre Hlp.
    assert (Hz3: z mod 4 = 3).
    { assert (E: Z.land z 3 = Z.land (Z.land z 0x707F) 3) by (rewrite <- Z.land_assoc; reflexivity).
      unfold knownz in Hzk. rewrite Hzk in E.
      pose proof (Z.land_ones z 2 ltac:(lia)) as L. change (Z.ones 2) with 3 in L. change (2 ^ 2) with 4 in L.
      rewrite Hkv3 in E. lia. }
    destruct (run_pro st) as (b & Hpro). set (st1 := supd st minstret_increment b) in *.
    assert (Hps1: prot_same st st1) by exact (prot_same_supd st minstret_increment b not_prot_minstret_increment).
    assert (HI1: InvM st1 (mpcsrs s)) by exact (invM_noncsr st st1 _ Hps1 HI).
    assert (Hrel1: rel st1 s) by (apply rel_supd; [exact Hrel | discriminate | intros i; apply xreg_ne; left; reflexivity]).
    destruct (fetch_link_M st1 mem s reg1 reg2 z HI1 Hrel1 Hmr) as (ilo & ihi & Hrun & Hz & _);
      [ unfold st1; rewrite supd_other by discriminate; exact Hc
      | unfold st1; rewrite supd_other by discriminate; exact Ha
      | unfold st1; rewrite supd_other by discriminate; exact Hh
      | exact (hi_off_prot_same st st1 Hps1 Hhi)
      | unfold st1; rewrite !supd_other by discriminate; exact Hm1
      | exact Hr1
      | unfold st1; rewrite !supd_other by discriminate; exact Hal1
      | unfold st1; rewrite !supd_other by discriminate; exact Hm2
      | exact Hr2
      | unfold st1; rewrite !supd_other by discriminate; exact Hal2
      | exact Hg | exact Hx | exact Hl | idtac ].
    set (W := (concat_vec ihi ilo : mword 32)) in *.
    rewrite (isRVC_false_of_concat ilo ihi z Hz Hz3) in Hrun.
    assert (HlW: Memory.load_Z (width := 32) (getMem (MetricRiscvMachine.getMachine (mpbase s))) (spc s) 4 = Some (uint W)) by exact (eq_trans Hl (f_equal Some (eq_sym Hz))).
    assert (HkW: known W 0x707F kv) by exact (eq_trans (f_equal (fun x => Z.land x 0x707F) Hz) Hzk).
    assert (Hcsrw: subrange_vec_dec W 31 20 = c).
    { apply mw_ext_gen. exact (eq_trans (eq_trans (uint_slice W 31 20 ltac:(lia) ltac:(lia)) (f_equal (fun x => bitSlice x 20 32) Hz)) (eq_trans Hcsr (eq_sym Hcn))). }
    set (rs1 := Regidx (subrange_vec_dec W 19 15)). set (rd := Regidx (subrange_vec_dec W 11 7)).
    assert (Hrs1: ridx rs1 = bitSlice z 15 20) by exact (eq_trans (uint_slice W 19 15 ltac:(lia) ltac:(lia)) (f_equal (fun x => bitSlice x 15 20) Hz)).
    assert (Hrd: ridx rd = bitSlice z 7 12) by exact (eq_trans (uint_slice W 11 7 ltac:(lia) ltac:(lia)) (f_equal (fun x => bitSlice x 7 12) Hz)).
    set (st2 := supd st1 nextPC (add_vec_int (st1 PC) 4)).
    assert (Hps2: prot_same st1 st2) by exact (prot_same_supd st1 nextPC _ not_prot_nextPC).
    assert (Hps12: prot_same st st2) by exact (prot_same_trans _ _ _ Hps1 Hps2).
    assert (Hoth: forall r: register, r <> nextPC -> r <> minstret_increment -> st2 r = st r).
    { intros r H1 H2. unfold st2, st1. rewrite (supd_other _ nextPC _ r (not_eq_sym H1)). apply supd_other. exact (not_eq_sym H2). }
    assert (Hc2: st2 cur_privilege = Machine) by (rewrite (Hoth cur_privilege ltac:(discriminate) ltac:(discriminate)); exact Hc).
    assert (Hlp1: eq_vec (st1 elp) (landing_pad_bits_backwards LP_EXPECTED) = false) by (unfold st1; rewrite supd_other by discriminate; exact Hlp).
    assert (Hrel2: forall s3, same5 s s3 -> sregs s3 = sregs s -> rel2 st2 s3).
    { intros s3 S3 G3. split.
      - apply rel_supd; [exact (rel_same st1 s s3 Hrel1 S3 G3) | discriminate | intros i; apply xreg_ne; right; left; reflexivity].
      - destruct S3 as (A1 & A2 & _). unfold st2. rewrite supd_same. rewrite A2, Hsn. rewrite <- add_vec_int_to_mw.
        unfold st1. rewrite supd_other by discriminate. rewrite (proj2 Hrel). reflexivity. }
    assert (HIs3: forall s3, same5 s s3 -> InvM st2 (mpcsrs s3)).
    { intros s3 (_ & _ & A3 & _). rewrite A3. exact (invM_noncsr st st2 _ Hps12 HI). }
    assert (Hsm3: forall s3, same5 s s3 -> mpmode s3 = Spec.Machine.Machine) by (intros s3 (_ & _ & _ & A4 & _); rewrite A4; exact Hsm).
    assert (Hdc: decode RV32IM (uint W) = CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) cnum)).
    { refine (eq_trans (f_equal (decode RV32IM) Hz) _). rewrite (Hrdec z Hzk), Hcsr, Hrd, Hrs1. reflexivity. }
    assert (Hleak: nwfr (LeakageOfInstr.leakage_of_instr getRegister (decode RV32IM (uint W)))) by (rewrite Hdc; exact (nwfr_leak_csr op _ _ _)).
    assert (Hex: forall s3, same5 s s3 -> sregs s3 = sregs s ->
      exists st' s', run (execute_CSRReg c rs1 rd op) st2 = Some (RETIRE_SUCCESS, st')
        /\ exec_free (Execute.execute (CSRInstruction (csr_ci_reg op (ridx rd) (ridx rs1) cnum))) s3 = ONormal tt s'
        /\ rel st' s' /\ InvM st' s'.(mpcsrs) /\ st' cur_privilege = Machine
        /\ st' PC = st2 PC /\ st' nextPC = st2 nextPC /\ st' minstret = st2 minstret /\ st' minstret_increment = st2 minstret_increment
        /\ spc s' = spc s3 /\ snpc s' = snpc s3 /\ mpmode s' = mpmode s3
        /\ getMem (MetricRiscvMachine.getMachine (mpbase s')) = getMem (MetricRiscvMachine.getMachine (mpbase s3))
        /\ getXAddrs (MetricRiscvMachine.getMachine (mpbase s')) = getXAddrs (MetricRiscvMachine.getMachine (mpbase s3))).
    { intros s3 S3 G3. exact (Hinst rs1 rd st2 s3 (HIs3 s3 S3) (proj1 (Hrel2 s3 S3 G3)) Hc2 (Hsm3 s3 S3) (Hstab rs1 st st2 Hoth (Hpre rs1 Hrs1))). }
    destruct (spec_step_gen2 s W Hleak
                (fun s3 S3 G3 => match Hex s3 S3 G3 with ex_intro _ st' (ex_intro _ s' (conj _ (conj E _))) =>
                   ex_intro _ s' (eq_trans (f_equal (fun i => exec_free (Execute.execute i) s3) Hdc) E) end) Hg Hx HlW)
      as (s3 & s4 & s5 & S3 & G3 & E4 & E5 & R1 & R2 & R3 & R4 & R5 & R6).
    destruct (Hex s3 S3 G3) as (st' & s' & Rs & Es & Rl & Ii & Pp & fPC & fNP & fMS & fMI & fspc & fsnpc & fmode & fmem & fxa).
    assert (Es': exec_free (Execute.execute (decode RV32IM (uint W))) s3 = ONormal tt s') by (rewrite Hdc; exact Es).
    assert (Es4: ONormal tt s4 = ONormal tt s') by exact (eq_trans (eq_sym E4) Es').
    injection Es4 as Hs4. subst s4.
    assert (Rx: run (execute (CSRReg (subrange_vec_dec W 31 20, rs1, rd, op))) st2 = Some (RETIRE_SUCCESS, st')).
    { rewrite Hcsrw. rewrite execute_CSRReg_dispatch. exact Rs. }
    destruct (run_tail_csr W st1 st' (CSRReg (subrange_vec_dec W 31 20, rs1, rd, op)) ltac:(reflexivity)
                (fun st => Hdec W st HkW) Hlp1 Rx) as (st3 & Rt & F3 & P3 & M3).
    exists st3, s5.
    refine (conj _ _).
    { unfold sail_step. unfold bind0. rewrite runm_bind. rewrite (run_to_runm sail_pro st st1 tt mem Hpro). cbv iota beta.
      rewrite runm_bind, Hrun. unfold ext_fetch_hook. cbv iota beta.
      rewrite (run_to_runm (sail_tail W) st1 st3 tt mem Rt). reflexivity. }
    refine (conj E5 _).
    assert (Hps': prot_same st' st3).
    { intros r Hr. apply F3; [intro Hq; apply not_prot_PC; rewrite <- Hq; exact Hr | intro Hq; apply not_prot_minstret; rewrite <- Hq; exact Hr]. }
    pose proof (Hrel2 s3 S3 G3) as Rel2.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    - split.
      + intros i Hi. rewrite (F3 _ (xreg_ne_PC i Hi) (xreg_ne_minstret i)). rewrite (proj1 Rl i Hi). unfold sgetr. rewrite R1. reflexivity.
      + rewrite P3, fNP, (proj2 Rel2), R2, fsnpc. reflexivity.
    - rewrite R3, R2. reflexivity.
    - rewrite R4. exact (invM_noncsr st' st3 _ Hps' Ii).
    - rewrite R5, fmode. exact (Hsm3 s3 S3).
    - rewrite (F3 cur_privilege ltac:(discriminate) ltac:(discriminate)). exact Pp.
    - exists b. split; [exact Hpro|]. rewrite M3, fMI, fMS. unfold st2. rewrite !supd_other by discriminate. unfold st1. rewrite supd_same. rewrite supd_other by discriminate. reflexivity.
  Qed.
End S.
