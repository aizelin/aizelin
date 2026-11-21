(** * Le pas de LW en mode Machine

    Même schéma que [SailStepA.sail_step_compute_M] (transcription à la main de [try_step], omissions, hypothèse [elp], [minstret] : voir ce fichier) pour un mot [lw rd, imm(rs1)] lu par le fetch :
    [sail_step_lw_M].  L'exécution de Sail lit la mémoire ([runm]) ; son état final est explicite ([runm_lw_explicit] : [sset st (ridx rd) data], mémoire inchangée), ce qui donne [nextPC]
    inchangé ; côté spécification, le chargement qui réussit ne change ni [pc], ni [nextPc], ni la mémoire ([SailStepSpecMem]).  Hypothèses propres : celles de [InvM_decexec_LW_M]
    (adresse alignée, région PMA lisible, [pmp_gate] en exécution, [load_Z] réussi, [MPRV] nul), regroupées en [lw_hyp].

    NON énoncé : la valeur de [minstret] après le pas (voir [SailStepMinstret]).  Les autres accès (LB, LH, LBU, LHU) se traitent de même (non faits) ; SW : [SailStepSW].

    Axiomes : ceux de [SailDecExecD] et [SailStepA]. *)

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
Require processor.PmpSpec.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode Aizelin.Sail.SailDecodeZLemmas
  Aizelin.Sail.SailExec Aizelin.Sail.SailDecodeZMem Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemMachL4 Aizelin.Sail.SailFullMem Aizelin.Sail.SailDec_LW
  Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailHiOff
  Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailCsrInstCfg Aizelin.Sail.SailPmpAllowM Aizelin.Sail.SailInvMem Aizelin.Sail.SailInvMemP Aizelin.Sail.SailEquivMemP
  Aizelin.Sail.SailDecExecA Aizelin.Sail.SailDecExecD
  Aizelin.Sail.SailStepSpec Aizelin.Sail.SailStepSpecRun Aizelin.Sail.SailStepSpecMem Aizelin.Sail.SailFetchLinkM Aizelin.Sail.SailStepA.
Import Defs.
Local Open Scope Z_scope.

Lemma runm_bind0 {E A} (m: monad E unit) (n: monad E A) ms :
  runm (m >> n) ms = match runm m ms with Some (_, ms') => runm n ms' | None => None end.
Proof. unfold bind0. rewrite runm_bind. reflexivity. Qed.

Lemma runm_tail_gen (w: mword 32) (st1 st': sstate) (mem: pmem) (ast: instruction) :
  is_lpad_instruction ast = false ->
  (forall st: sstate, run (encdec_backwards w) st = Some (ast, st)) ->
  eq_vec (st1 elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
  runm (encdec_backwards w >>= fun i => execute i) (supd st1 nextPC (add_vec_int (st1 PC) 4), mem) = Some (RETIRE_SUCCESS, (st', mem)) ->
  exists st3, runm (sail_tail w) (st1, mem) = Some (tt, (st3, mem)) /\ (forall r: register, r <> PC -> r <> minstret -> st3 r = st' r) /\ st3 PC = st' nextPC.
Proof.
  intros Hl Hd Hlp R.
  rewrite runm_bind, (run_to_runm _ _ _ _ mem (Hd _)) in R. cbv iota beta in R.
  rewrite runm_sail_tail. cbn [fst]. unfold sail_tail_core, ext_decode. rewrite runm_bind, (run_to_runm _ _ _ _ mem (Hd st1)). cbv iota beta.
  assert (Eand: run (and_boolM (is_landing_pad_expected tt) (returnM (negb (is_lpad_instruction ast)))) st1 = Some (false, st1)).
  { unfold and_boolM. rewrite run_bind, (run_elp _ Hlp). cbv iota beta. reflexivity. }
  rewrite runm_bind, (run_to_runm _ _ _ _ mem Eand). cbv iota beta.
  rewrite runm_bind0, (run_to_runm _ _ _ _ mem (run_setnext st1)). cbv iota beta.
  rewrite runm_bind, R. unfold RETIRE_SUCCESS. cbv iota beta.
  rewrite runm_bind, (run_to_runm _ _ _ _ mem (run_ret _ st')). cbv iota beta.
  rewrite runm_bind0, (run_to_runm _ _ _ _ mem (run_tick st')).
  destruct (run_minstret (supd st' PC (st' nextPC))) as (st3 & E3 & F3 & M3).
  rewrite (run_to_runm _ _ _ _ mem E3). exists st3. split; [reflexivity|]. split.
  - intros r H1 H2. rewrite (F3 r H2). apply supd_other. exact (not_eq_sym H1).
  - rewrite (F3 PC ltac:(discriminate)). apply supd_same.
Qed.

Lemma dec_LW_ast (w: mword 32) : known w 0x707F 0x2003 ->
  exists ast, is_lpad_instruction ast = false /\ forall st: sstate, run (encdec_backwards w) st = Some (ast, st).
Proof. intros Hk. eexists; split; [|intros st; exact (dec_LW w st Hk)]; reflexivity. Qed.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  (** L'exécution de [LW] côté Sail, état final explicite. *)
  Lemma runm_lw_explicit (w: mword 32) (st: sstate) (mem: pmem) (s: MPrivMachine) (reg: PMA_Region) :
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let rd := Regidx (subrange_vec_dec w 11 7) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    known w 0x707F 0x2003 -> InvM st (mpcsrs s) -> st cur_privilege = Machine ->
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false ->
    uint va mod 4 = 0 -> pmp_hi_off st ->
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg ->
    (reg.(PMA_Region_attributes)).(PMA_readable) = true ->
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true -> st htif_tohost_base = None ->
    exists data: mword (8 * 4), runm (encdec_backwards w >>= fun i => execute i) (st, mem) = Some (RETIRE_SUCCESS, (sset st (ridx rd) data, mem)).
  Proof.
    intros imm rs1 rd off va Hk HI Hc Hm Hal Hhi Hma Hr Hpal Hh.
    pose proof (inv_pmp st _ (proj1 HI)) as Hpmp. pose proof (unlocked4_of_rel st _ (csr_rel_P_of_N st _ (proj1 (proj1 HI)))) as Hun.
    assert (Hhp: run (pmpCheck (Physaddr (zero_extend' 34 va)) 4 (Load Data) Machine) st = Some (None, st)).
    { refine (hp_M st _ 4 (Load Data) Spec.Machine.Load _ _ _ _ _ Hpmp Hun Hhi _ _ _).
      - right; right; reflexivity.
      - rewrite uint_zext34. exact Hal.
      - left; reflexivity. }
    destruct (runm_execute_LW_P imm rs1 rd st mem reg Hc Hm Hal Hhp Hma Hr Hpal Hh) as (data & _ & R).
    exists data. rewrite runm_bind, (run_to_runm _ _ _ _ mem (dec_LW w st Hk)). cbv iota beta. rewrite execute_LOAD_dispatch. exact R.
  Qed.
  Lemma sset_nextPC (st: sstate) (n: Z) (v: mword 32) : sset st n v nextPC = st nextPC.
  Proof.
    unfold sset. destruct (Z.eqb n 0); [reflexivity|]. apply supd_other. exact (not_eq_sym (xreg_ne nextPC n (or_intror (or_introl eq_refl)))).
  Qed.

  Definition lw_hyp (w: mword 32) (st: sstate) (s: MPrivMachine) (reg: PMA_Region) (zl: Z) : Prop :=
    let imm := subrange_vec_dec w 31 20 in
    let rs1 := Regidx (subrange_vec_dec w 19 15) in
    let off := sign_extend' 32 imm in
    let va := add_vec (sget st (ridx rs1)) off in
    let addr := Zmod.add (sgetr s (ridx rs1)) (Zmod.of_Z (2 ^ 32) (sint imm)) in
    known w 0x707F 0x2003 /\
    eq_vec (_get_Mstatus_MPRV (st mstatus)) (('b"1") : mword 1) = false /\
    uint va mod 4 = 0 /\
    matching_pma_region (st pma_regions) (Physaddr (zero_extend' 34 va)) 4 = Some reg /\
    (reg.(PMA_Region_attributes)).(PMA_readable) = true /\
    is_aligned_paddr (Physaddr (zero_extend' 34 va)) 4 = true /\
    pmp_gate Execute s.(mpcsrs) s.(mpmode) (ld_access Execute) (regToZ_unsigned addr) 4 = true /\
    @coqutil.Map.Memory.load_Z 32 _ (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) addr 4 = Some zl.

  Theorem sail_step_lw_M (st: sstate) (mem: pmem) (s: MPrivMachine) (reg1 reg2 reg: PMA_Region) (z zl: Z) :
    InvM st (mpcsrs s) -> rel st s -> @mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = Machine -> uint (st PC) mod 4 = 0 -> st htif_tohost_base = None -> pmp_hi_off st ->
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
    z mod 4 = 3 ->
    (forall w: mword 32, uint w = z -> lw_hyp w st s reg zl) ->
    eq_vec (st elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
    exists st'' s'', runm sail_step (st, mem) = Some (tt, (st'', mem))
      /\ exec_free (run1 RV32IM) s = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine).
  Proof.
    intros HI Hrel Hmr Hc Ha Hh Hhi Hm1 Hr1 Hal1 Hm2 Hr2 Hal2 Hg Hx Hl Hsn Hz3 Hlw Hlp.
    destruct (run_pro st) as (b & Hpro). set (st1 := supd st minstret_increment b) in *.
    assert (Hps1: prot_same st st1) by exact (prot_same_supd st minstret_increment b not_prot_minstret_increment).
    assert (HI1: InvM st1 (mpcsrs s)) by exact (invM_noncsr st st1 _ Hps1 HI).
    assert (Hrel1: rel st1 s) by (apply rel_supd; [exact Hrel | discriminate | intros i; apply xreg_ne; left; reflexivity]).
    assert (Hmisa: st1 misa = misa_coeur) by exact (InvM_misa _ _ HI1).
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
    pose proof (Hlw W Hz) as HlwW. unfold lw_hyp in HlwW.
    destruct HlwW as (HkW & HmprvW & HalW & HmaW & HrW & HpalW & HgW & HlW0).
    assert (HlW: Memory.load_Z (width := 32) (getMem (MetricRiscvMachine.getMachine (mpbase s))) (spc s) 4 = Some (uint W)) by exact (eq_trans Hl (f_equal Some (eq_sym Hz))).
    set (st2 := supd st1 nextPC (add_vec_int (st1 PC) 4)).
    assert (Hps2: prot_same st1 st2) by exact (prot_same_supd st1 nextPC _ not_prot_nextPC).
    assert (Hps12: prot_same st st2) by exact (prot_same_trans _ _ _ Hps1 Hps2).
    assert (Hsg: forall n, sget st2 n = sget st n).
    { intros n. unfold sget. destruct (Z.eqb n 0); [reflexivity|]. unfold st2, st1.
      rewrite (supd_other _ nextPC _ (R_bitvector_32 (xreg n)) (xreg_ne _ n (or_intror (or_introl eq_refl)))).
      rewrite (supd_other _ minstret_increment _ (R_bitvector_32 (xreg n)) (xreg_ne _ n (or_introl eq_refl))). reflexivity. }
    assert (Hoth: forall r: register, r <> nextPC -> r <> minstret_increment -> st2 r = st r).
    { intros r H1 H2. unfold st2, st1. rewrite (supd_other _ nextPC _ r (not_eq_sym H1)). apply supd_other. exact (not_eq_sym H2). }
    assert (Hc2: st2 cur_privilege = Machine) by (rewrite (Hoth cur_privilege ltac:(discriminate) ltac:(discriminate)); exact Hc).
    assert (Hh2: st2 htif_tohost_base = None) by (rewrite (Hoth htif_tohost_base ltac:(discriminate) ltac:(discriminate)); exact Hh).
    assert (Hmpr2: eq_vec (_get_Mstatus_MPRV (st2 mstatus)) (('b"1") : mword 1) = false) by (rewrite (Hoth mstatus ltac:(discriminate) ltac:(discriminate)); exact HmprvW).
    assert (Hma2: matching_pma_region (st2 pma_regions) (Physaddr (zero_extend' 34 (add_vec (sget st2 (ridx (Regidx (subrange_vec_dec W 19 15)))) (sign_extend' 32 (subrange_vec_dec W 31 20))))) 4 = Some reg).
    { rewrite Hsg, (Hoth pma_regions ltac:(discriminate) ltac:(discriminate)). exact HmaW. }
    assert (HalL: uint (add_vec (sget st2 (ridx (Regidx (subrange_vec_dec W 19 15)))) (sign_extend' 32 (subrange_vec_dec W 31 20))) mod 4 = 0) by (rewrite Hsg; exact HalW).
    assert (Hpal2: is_aligned_paddr (Physaddr (zero_extend' 34 (add_vec (sget st2 (ridx (Regidx (subrange_vec_dec W 19 15)))) (sign_extend' 32 (subrange_vec_dec W 31 20))))) 4 = true) by (rewrite Hsg; exact HpalW).
    assert (Hhi2: pmp_hi_off st2) by exact (hi_off_prot_same st st2 Hps12 Hhi).
    assert (Hmisa2: st2 misa = misa_coeur) by (unfold st2; rewrite supd_other by discriminate; exact Hmisa).
    destruct (dec_LW_ast W HkW) as (ast & Hl' & Hd).
    assert (Hlp1: eq_vec (st1 elp) (landing_pad_bits_backwards LP_EXPECTED) = false) by (unfold st1; rewrite supd_other by discriminate; exact Hlp).
    assert (Hrel2: forall s3, same5 s s3 -> sregs s3 = sregs s -> rel st2 s3).
    { intros s3 S3 G3. apply rel_supd; [exact (rel_same st1 s s3 Hrel1 S3 G3) | discriminate | intros i; apply xreg_ne; right; left; reflexivity]. }
    assert (HIs3: forall s3, same5 s s3 -> InvM st2 (mpcsrs s3)).
    { intros s3 (_ & _ & A3 & _). rewrite A3. exact (invM_noncsr st st2 _ Hps12 HI). }
    assert (Hspec3: forall s3, same5 s s3 -> sregs s3 = sregs s ->
      pmp_gate Execute s3.(mpcsrs) s3.(mpmode) (ld_access Execute) (regToZ_unsigned (Zmod.add (sgetr s3 (ridx (Regidx (subrange_vec_dec W 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec W 31 20))))) 4 = true
      /\ @coqutil.Map.Memory.load_Z 32 _ (getMem s3.(mpbase).(MetricRiscvMachine.getMachine)) (Zmod.add (sgetr s3 (ridx (Regidx (subrange_vec_dec W 19 15)))) (Zmod.of_Z (2 ^ 32) (sint (subrange_vec_dec W 31 20)))) 4 = Some zl
      /\ @mrel Mem mem (getMem s3.(mpbase).(MetricRiscvMachine.getMachine))).
    { intros s3 (A1 & A2 & A3 & A4 & A5 & A6) G3. unfold sgetr. rewrite G3. rewrite A3, A4, A5.
      unfold sgetr in HgW, HlW0. refine (conj HgW (conj HlW0 Hmr)). }
    assert (Hleak: nwfr (LeakageOfInstr.leakage_of_instr getRegister (decode RV32IM (uint W)))) by (rewrite (rdec_LW (uint W) HkW); exact (nwfr_leak_lw _ _ _)).
    destruct (spec_step_gen2 s W Hleak
                (fun s3 S3 G3 => match Hspec3 s3 S3 G3 with
                                 | conj Hg3 (conj Hl3 Hm3) =>
                                   match InvM_decexec_LW_M W st2 mem s3 reg zl HkW (Hrel2 s3 S3 G3) Hm3 Hc2 Hmpr2 HalL Hhi2 Hma2 HrW Hpal2 Hh2 Hg3 Hl3 (HIs3 s3 S3) with
                                   | ex_intro _ st' (ex_intro _ s4' (conj _ (conj E _))) => ex_intro _ s4' E end end) Hg Hx HlW)
      as (s3 & s4 & s5 & S3 & G3 & E4 & E5 & R1 & R2 & R3 & R4 & R5 & R6).
    destruct (Hspec3 s3 S3 G3) as (Hg3 & Hl3 & Hm3).
    pose proof (HIs3 s3 S3) as HI3.
    destruct (InvM_decexec_LW_M W st2 mem s3 reg zl HkW (Hrel2 s3 S3 G3) Hm3 Hc2 Hmpr2 HalL Hhi2 Hma2 HrW Hpal2 Hh2 Hg3 Hl3 HI3) as (st' & s4' & R & E & Rel & Mm & HI').
    assert (Es: ONormal tt s4 = ONormal tt s4') by exact (eq_trans (eq_sym E4) E).
    injection Es as Hs4. subst s4'.
    assert (Fr: same5 s3 s4).
    { refine (exec_free_nwfm (Execute.execute (decode RV32IM (uint W))) s3 tt s4 _ E4). rewrite (rdec_LW (uint W) HkW). exact (nwfm_lw _ _ _). }
    destruct (runm_lw_explicit W st2 mem s3 reg HkW HI3 Hc2 Hmpr2 HalL Hhi2 Hma2 HrW Hpal2 Hh2) as (data & R').
    assert (Hst': Some (RETIRE_SUCCESS, (st', mem)) = Some (RETIRE_SUCCESS, (sset st2 (ridx (Regidx (subrange_vec_dec W 11 7))) data, mem))) by exact (eq_trans (eq_sym R) R').
    assert (Hst: st' = sset st2 (ridx (Regidx (subrange_vec_dec W 11 7))) data) by congruence.
    assert (Hnp: st' nextPC = st2 nextPC) by (rewrite Hst; apply sset_nextPC).
    destruct (runm_tail_gen W st1 st' mem ast Hl' Hd Hlp1 R) as (st3 & Rt & F3 & P3).
    exists st3, s5.
    refine (conj _ _).
    { unfold sail_step. unfold bind0. rewrite runm_bind. rewrite (run_to_runm sail_pro st st1 tt mem Hpro). cbv iota beta.
      rewrite runm_bind, Hrun. unfold ext_fetch_hook. cbv iota beta. exact Rt. }
    refine (conj E5 _).
    destruct S3 as (A1 & A2 & A3 & A4 & A5 & A6). destruct Fr as (B1 & B2 & B3 & B4 & B5 & B6).
    assert (Hps': prot_same st' st3).
    { intros r Hr. apply F3; [intro Hq; apply not_prot_PC; rewrite <- Hq; exact Hr | intro Hq; apply not_prot_minstret; rewrite <- Hq; exact Hr]. }
    refine (conj _ (conj _ (conj _ _))).
    - split.
      + intros i Hi. rewrite (F3 _ (xreg_ne_PC i Hi) (xreg_ne_minstret i)). rewrite (proj1 Rel i Hi). unfold sgetr. rewrite R1. reflexivity.
      + rewrite P3, Hnp. unfold st2. rewrite supd_same. unfold st1 at 1. rewrite supd_other by discriminate. rewrite (proj2 Hrel). rewrite add_vec_int_to_mw.
        rewrite R2, B2, A2, Hsn. reflexivity.
    - rewrite R3, R2. reflexivity.
    - rewrite R4. exact (invM_noncsr st' st3 _ Hps' HI').
    - rewrite R6, B5, A5. reflexivity.
  Qed.

End S.
