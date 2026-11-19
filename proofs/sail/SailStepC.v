(** * Le pas de la famille FENCE, FENCE.TSO et FENCE.I en mode Machine

    Même schéma que [SailStepA.sail_step_compute_M] (voir ce fichier pour la transcription à la main de [try_step], ses omissions, l'hypothèse [elp] et [minstret]) : [sail_step_fence_M]
    énonce, pour un mot de [fam_fence] lu par le fetch, que [sail_step] (interprété par [runmB] : la barrière n'a pas d'effet) et [exec_free (run1 RV32IM)] aboutissent à des états en
    relation qui conservent [InvM], le pc avançant de 4.  La barrière ne change aucun registre : l'état après [execute] est celui d'avant (côté Sail et côté spécification), ce qui
    dispense du cadre de [nextPC] de la famille de calcul.

    Axiomes : ceux de [SailStepA], [SailDecExecC] et [SailFence]. *)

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
  Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailHiOff
  Aizelin.Sail.SailFence Aizelin.Sail.SailDecFence Aizelin.Sail.SailFullFence Aizelin.Sail.SailDecExecC Aizelin.Sail.SailDecExecA
  Aizelin.Sail.SailStepSpec Aizelin.Sail.SailStepSpecRun Aizelin.Sail.SailFetchLinkM Aizelin.Sail.SailStepRunB Aizelin.Sail.SailStepA.
Import Defs.
Local Open Scope Z_scope.

Lemma dec_fence (w: mword 32) : fam_fence w ->
  exists ast, is_lpad_instruction ast = false /\ (forall st: sstate, run (encdec_backwards w) st = Some (ast, st))
    /\ (forall st: sstate, runB (execute ast) st = Some (RETIRE_SUCCESS, st)).
Proof.
  intros Hw. destruct Hw as [[Hk Hne]|[Hk|Hk]].
  - refine (ex_intro _ _ (conj _ (conj (fun st => dec_FENCE w st Hk Hne) _))); [reflexivity | intros st; rewrite execute_FENCE_dispatch; apply runB_execute_FENCE].
  - refine (ex_intro _ _ (conj _ (conj (fun st => dec_FENCE_TSO w st Hk) _))); [reflexivity | intros st; rewrite execute_FENCE_TSO_dispatch; apply runB_execute_FENCE_TSO].
  - refine (ex_intro _ _ (conj _ (conj (fun st => dec_FENCEI w st Hk) _))); [reflexivity | intros st; rewrite execute_FENCEI_dispatch; apply runB_execute_FENCEI].
Qed.

Lemma runB_pro (st: sstate) : exists b, runB sail_pro st = Some (tt, supd st minstret_increment b).
Proof. destruct (run_pro st) as (b & H). exists b. exact (run_runB _ _ _ H). Qed.

Lemma runB_sail_tail (w: mword 32) (st: sstate) : runB (sail_tail w) st = runB (sail_tail_core (st cur_privilege) w) st.
Proof. unfold sail_tail. rewrite runB_bind. reflexivity. Qed.

Lemma runB_tail (w: mword 32) (st1: sstate) :
  fam_fence w -> eq_vec (st1 elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
  exists st3, runB (sail_tail w) st1 = Some (tt, st3)
    /\ (forall r: register, r <> PC -> r <> minstret -> st3 r = supd st1 nextPC (add_vec_int (st1 PC) 4) r)
    /\ st3 PC = add_vec_int (st1 PC) 4
    /\ st3 minstret = (if st1 minstret_increment then add_vec_int (st1 minstret) 1 else st1 minstret).
Proof.
  intros Hw Hlp.
  destruct (dec_fence w Hw) as (ast & Hl & Hd & Hx).
  rewrite runB_sail_tail. unfold sail_tail_core, ext_decode. rewrite runB_bind, (run_runB _ _ _ (Hd st1)). cbv iota beta.
  assert (Eand: runB (and_boolM (is_landing_pad_expected tt) (returnM (negb (is_lpad_instruction ast)))) st1 = Some (false, st1)).
  { apply run_runB. unfold and_boolM. rewrite run_bind, (run_elp _ Hlp). cbv iota beta. reflexivity. }
  rewrite runB_bind, Eand. cbv iota beta.
  rewrite runB_bind0, (run_runB _ _ _ (run_setnext st1)). cbv iota beta.
  rewrite runB_bind, (Hx _). unfold RETIRE_SUCCESS. cbv iota beta.
  rewrite runB_bind, runB_ret. cbv iota beta.
  rewrite runB_bind0, (run_runB _ _ _ (run_tick _)).
  destruct (run_minstret (supd (supd st1 nextPC (add_vec_int (st1 PC) 4)) PC ((supd st1 nextPC (add_vec_int (st1 PC) 4)) nextPC))) as (st3 & E3 & F3 & M3).
  rewrite (run_runB _ _ _ E3). exists st3. split; [reflexivity|]. split; [|split].
  - intros r H1 H2. rewrite (F3 r H2). apply supd_other. exact (not_eq_sym H1).
  - rewrite (F3 PC ltac:(discriminate)). rewrite (supd_same _ (R_bitvector_32 PC) _). rewrite (supd_same _ (R_bitvector_32 nextPC) _). reflexivity.
  - rewrite M3. rewrite (supd_other _ PC _ minstret_increment ltac:(discriminate)), (supd_other _ PC _ minstret ltac:(discriminate)).
    rewrite (supd_other _ nextPC _ minstret_increment ltac:(discriminate)), (supd_other _ nextPC _ minstret ltac:(discriminate)). reflexivity.
Qed.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Lemma spec_fence_exec (w: mword 32) (s: MPrivMachine) : fam_fence w ->
    exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s.
  Proof.
    intros Hw. destruct Hw as [[Hk Hne]|[Hk|Hk]].
    - rewrite (rdec_FENCE (uint w) Hk). reflexivity.
    - rewrite (rdec_FENCE (uint w) (known_tso w Hk)). reflexivity.
    - rewrite (rdec_FENCEI (uint w) Hk). reflexivity.
  Qed.

  Lemma nwf_leak_fence (w: mword 32) : fam_fence w -> nwfr (LeakageOfInstr.leakage_of_instr getRegister (decode RV32IM (uint w))).
  Proof.
    intros Hw. destruct Hw as [[Hk Hne]|[Hk|Hk]].
    - rewrite (rdec_FENCE (uint w) Hk). cbn; nwfi.
    - rewrite (rdec_FENCE (uint w) (known_tso w Hk)). cbn; nwfi.
    - rewrite (rdec_FENCEI (uint w) Hk). cbn; nwfi.
  Qed.

  Theorem sail_step_fence_M (st: sstate) (mem: pmem) (s: MPrivMachine) (reg1 reg2: PMA_Region) (z: Z) :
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
    (forall w: mword 32, uint w = z -> fam_fence w) ->
    eq_vec (st elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
    exists st'' s'', runmB sail_step (st, mem) = Some (tt, (st'', mem))
      /\ exec_free (run1 RV32IM) s = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine)
      /\ exists b, run sail_pro st = Some (tt, supd st minstret_increment b)
           /\ st'' minstret = (if b then add_vec_int (st minstret) 1 else st minstret).
  Proof.
    intros HI Hrel Hmr Hc Ha Hh Hhi Hm1 Hr1 Hal1 Hm2 Hr2 Hal2 Hg Hx Hl Hsn Hz3 Hfam Hlp.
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
    pose proof (Hfam W Hz) as HfW.
    assert (HlW: Memory.load_Z (width := 32) (getMem (MetricRiscvMachine.getMachine (mpbase s))) (spc s) 4 = Some (uint W)) by exact (eq_trans Hl (f_equal Some (eq_sym Hz))).
    destruct (spec_step_gen s W (nwf_leak_fence W HfW)
                (fun s3 => ex_intro _ s3 (conj (spec_fence_exec W s3 HfW) (same5_refl s3))) Hg Hx HlW)
      as (s3 & s4 & s5 & S3 & G3 & E4 & S34 & E5 & R1 & R2 & R3 & R4 & R5 & R6).
    assert (Es: ONormal tt s4 = ONormal tt s3) by exact (eq_trans (eq_sym E4) (spec_fence_exec W s3 HfW)).
    injection Es as Hs43. subst s4.
    assert (Hlp1: eq_vec (st1 elp) (landing_pad_bits_backwards LP_EXPECTED) = false) by (unfold st1; rewrite supd_other by discriminate; exact Hlp).
    destruct (runB_tail W st1 HfW Hlp1) as (st3 & Rt & F3 & P3 & Mi3).
    set (st2 := supd st1 nextPC (add_vec_int (st1 PC) 4)).
    assert (Hps2: prot_same st1 st2) by exact (prot_same_supd st1 nextPC _ not_prot_nextPC).
    assert (Hrel2: rel st2 s3).
    { apply rel_supd; [exact (rel_same st1 s s3 Hrel1 S3 G3) | discriminate | intros i; apply xreg_ne; right; left; reflexivity]. }
    assert (Hcs3: mpcsrs s3 = mpcsrs s) by (destruct S3 as (_ & _ & X & _); exact X).
    assert (HI2: InvM st2 (mpcsrs s3)) by (rewrite Hcs3; exact (invM_noncsr st1 st2 _ Hps2 HI1)).
    exists st3, s5.
    refine (conj _ _).
    { unfold sail_step. unfold bind0. rewrite runmB_bind.
      rewrite (runB_to_runmB sail_pro st st1 tt mem (run_runB _ _ _ Hpro)). cbv iota beta.
      rewrite runmB_bind, (runm_to_runmB _ _ _ _ Hrun). unfold ext_fetch_hook. cbv iota beta.
      rewrite (runB_to_runmB (sail_tail W) st1 st3 tt mem Rt). reflexivity. }
    refine (conj E5 _).
    destruct S3 as (A1 & A2 & A3 & A4 & A5 & A6).
    assert (Hps3: prot_same st2 st3).
    { intros r Hr. apply F3; [intro Hq; apply not_prot_PC; rewrite <- Hq; exact Hr | intro Hq; apply not_prot_minstret; rewrite <- Hq; exact Hr]. }
    unfold st2 in *.
    refine (conj _ (conj _ (conj _ _))).
    - split.
      + intros i Hi. rewrite (F3 _ (xreg_ne_PC i Hi) (xreg_ne_minstret i)). rewrite (proj1 Hrel2 i Hi). unfold sgetr. rewrite R1. reflexivity.
      + rewrite P3. unfold st1 at 1. rewrite supd_other by discriminate. rewrite (proj2 Hrel). rewrite add_vec_int_to_mw.
        rewrite R2, A2, Hsn. reflexivity.
    - rewrite R3, R2. reflexivity.
    - rewrite R4. exact (invM_noncsr st2 st3 _ Hps3 HI2).
    - split; [rewrite R6, A5; reflexivity|].
      exists b. split; [exact Hpro|].
      rewrite Mi3. unfold st1. rewrite supd_same, (supd_other st minstret_increment b minstret ltac:(discriminate)). reflexivity.
  Qed.
End S.
