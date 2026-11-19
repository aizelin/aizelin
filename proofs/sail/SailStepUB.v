(** * Le pas de les branchements, JAL et JALR en mode Utilisateur (engendré par scripts/sail-gen-step-u.py B)

    Même énoncé que [SailStepB.sail_step_jump_M] (voir ce fichier : transcription à la main de [try_step], omissions, hypothèse [elp], [minstret]) pour les branchements, JAL et JALR, avec le lien de fetch de
    [SailFetchLinkU.fetch_link_U] : privilège [User] des deux côtés, [pmp_gate Fetch] de la spécification (PMP acceptante pour le fetch) à la place de [pmp_hi_off].

    Axiomes : ceux de [SailStepB] et de [SailFetchLinkU]. *)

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
  Aizelin.Sail.SailExec Aizelin.Sail.SailEquivJump Aizelin.Sail.SailEquivJump2 Aizelin.Sail.SailSpecJump Aizelin.Sail.SailSpecJump2 Aizelin.Sail.SailJump Aizelin.Sail.SailJalrBits Aizelin.Sail.SailJumpBridge
  Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailHiOff
  Aizelin.Sail.SailDec_BEQ Aizelin.Sail.SailDec_BNE Aizelin.Sail.SailDec_BLT Aizelin.Sail.SailDec_BGE Aizelin.Sail.SailDec_BLTU Aizelin.Sail.SailDec_BGEU Aizelin.Sail.SailDec_JAL Aizelin.Sail.SailDec_JALR
  Aizelin.Sail.SailDecExecA Aizelin.Sail.SailDecExecB
  Aizelin.Sail.SailStepSpec Aizelin.Sail.SailStepSpecRun Aizelin.Sail.SailFetchLinkM Aizelin.Sail.SailStepA.
Import Defs.
Local Open Scope Z_scope.
Require Import Aizelin.Sail.SailFetchLinkU Aizelin.Sail.SailStepB.
Import Defs.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).
  Local Notation rel2 := (@rel2 Mem Registers).

  Theorem sail_step_jump_U (st: sstate) (mem: pmem) (s: MPrivMachine) (reg1 reg2: PMA_Region) (z: Z) :
    InvM st (mpcsrs s) -> rel st s -> @mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User -> s.(mpmode) = Spec.Machine.User -> uint (st PC) mod 4 = 0 -> st htif_tohost_base = None ->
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
    (forall w: mword 32, uint w = z -> fam_jump w) ->
    (forall w: mword 32, uint w = z -> jump_hyp w st) ->
    eq_vec (st elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
    exists st'' s'', runm sail_step (st, mem) = Some (tt, (st'', mem))
      /\ exec_free (run1 RV32IM) s = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'').
  Proof.
    intros HI Hrel Hmr Hc Hsm Ha Hh Hm1 Hr1 Hal1 Hm2 Hr2 Hal2 Hg Hx Hl Hsn Hz3 Hfam Hhyp Hlp.
    destruct (run_pro st) as (b & Hpro). set (st1 := supd st minstret_increment b) in *.
    assert (Hps1: prot_same st st1) by exact (prot_same_supd st minstret_increment b not_prot_minstret_increment).
    assert (HI1: InvM st1 (mpcsrs s)) by exact (invM_noncsr st st1 _ Hps1 HI).
    assert (Hrel1: rel st1 s) by (apply rel_supd; [exact Hrel | discriminate | intros i; apply xreg_ne; left; reflexivity]).
    assert (Hmisa: st1 misa = misa_coeur) by exact (InvM_misa _ _ HI1).
    destruct (fetch_link_U st1 mem s reg1 reg2 z HI1 Hrel1 Hmr) as (ilo & ihi & Hrun & Hz & _);
      [ unfold st1; rewrite supd_other by discriminate; exact Hc
      | exact Hsm
      | unfold st1; rewrite supd_other by discriminate; exact Ha
      | unfold st1; rewrite supd_other by discriminate; exact Hh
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
    pose proof (Hhyp W Hz) as HhW.
    assert (HlW: Memory.load_Z (width := 32) (getMem (MetricRiscvMachine.getMachine (mpbase s))) (spc s) 4 = Some (uint W)) by exact (eq_trans Hl (f_equal Some (eq_sym Hz))).
    set (st2 := supd st1 nextPC (add_vec_int (st1 PC) 4)).
    assert (Hps2: prot_same st1 st2) by exact (prot_same_supd st1 nextPC _ not_prot_nextPC).
    assert (Hsg: forall n, sget st2 n = sget st n).
    { intros n. unfold sget. destruct (Z.eqb n 0); [reflexivity|]. unfold st2, st1.
      rewrite (supd_other _ nextPC _ (R_bitvector_32 (xreg n)) (xreg_ne _ n (or_intror (or_introl eq_refl)))).
      rewrite (supd_other _ minstret_increment _ (R_bitvector_32 (xreg n)) (xreg_ne _ n (or_introl eq_refl))). reflexivity. }
    assert (HhW2: jump_hyp W st2).
    { refine (jump_hyp_same W st st2 Hsg _ HhW). unfold st2, st1. rewrite !supd_other by discriminate. reflexivity. }
    assert (Hmisa2: st2 misa = misa_coeur) by (unfold st2; rewrite supd_other by discriminate; exact Hmisa).
    destruct (dec_jump W HfW) as (ast & Hl' & Hd).
    assert (Hlp1: eq_vec (st1 elp) (landing_pad_bits_backwards LP_EXPECTED) = false) by (unfold st1; rewrite supd_other by discriminate; exact Hlp).
    (* Hex : l'exécution côté spécification, à n'importe quel état d'entrée de [execute] *)
    assert (Hrel2: forall s3, same5 s s3 -> sregs s3 = sregs s -> rel2 st2 s3).
    { intros s3 S3 G3. split.
      - apply rel_supd; [exact (rel_same st1 s s3 Hrel1 S3 G3) | discriminate | intros i; apply xreg_ne; right; left; reflexivity].
      - destruct S3 as (A1 & A2 & _). unfold st2. rewrite supd_same. rewrite A2, Hsn. rewrite <- add_vec_int_to_mw.
        unfold st1. rewrite supd_other by discriminate. rewrite (proj2 Hrel). reflexivity. }
    assert (Hsn3: forall s3, same5 s s3 -> snpc s3 = Zmod.add (spc s3) (ZToReg 4)).
    { intros s3 (A1 & A2 & _). rewrite A2, A1, Hsn. reflexivity. }
    assert (HIs3: forall s3, same5 s s3 -> InvM st2 (mpcsrs s3)).
    { intros s3 (_ & _ & A3 & _). rewrite A3. exact (invM_noncsr st1 st2 _ Hps2 HI1). }
    destruct (spec_step_gen2 s W (nwf_leak_jump W HfW)
                (fun s3 S3 G3 => match InvM_decexec_jump W st2 s3 HfW (HIs3 s3 S3) (Hrel2 s3 S3 G3) (Hsn3 s3 S3) HhW2 with
                                 | ex_intro _ st' (ex_intro _ s4' (conj _ (conj E _))) => ex_intro _ s4' E end) Hg Hx HlW)
      as (s3 & s4 & s5 & S3 & G3 & E4 & E5 & R1 & R2 & R3 & R4 & R5 & R6).
    destruct (InvM_decexec_jump W st2 s3 HfW (HIs3 s3 S3) (Hrel2 s3 S3 G3) (Hsn3 s3 S3) HhW2) as (st' & s4' & R & E & Rel2 & HI').
    assert (Es: ONormal tt s4 = ONormal tt s4') by exact (eq_trans (eq_sym E4) E).
    injection Es as Hs4. subst s4'.
    destruct (run_tail_gen W st1 st' ast Hl' (fun st => Hd st) Hlp1 R) as (st3 & Rt & F3 & P3).
    exists st3, s5.
    refine (conj _ _).
    { unfold sail_step. unfold bind0. rewrite runm_bind. rewrite (run_to_runm sail_pro st st1 tt mem Hpro). cbv iota beta.
      rewrite runm_bind, Hrun. unfold ext_fetch_hook. cbv iota beta.
      rewrite (run_to_runm (sail_tail W) st1 st3 tt mem Rt). reflexivity. }
    refine (conj E5 _).
    assert (Hps': prot_same st' st3).
    { intros r Hr. apply F3; [intro Hq; apply not_prot_PC; rewrite <- Hq; exact Hr | intro Hq; apply not_prot_minstret; rewrite <- Hq; exact Hr]. }
    refine (conj _ (conj _ _)).
    - split.
      + intros i Hi. rewrite (F3 _ (xreg_ne_PC i Hi) (xreg_ne_minstret i)). rewrite (proj1 (proj1 Rel2) i Hi). unfold sgetr. rewrite R1. reflexivity.
      + rewrite P3, (proj2 Rel2). rewrite R2. reflexivity.
    - rewrite R3, R2. reflexivity.
    - rewrite R4. exact (invM_noncsr st' st3 _ Hps' HI').
  Qed.
End S.
