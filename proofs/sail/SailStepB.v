(** * Le pas des branchements, de JAL et de JALR en mode Machine

    Même schéma que [SailStepA.sail_step_compute_M] (transcription à la main de [try_step], omissions, hypothèse [elp] : voir ce fichier) pour un mot de [fam_jump] = [fam_branch],
    [fam_jal] ou [fam_jalr] : [sail_step_jump_M].  Hypothèses propres : [jump_hyp] (cible d'un branchement pris, de JAL, de JALR alignée sur 4 : les hypothèses de [InvM_decexec_*] ;
    le saut désaligné n'est pas couvert) et [snpc s = spc s + 4].  Le pas de Sail écrit [nextPC] avant [execute] ; l'exécution d'un saut pris le remplace par la cible, que
    [tick_pc] recopie dans [PC] ; côté spécification, [setPC] règle [nextPc] et [endCycleNormal] le recopie dans [pc] : c'est [rel2] (qui lie [nextPC] et [nextPc]) qui porte l'égalité.

    NON énoncé pour cette famille (lacunes nommées) : la mémoire de la spécification inchangée (l'exécution d'un saut, qui peut lever l'exception de cible désalignée, n'a pas de lemme de
    cadre), la valeur de [minstret] après le pas (pas de cadre de [minstret] pour [jump_to] ni [try_catch] ; le pas l'incrémente comme pour la famille de calcul : voir [SailStepMinstret]).

    Axiomes : ceux de [SailDecExecB] et [SailStepA]. *)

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

Ltac nwfi := repeat first [ exact I | split | intro | match goal with |- context [if ?c then _ else _] => destruct c end ].

Definition fam_jump (w: mword 32) : Prop := fam_branch w \/ fam_jal w \/ fam_jalr w.

Definition jump_hyp (w: mword 32) (st: sstate) : Prop :=
  branch_hyp w st
  /\ (fam_jal w -> uint (add_vec (st PC) (sign_extend' 32 (concat_vec (concat_vec (concat_vec (concat_vec (subrange_vec_dec w 31 31) (subrange_vec_dec w 19 12)) (subrange_vec_dec w 20 20)) (subrange_vec_dec w 30 21)) ('b"0" : mword 1)))) mod 4 = 0)
  /\ (fam_jalr w -> uint (jalr_target (sget st (ridx (Regidx (subrange_vec_dec w 19 15)))) (subrange_vec_dec w 31 20)) mod 4 = 0).

Lemma dec_jump (w: mword 32) : fam_jump w ->
  exists ast, is_lpad_instruction ast = false /\ forall st: sstate, run (encdec_backwards w) st = Some (ast, st).
Proof.
  intros Hw. destruct Hw as [Hb|[Hj|Hjr]].
  - destruct Hb as [Hk|[Hk|[Hk|[Hk|[Hk|Hk]]]]].
    + eexists; split; [|intros st; exact (dec_BEQ w st Hk)]; reflexivity.
    + eexists; split; [|intros st; exact (dec_BNE w st Hk)]; reflexivity.
    + eexists; split; [|intros st; exact (dec_BLT w st Hk)]; reflexivity.
    + eexists; split; [|intros st; exact (dec_BGE w st Hk)]; reflexivity.
    + eexists; split; [|intros st; exact (dec_BLTU w st Hk)]; reflexivity.
    + eexists; split; [|intros st; exact (dec_BGEU w st Hk)]; reflexivity.
  - eexists; split; [|intros st; exact (dec_JAL w st Hj)]; reflexivity.
  - eexists; split; [|intros st; exact (dec_JALR w st Hjr)]; reflexivity.
Qed.

Lemma run_tail_gen (w: mword 32) (st1 st': sstate) (ast: instruction) :
  is_lpad_instruction ast = false ->
  (forall st: sstate, run (encdec_backwards w) st = Some (ast, st)) ->
  eq_vec (st1 elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
  run (encdec_backwards w >>= fun i => execute i) (supd st1 nextPC (add_vec_int (st1 PC) 4)) = Some (RETIRE_SUCCESS, st') ->
  exists st3, run (sail_tail w) st1 = Some (tt, st3) /\ (forall r: register, r <> PC -> r <> minstret -> st3 r = st' r) /\ st3 PC = st' nextPC.
Proof.
  intros Hl Hd Hlp R.
  rewrite run_bind, (Hd _) in R. cbv iota beta in R.
  rewrite run_sail_tail. unfold sail_tail_core, ext_decode. rewrite run_bind, (Hd _). cbv iota beta.
  assert (Eand: run (and_boolM (is_landing_pad_expected tt) (returnM (negb (is_lpad_instruction ast)))) st1 = Some (false, st1)).
  { unfold and_boolM. rewrite run_bind, (run_elp _ Hlp). cbv iota beta. reflexivity. }
  rewrite run_bind, Eand. cbv iota beta.
  rewrite run_bind0, run_setnext. cbv iota beta.
  rewrite run_bind, R. unfold RETIRE_SUCCESS. cbv iota beta.
  rewrite run_bind, run_ret. cbv iota beta.
  rewrite run_bind0, run_tick.
  destruct (run_minstret (supd st' PC (st' nextPC))) as (st3 & E3 & F3 & M3).
  rewrite E3. exists st3. split; [reflexivity|]. split.
  - intros r H1 H2. rewrite (F3 r H2). apply supd_other. exact (not_eq_sym H1).
  - rewrite (F3 PC ltac:(discriminate)). apply supd_same.
Qed.

Lemma nwf_leak_jump_i (i: Instruction) : (spec_branch_inst i \/ spec_jal_inst i \/ spec_jalr_inst i) ->
  nwfr (LeakageOfInstr.leakage_of_instr getRegister i).
Proof.
  intros H. destruct i; cbn in H; try (destruct H as [H|[H|H]]; contradiction).
  all: destruct iInstruction; cbn in H; try (destruct H as [H|[H|H]]; contradiction); cbn; nwfi.
Qed.

Lemma nwf_leak_jump (w: mword 32) : fam_jump w -> nwfr (LeakageOfInstr.leakage_of_instr getRegister (decode RV32IM (uint w))).
Proof.
  intros Hw. apply nwf_leak_jump_i. destruct Hw as [Hb|[Hj|Hjr]].
  - left. exact (fam_branch_spec w Hb).
  - right; left. exact (fam_jal_spec w Hj).
  - right; right. exact (fam_jalr_spec w Hjr).
Qed.

Lemma jump_hyp_same (w: mword 32) (st st2: sstate) :
  (forall n, sget st2 n = sget st n) -> st2 PC = st PC -> jump_hyp w st -> jump_hyp w st2.
Proof.
  intros Hs Hp H. unfold jump_hyp, branch_hyp in *. destruct H as ((H1 & H2 & H3 & H4 & H5 & H6) & Hj & Hjr).
  refine (conj (conj _ (conj _ (conj _ (conj _ (conj _ _))))) (conj _ _)).
  all: try (intros Hk Hb; rewrite !Hs in Hb; rewrite Hp; first [exact (H1 Hk Hb) | exact (H2 Hk Hb) | exact (H3 Hk Hb) | exact (H4 Hk Hb) | exact (H5 Hk Hb) | exact (H6 Hk Hb)]).
  - intros Hk. rewrite Hp. exact (Hj Hk).
  - intros Hk. rewrite !Hs. exact (Hjr Hk).
Qed.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).
  Local Notation rel2 := (@rel2 Mem Registers).

  Theorem InvM_decexec_jump (w: mword 32) (st: sstate) (s: MPrivMachine) : fam_jump w -> InvM st (mpcsrs s) -> rel2 st s ->
    snpc s = Zmod.add (spc s) (ZToReg 4) -> jump_hyp w st ->
    exists st' s', run (encdec_backwards w >>= fun i => execute i) st = Some (RETIRE_SUCCESS, st')
      /\ exec_free (Execute.execute (decode RV32IM (uint w))) s = ONormal tt s'
      /\ rel2 st' s' /\ InvM st' (mpcsrs s').
  Proof.
    intros Hw HI Hr Hsn (Hb & Hj & Hjr). destruct Hw as [Hw|[Hw|Hw]].
    - exact (InvM_decexec_branch w st s Hw HI Hr Hb).
    - exact (InvM_decexec_JAL w st s Hw HI Hr Hsn (Hj Hw)).
    - exact (InvM_decexec_JALR w st s Hw HI Hr Hsn (Hjr Hw)).
  Qed.
  Theorem sail_step_jump_M (st: sstate) (mem: pmem) (s: MPrivMachine) (reg1 reg2: PMA_Region) (z: Z) :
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
    (forall w: mword 32, uint w = z -> fam_jump w) ->
    (forall w: mword 32, uint w = z -> jump_hyp w st) ->
    eq_vec (st elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
    exists st'' s'', runm sail_step (st, mem) = Some (tt, (st'', mem))
      /\ exec_free (run1 RV32IM) s = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'').
  Proof.
    intros HI Hrel Hmr Hc Ha Hh Hhi Hm1 Hr1 Hal1 Hm2 Hr2 Hal2 Hg Hx Hl Hsn Hz3 Hfam Hhyp Hlp.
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
