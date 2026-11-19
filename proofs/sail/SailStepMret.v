(** * Le pas de MRET en mode Machine

    Même schéma que [SailStepB.sail_step_jump_M] (transcription à la main de [try_step], omissions, hypothèse [elp], [minstret] : voir [SailStepA]) pour le mot 0x30200073 ([mret]) lu par le fetch :
    [sail_step_mret_M].  [InvM_MRET] donne l'exécution : [rel2] à la sortie (le [nextPC] de Sail est [mepc], le [nextPc] de la spécification aussi) et le privilège [Machine] ou [User] des deux côtés
    selon [mpp].  Le pc suivant est celui de [rel2] ; [tick_pc] et [endCycleNormal] le recopient.

    Le décodage Sail du mot ([dec_MRET] : [encdec_backwards] rend [MRET ()] sans changer l'état) est une HYPOTHÈSE de section [dec_MRET_h] : le lemme n'est pas encore démontré (génération longue,
    à lancer hors rejeu) ; le théorème [sail_step_mret_M_cond] est donc conditionnel à [dec_MRET_h], et [sail_step_mret_M] ne l'est plus quand [dec_MRET] sera disponible.

    NON énoncé : la mémoire de la spécification inchangée, la valeur de [minstret].

    Axiomes : ceux de [SailInvMsEv] et [SailStepB]. *)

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
  Aizelin.Sail.SailTrap Aizelin.Sail.SailMret Aizelin.Sail.SailCsrMepc Aizelin.Sail.SailMretBits Aizelin.Sail.SailMretEq
  Aizelin.Sail.SailDecExecA Aizelin.Sail.SailStepSpec Aizelin.Sail.SailStepSpecRun Aizelin.Sail.SailFetchLinkM Aizelin.Sail.SailStepA Aizelin.Sail.SailStepB.
Import Defs.
Local Open Scope Z_scope.

Ltac nwfi := repeat first [ exact I | split | intro | match goal with |- context [if ?c then _ else _] => destruct c end ].

Lemma execute_MRET_dispatch (u: unit) : execute (MRET u) = execute_MRET u.
Proof. reflexivity. Qed.

Lemma known_full (w: mword 32) (V: Z) : 0 <= V < 2 ^ 32 -> known w 0xFFFFFFFF V -> uint w = V.
Proof.
  intros HV Hk. pose proof (uint_range32 w) as B. unfold known in Hk. rewrite <- Hk.
  change 0xFFFFFFFF with (Z.ones 32). rewrite Z.land_ones by lia. symmetry. apply Z.mod_small. lia.
Qed.

Lemma known_of_uint (w: mword 32) (V M V': Z) : uint w = V -> Z.land V M = V' -> known w M V'.
Proof. intros H1 H2. unfold known. rewrite H1. exact H2. Qed.

Lemma decode_mret : decode RV32IM 0x30200073 = CSRInstruction Mret.
Proof. vm_compute. reflexivity. Qed.

Lemma nwfr_leak_mret : nwfr (LeakageOfInstr.leakage_of_instr getRegister (CSRInstruction Mret)).
Proof. cbn; nwfi. Qed.

(** Le pc d'arrivée de [MRET] et le privilège d'arrivée, en clair : [nextPC] = [mepc] (aligné par [apc]), privilège [Machine] si le champ MPP vaut 3, [User] s'il vaut 0. *)
Lemma mret_pc_priv (st st': sstate) (cs: PrivRegs) :
  InvM st cs -> st cur_privilege = Machine -> run (execute_MRET tt) st = Some (RETIRE_SUCCESS, st') ->
  st' nextPC = apc (st mepc) /\ ((st' cur_privilege = Machine /\ uint (_get_Mstatus_MPP (st mstatus)) = 3) \/ (st' cur_privilege = User /\ uint (_get_Mstatus_MPP (st mstatus)) = 0)).
Proof.
  intros Hi Hp R. destruct Hi as (Hinv & Hc & Mtw).
  destruct Hinv as (H1 & (M3 & M7 & Mpp & M17) & H3 & H4 & H5 & H6).
  assert (Hcase: (tb (st mstatus) 11 = false /\ tb (st mstatus) 12 = false /\ r_mpp cs = 0)
                 \/ (tb (st mstatus) 11 = true /\ tb (st mstatus) 12 = true /\ r_mpp cs = 3)).
  { destruct (tb (st mstatus) 11) eqn:B11, (tb (st mstatus) 12) eqn:B12; cbn [b2z] in Mpp;
      first [ left; repeat split; lia | right; repeat split; lia | exfalso; lia ]. }
  destruct Hcase as [(B11 & B12 & Ep) | (B11 & B12 & Ep)].
  - destruct (run_MRET_U st Hp H6 (uint_mpp_0 _ B11 B12) (mpv_zero _ H5)) as (st1 & R1 & Hms & Hpriv & Hnpc & Hfr).
    assert (Hs: st1 = st') by (rewrite R in R1; congruence). subst st1.
    exact (conj Hnpc (or_intror (conj Hpriv (uint_mpp_0 _ B11 B12)))).
  - destruct (run_MRET_M st Hp H6 (uint_mpp_3 _ B11 B12)) as (st1 & R1 & Hms & Hpriv & Hnpc & Hfr).
    assert (Hs: st1 = st') by (rewrite R in R1; congruence). subst st1.
    exact (conj Hnpc (or_introl (conj Hpriv (uint_mpp_3 _ B11 B12)))).
Qed.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).
  Local Notation rel2 := (@rel2 Mem Registers).

  Variable dec_MRET_h : forall (w: mword 32) (st: sstate), known w 0xFFFFFFFF 0x30200073 -> run (encdec_backwards w) st = Some (MRET tt, st).

  Theorem sail_step_mret_M_cond (st: sstate) (mem: pmem) (s: MPrivMachine) (reg1 reg2: PMA_Region) (z: Z) :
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
    z = 0x30200073 ->
    eq_vec (st elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
    exists st'' s'', runm sail_step (st, mem) = Some (tt, (st'', mem))
      /\ exec_free (run1 RV32IM) s = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ ((st'' cur_privilege = Machine /\ mpmode s'' = Spec.Machine.Machine) \/ (st'' cur_privilege = User /\ mpmode s'' = Spec.Machine.User))
      /\ st'' PC = apc (st mepc)
      /\ ((st'' cur_privilege = Machine /\ uint (_get_Mstatus_MPP (st mstatus)) = 3) \/ (st'' cur_privilege = User /\ uint (_get_Mstatus_MPP (st mstatus)) = 0)).
  Proof.
    intros HI Hrel Hmr Hc Hsm Ha Hh Hhi Hm1 Hr1 Hal1 Hm2 Hr2 Hal2 Hg Hx Hl Hsn Hzc Hlp.
    assert (Hz3: z mod 4 = 3) by (rewrite Hzc; reflexivity).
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
    assert (HuW: uint W = 0x30200073) by exact (eq_trans Hz Hzc).
    assert (HkW: known W 0xFFFFFFFF 0x30200073) by (apply (known_of_uint W 0x30200073 0xFFFFFFFF 0x30200073 HuW); vm_compute; reflexivity).
    assert (HlW: Memory.load_Z (width := 32) (getMem (MetricRiscvMachine.getMachine (mpbase s))) (spc s) 4 = Some (uint W)) by exact (eq_trans Hl (f_equal Some (eq_sym Hz))).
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
    assert (Hdc: decode RV32IM (uint W) = CSRInstruction Mret) by exact (eq_trans (f_equal (decode RV32IM) HuW) decode_mret).
    assert (Hleak: nwfr (LeakageOfInstr.leakage_of_instr getRegister (decode RV32IM (uint W)))) by (rewrite Hdc; exact nwfr_leak_mret).
    destruct (spec_step_gen2 s W Hleak
                (fun s3 S3 G3 => match InvM_MRET st2 s3 (HIs3 s3 S3) (Hrel2 s3 S3 G3) Hc2 (Hsm3 s3 S3) with
                                 | ex_intro _ st' (ex_intro _ s4' (conj _ (conj E _))) => ex_intro _ s4' (eq_trans (f_equal (fun i => exec_free (Execute.execute i) s3) Hdc) E) end) Hg Hx HlW)
      as (s3 & s4 & s5 & S3 & G3 & E4 & E5 & R1 & R2 & R3 & R4 & R5 & R6).
    destruct (InvM_MRET st2 s3 (HIs3 s3 S3) (Hrel2 s3 S3 G3) Hc2 (Hsm3 s3 S3)) as (st' & s4' & R & E & Rel2 & HI' & Hpriv).
    assert (E': exec_free (Execute.execute (decode RV32IM (uint W))) s3 = ONormal tt s4') by (rewrite Hdc; exact E).
    assert (Es: ONormal tt s4 = ONormal tt s4') by exact (eq_trans (eq_sym E4) E').
    injection Es as Hs4. subst s4'.
    assert (Rfull: run (encdec_backwards W >>= fun i => execute i) st2 = Some (RETIRE_SUCCESS, st')).
    { rewrite run_bind, (dec_MRET_h W st2 HkW). cbv iota beta. rewrite execute_MRET_dispatch. exact R. }
    destruct (run_tail_gen W st1 st' (MRET tt) ltac:(reflexivity) (fun st => dec_MRET_h W st HkW) Hlp1 Rfull) as (st3 & Rt & F3 & P3).
    exists st3, s5.
    refine (conj _ _).
    { unfold sail_step. unfold bind0. rewrite runm_bind. rewrite (run_to_runm sail_pro st st1 tt mem Hpro). cbv iota beta.
      rewrite runm_bind, Hrun. unfold ext_fetch_hook. cbv iota beta.
      rewrite (run_to_runm (sail_tail W) st1 st3 tt mem Rt). reflexivity. }
    refine (conj E5 _).
    assert (Hps': prot_same st' st3).
    { intros r Hr. apply F3; [intro Hq; apply not_prot_PC; rewrite <- Hq; exact Hr | intro Hq; apply not_prot_minstret; rewrite <- Hq; exact Hr]. }
    destruct (mret_pc_priv st2 st' (mpcsrs s3) (HIs3 s3 S3) Hc2 R) as (HN & HP).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    - split.
      + intros i Hi. rewrite (F3 _ (xreg_ne_PC i Hi) (xreg_ne_minstret i)). rewrite (proj1 (proj1 Rel2) i Hi). unfold sgetr. rewrite R1. reflexivity.
      + rewrite P3, (proj2 Rel2). rewrite R2. reflexivity.
    - rewrite R3, R2. reflexivity.
    - rewrite R4. exact (invM_noncsr st' st3 _ Hps' HI').
    - rewrite R5. rewrite (F3 cur_privilege ltac:(discriminate) ltac:(discriminate)). exact Hpriv.
    - rewrite P3, HN. rewrite (Hoth mepc ltac:(discriminate) ltac:(discriminate)). reflexivity.
    - rewrite (F3 cur_privilege ltac:(discriminate) ltac:(discriminate)). rewrite (Hoth mstatus ltac:(discriminate) ltac:(discriminate)) in HP. exact HP.
  Qed.
End S.
