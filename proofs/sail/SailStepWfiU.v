(** * Le pas de WFI en mode Utilisateur, sous [wfi_is_nop = true] ET [plat_wfi_available_to_usermode = true]

    L'énoncé est conditionnel à [Hav : plat_wfi_available_to_usermode = true].  Dans le modèle Rocq actuel cette constante vaut [true] (rv32d.v:22976 : [platform.wfi_available_to_user_mode = true]
    de [config-coeur.json:374], fixée par [scripts/sail-config.py] depuis le 2026-11-21) : [Hav] se démontre par [eq_refl], ce que fait [SailStepWfiDec.sail_step_wfi_U] (qui décharge aussi
    [dec_WFI_h] par [SailDecWfi.dec_WFI]).  Avant la correction la constante valait [false] (défaut de Sail) et Sail trappait en mode U alors que la spécification et le matériel retirent [wfi]
    ([verif/sail/wfi-u.S], [TW] = 0 et 1) ; le recoupement est refait avec la configuration corrigée : Sail = spécification = matériel.

    Même énoncé et même preuve que [SailStepWfi.sail_step_wfi_M_cond] avec le lien de fetch [SailFetchLinkU.fetch_link_U] (privilège [User], pas de [pmp_hi_off]), [run_execute_WFI_U] et
    [exec_Wfi_U] (la spécification retire [wfi] en mode User, quel que soit [TW] : [ExecuteCSR.execute Wfi] ne lève que pour [Supervisor] avec [TW] = 1 ; la branche User de [execute_WFI] du modèle
    ne lit pas [TW] non plus).  [wfi_is_nop] : hypothèse explicite comme en mode Machine.

    Axiomes : ceux de [SailStepWfi]. *)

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
  Aizelin.Sail.SailWfi Aizelin.Sail.SailInvWfi
  Aizelin.Sail.SailDecExecA Aizelin.Sail.SailStepSpec Aizelin.Sail.SailStepSpecRun Aizelin.Sail.SailFetchLinkM Aizelin.Sail.SailStepA Aizelin.Sail.SailStepB Aizelin.Sail.SailStepMret Aizelin.Sail.SailFetchLinkU Aizelin.Sail.SailStepWfi.
Import Defs.
Local Open Scope Z_scope.

Lemma run_execute_WFI_U (st: sstate) : plat_wfi_available_to_usermode = true -> st cur_privilege = User ->
  run (execute_WFI tt) st = Some (Enter_Wait WAIT_WFI, st).
Proof.
  intros Hav Hp. unfold execute_WFI. rewrite Hav.
  assert (R: run (read_reg cur_privilege) st = Some (st cur_privilege, st)) by reflexivity.
  rewrite run_bind, R, Hp. reflexivity.
Qed.

Lemma exec_Wfi_U {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W} (s: MPrivMachine) : s.(mpmode) = Spec.Machine.User ->
  exec_free (Execute.execute (CSRInstruction Wfi)) s = ONormal tt s.
Proof.
  intros Hm. destruct s as [b cs md]. destruct b as [m mt]. cbn in Hm. subst md. vm_compute. reflexivity.
Qed.

Theorem InvM_WFI_U {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W} {Regs_ok: map.ok Registers} (Hav: plat_wfi_available_to_usermode = true) (st: sstate) (s: MPrivMachine) :
  InvM st (mpcsrs s) -> st cur_privilege = User -> s.(mpmode) = Spec.Machine.User ->
  run (execute_WFI tt) st = Some (Enter_Wait WAIT_WFI, st)
  /\ exec_free (Execute.execute (CSRInstruction Wfi)) s = ONormal tt s /\ InvM st (mpcsrs s).
Proof.
  intros HI Hp Hm. split; [exact (run_execute_WFI_U st Hav Hp) | split; [exact (exec_Wfi_U s Hm) | exact HI]].
Qed.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).
  Local Notation rel2 := (@rel2 Mem Registers).

  Variable dec_WFI_h : forall (w: mword 32) (st: sstate), known w 0xFFFFFFFF 0x10500073 -> run (encdec_backwards w) st = Some (WFI tt, st).

  Theorem sail_step_wfi_U_cond (wfi_is_nop: bool) (Hnop: wfi_is_nop = true) (Hav: plat_wfi_available_to_usermode = true) (st: sstate) (mem: pmem) (s: MPrivMachine) (reg1 reg2: PMA_Region) (z: Z) :
    InvM st (mpcsrs s) -> rel st s -> @mrel Mem mem (getMem s.(mpbase).(MetricRiscvMachine.getMachine)) ->
    st cur_privilege = User -> mpmode s = Spec.Machine.User -> uint (st PC) mod 4 = 0 -> st htif_tohost_base = None ->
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
    z = 0x10500073 ->
    eq_vec (st elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
    exists st'' s'', runm (sail_step_w wfi_is_nop) (st, mem) = Some (tt, (st'', mem))
      /\ exec_free (run1 RV32IM) s = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ mpmode s'' = Spec.Machine.User /\ st'' cur_privilege = User
      /\ exists b, run sail_pro st = Some (tt, supd st minstret_increment b)
           /\ st'' minstret = (if b then add_vec_int (st minstret) 1 else st minstret).
  Proof.
    subst wfi_is_nop.
    intros HI Hrel Hmr Hc Hsm Ha Hh Hm1 Hr1 Hal1 Hm2 Hr2 Hal2 Hg Hx Hl Hsn Hzc Hlp.
    assert (Hz3: z mod 4 = 3) by (rewrite Hzc; reflexivity).
    destruct (run_pro st) as (b & Hpro). set (st1 := supd st minstret_increment b) in *.
    assert (Hps1: prot_same st st1) by exact (prot_same_supd st minstret_increment b not_prot_minstret_increment).
    assert (HI1: InvM st1 (mpcsrs s)) by exact (invM_noncsr st st1 _ Hps1 HI).
    assert (Hrel1: rel st1 s) by (apply rel_supd; [exact Hrel | discriminate | intros i; apply xreg_ne; left; reflexivity]).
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
    assert (HuW: uint W = 0x10500073) by exact (eq_trans Hz Hzc).
    assert (HkW: known W 0xFFFFFFFF 0x10500073) by (apply (known_of_uint W 0x10500073 0xFFFFFFFF 0x10500073 HuW); vm_compute; reflexivity).
    assert (HlW: Memory.load_Z (width := 32) (getMem (MetricRiscvMachine.getMachine (mpbase s))) (spc s) 4 = Some (uint W)) by exact (eq_trans Hl (f_equal Some (eq_sym Hz))).
    set (st2 := supd st1 nextPC (add_vec_int (st1 PC) 4)).
    assert (Hps2: prot_same st1 st2) by exact (prot_same_supd st1 nextPC _ not_prot_nextPC).
    assert (Hps12: prot_same st st2) by exact (prot_same_trans _ _ _ Hps1 Hps2).
    assert (Hoth: forall r: register, r <> nextPC -> r <> minstret_increment -> st2 r = st r).
    { intros r H1 H2. unfold st2, st1. rewrite (supd_other _ nextPC _ r (not_eq_sym H1)). apply supd_other. exact (not_eq_sym H2). }
    assert (Hc2: st2 cur_privilege = User) by (rewrite (Hoth cur_privilege ltac:(discriminate) ltac:(discriminate)); exact Hc).
    assert (Hlp1: eq_vec (st1 elp) (landing_pad_bits_backwards LP_EXPECTED) = false) by (unfold st1; rewrite supd_other by discriminate; exact Hlp).
    assert (Hrel2: forall s3, same5 s s3 -> sregs s3 = sregs s -> rel2 st2 s3).
    { intros s3 S3 G3. split.
      - apply rel_supd; [exact (rel_same st1 s s3 Hrel1 S3 G3) | discriminate | intros i; apply xreg_ne; right; left; reflexivity].
      - destruct S3 as (A1 & A2 & _). unfold st2. rewrite supd_same. rewrite A2, Hsn. rewrite <- add_vec_int_to_mw.
        unfold st1. rewrite supd_other by discriminate. rewrite (proj2 Hrel). reflexivity. }
    assert (HIs3: forall s3, same5 s s3 -> InvM st2 (mpcsrs s3)).
    { intros s3 (_ & _ & A3 & _). rewrite A3. exact (invM_noncsr st st2 _ Hps12 HI). }
    assert (Hsm3: forall s3, same5 s s3 -> mpmode s3 = Spec.Machine.User) by (intros s3 (_ & _ & _ & A4 & _); rewrite A4; exact Hsm).
    assert (Hdc: decode RV32IM (uint W) = CSRInstruction Wfi) by exact (eq_trans (f_equal (decode RV32IM) HuW) decode_wfi).
    assert (Hleak: nwfr (LeakageOfInstr.leakage_of_instr getRegister (decode RV32IM (uint W)))) by (rewrite Hdc; exact nwfr_leak_wfi).
    destruct (spec_step_gen2 s W Hleak
                (fun s3 S3 G3 => ex_intro _ s3 (eq_trans (f_equal (fun i => exec_free (Execute.execute i) s3) Hdc)
                                                          (proj1 (proj2 (InvM_WFI_U Hav st2 s3 (HIs3 s3 S3) Hc2 (Hsm3 s3 S3)))))) Hg Hx HlW)
      as (s3 & s4 & s5 & S3 & G3 & E4 & E5 & R1 & R2 & R3 & R4 & R5 & R6).
    destruct (InvM_WFI_U Hav st2 s3 (HIs3 s3 S3) Hc2 (Hsm3 s3 S3)) as (R & E & HI').
    assert (E': exec_free (Execute.execute (decode RV32IM (uint W))) s3 = ONormal tt s3) by (rewrite Hdc; exact E).
    assert (Es: ONormal tt s4 = ONormal tt s3) by exact (eq_trans (eq_sym E4) E').
    injection Es as Hs4. subst s4.
    assert (Rx: run (execute (WFI tt)) st2 = Some (Enter_Wait WAIT_WFI, st2)) by (rewrite execute_WFI_dispatch; exact R).
    destruct (run_tail_wfi W st1 (WFI tt) ltac:(reflexivity) (fun st => dec_WFI_h W st HkW) Hlp1 Rx) as (st3 & Rt & F3 & P3 & M3).
    fold st2 in F3. fold st2 in P3.
    exists st3, s5.
    refine (conj _ _).
    { unfold sail_step_w. unfold bind0. rewrite runm_bind. rewrite (run_to_runm sail_pro st st1 tt mem Hpro). cbv iota beta.
      rewrite runm_bind, Hrun. unfold ext_fetch_hook. cbv iota beta.
      rewrite (run_to_runm (sail_tail_w true W) st1 st3 tt mem Rt). reflexivity. }
    refine (conj E5 _).
    assert (Hps': prot_same st2 st3).
    { intros r Hr. apply F3; [intro Hq; apply not_prot_PC; rewrite <- Hq; exact Hr | intro Hq; apply not_prot_minstret; rewrite <- Hq; exact Hr]. }
    pose proof (Hrel2 s3 S3 G3) as Rel2.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    - split.
      + intros i Hi. rewrite (F3 _ (xreg_ne_PC i Hi) (xreg_ne_minstret i)). rewrite (proj1 (proj1 Rel2) i Hi). unfold sgetr. rewrite R1. reflexivity.
      + rewrite P3, (proj2 Rel2). rewrite R2. reflexivity.
    - rewrite R3, R2. reflexivity.
    - rewrite R4. exact (invM_noncsr st2 st3 _ Hps' HI').
    - rewrite R5. exact (Hsm3 s3 S3).
    - rewrite (F3 cur_privilege ltac:(discriminate) ltac:(discriminate)). exact Hc2.
    - exists b. split; [exact Hpro|]. rewrite M3. unfold st1. rewrite supd_same. reflexivity.
  Qed.
End S.
