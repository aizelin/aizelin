(** * Le pas de WFI en mode Machine, sous l'hypothèse [wfi_is_nop = true]

    HYPOTHÈSE DE CONFIANCE : dans [try_step], un résultat [Enter_Wait(WAIT_WFI)] est traité comme un retrait quand [wait_is_nop(WAIT_WFI)] vaut vrai (step.sail l. 237-238 : [WAIT_WFI => config
    platform.wfi_is_nop] ; l. 330-332 et 363-373 : [tick_pc], retrait, [minstret]).  Cette valeur de configuration n'est PAS dans la sortie Rocq du modèle ([try_step] et [wait_is_nop] n'y sont pas) :
    le cœur la fixe à [true] ([scripts/sail-config.py:90], [config-coeur.json:373]), et elle est ici un PARAMÈTRE explicite [wfi_is_nop : bool] de la transcription [sail_tail_core_w] et de
    l'énoncé, avec l'hypothèse [Hnop : wfi_is_nop = true].  Avec [wfi_is_nop = false] le pas entrerait dans [HART_WAITING] (non transcrit : branche [returnM tt] ici).

    [sail_tail_core_w] est [SailStepA.sail_tail_core] avec UNE branche de plus : [Enter_Wait WAIT_WFI] retiré comme [Retire_Success] (même épilogue : [tick_pc], [minstret]) quand [nop].  Les résultats
    [Enter_Wait] des autres raisons (WRS, extension Zawrs absente) restent hors transcription.  [sail_tail_core] n'est pas modifiée par cette branche ; la branche [Illegal_Instruction]
    ajoutée à [sail_tail_core] le 2026-11-29 (voir [SailStepA]) figure aussi dans [sail_tail_core_w], pour que les deux transcriptions de [try_step] ne diffèrent que par [Enter_Wait].

    [sail_step_wfi_M_cond] : pour le mot 0x10500073 lu par le fetch en mode Machine, [sail_step_w wfi_is_nop] et [exec_free (run1 RV32IM)] aboutissent à des états en relation ; la spécification
    retire [wfi] sans effet ([SailWfi.exec_Wfi_M]) ; [minstret] s'incrémente côté Sail comme pour toute instruction retirée (écart déjà nommé avec la spécification qui lit 0).  Le décodage Sail
    du mot ([dec_WFI_h]) est une hypothèse de section, levée par [SailDecWfi.dec_WFI] (à engendrer ; voir [SailStepWfiDec]).

    MODE UTILISATEUR : NON COUVERT, lacune nommée.  Sail : [plat_wfi_available_to_usermode = false] (rv32d.v:22976 ; [config-coeur.json:374]) : [execute_WFI] rend [Illegal_Instruction] en mode User,
    donc un trap illégal.  Spécification ([ExecuteCSR.execute Wfi]) : ne lève rien en mode User (elle ne lève que pour [Supervisor] avec [TW] = 1) : nop.  Les deux ne coïncident pas en mode User ;
    aucun énoncé ne le prétend, et le théorème est restreint au mode Machine.

    Axiomes : ceux de [SailStepMret], [SailStepB] et [SailInvWfi]. *)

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
  Aizelin.Sail.SailDecExecA Aizelin.Sail.SailStepSpec Aizelin.Sail.SailStepSpecRun Aizelin.Sail.SailFetchLinkM Aizelin.Sail.SailStepA Aizelin.Sail.SailStepB Aizelin.Sail.SailStepMret.
Import Defs.
Local Open Scope Z_scope.

(** [sail_tail_core] avec la branche [Enter_Wait WAIT_WFI] retirée comme [Retire_Success] quand [nop] (= [wait_is_nop(WAIT_WFI)], step.sail l. 237-238, 330-332, 370). *)
Definition sail_tail_core_w (nop: bool) (fp: Privilege) (w: mword 32) : M unit :=
  ext_decode w >>= fun ast =>
  and_boolM (is_landing_pad_expected tt) (returnM (negb (is_lpad_instruction ast))) >>= fun lp_trap =>
  if lp_trap then returnM tt
  else
    (read_reg PC >>= fun pc => write_reg nextPC (add_vec_int pc 4)) >>
    (execute ast >>= fun r0 =>
     (match r0 with ExecuteAs o => execute o | _ => returnM r0 end) >>= fun r =>
     match r with
     | Retire_Success _ =>
         tick_pc tt >>
         (read_reg minstret_increment >>= fun inc =>
          if inc then (read_reg minstret >>= fun m => write_reg minstret (add_vec_int m 1)) else returnM tt)
     | Enter_Wait WAIT_WFI =>
         if nop then
           tick_pc tt >>
           (read_reg minstret_increment >>= fun inc =>
            if inc then (read_reg minstret >>= fun m => write_reg minstret (add_vec_int m 1)) else returnM tt)
         else returnM tt
     | Trap (priv, ctx, pc) =>
         transform_exception_context ctx
           {| instr_info_fetch_privilege := fp; instr_info_fetch_trigger_reentrance := false; instr_info_fetched_instruction := ast;
              instr_info_executed_instruction := Some ast; instr_info_instbits := w; instr_info_compressed := false |} >>= fun ctx' =>
         exception_handler priv ctx' pc >>= fun npc =>
         set_next_pc npc >> tick_pc tt
     | Illegal_Instruction _ =>
         handle_exception (make_instr_exception_context (E_Illegal_Instr tt) (zero_extend w 32)) >> tick_pc tt
     | _ => returnM tt
     end).

Definition sail_tail_w (nop: bool) (w: mword 32) : M unit :=
  read_reg cur_privilege >>= fun fp => sail_tail_core_w nop fp w.

Definition sail_step_w (nop: bool) : M unit :=
  sail_pro >>
  (fetch tt >>= fun fr =>
   match ext_fetch_hook fr with
   | F_Base w => sail_tail_w nop w
   | _ => returnM tt
   end).

Lemma run_sail_tail_w (nop: bool) (w: mword 32) (st: sstate) : run (sail_tail_w nop w) st = run (sail_tail_core_w nop (st cur_privilege) w) st.
Proof. unfold sail_tail_w. rewrite run_bind. reflexivity. Qed.

Lemma runm_sail_tail_w (nop: bool) (w: mword 32) (ms: mstate) : runm (sail_tail_w nop w) ms = runm (sail_tail_core_w nop (fst ms cur_privilege) w) ms.
Proof. unfold sail_tail_w. rewrite runm_bind. reflexivity. Qed.

(** La queue pour un résultat [Enter_Wait WAIT_WFI] avec [nop = true] : même état final que pour [Retire_Success] sans changement d'état de l'exécution. *)
Lemma run_tail_wfi (w: mword 32) (st1: sstate) (ast: instruction) :
  is_lpad_instruction ast = false ->
  (forall st: sstate, run (encdec_backwards w) st = Some (ast, st)) ->
  eq_vec (st1 elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
  run (execute ast) (supd st1 nextPC (add_vec_int (st1 PC) 4)) = Some (Enter_Wait WAIT_WFI, supd st1 nextPC (add_vec_int (st1 PC) 4)) ->
  exists st3, run (sail_tail_w true w) st1 = Some (tt, st3) /\ (forall r: register, r <> PC -> r <> minstret -> st3 r = supd st1 nextPC (add_vec_int (st1 PC) 4) r) /\ st3 PC = supd st1 nextPC (add_vec_int (st1 PC) 4) nextPC
    /\ st3 minstret = (if st1 minstret_increment then add_vec_int (st1 minstret) 1 else st1 minstret).
Proof.
  intros Hl Hd Hlp R.
  rewrite run_sail_tail_w. unfold sail_tail_core_w, ext_decode. rewrite run_bind, (Hd st1). cbv iota beta.
  assert (Eand: run (and_boolM (is_landing_pad_expected tt) (returnM (negb (is_lpad_instruction ast)))) st1 = Some (false, st1)).
  { unfold and_boolM. rewrite run_bind, (run_elp _ Hlp). cbv iota beta. reflexivity. }
  rewrite run_bind, Eand. cbv iota beta.
  rewrite run_bind0, run_setnext. cbv iota beta.
  rewrite run_bind, R. cbv iota beta.
  rewrite run_bind, run_ret. cbv iota beta.
  rewrite run_bind0, run_tick.
  set (st2 := supd st1 nextPC (add_vec_int (st1 PC) 4)) in *.
  destruct (run_minstret (supd st2 PC (st2 nextPC))) as (st3 & E3 & F3 & M3).
  rewrite E3. exists st3. split; [reflexivity|]. split; [|split].
  - intros r H1 H2. rewrite (F3 r H2). apply supd_other. exact (not_eq_sym H1).
  - rewrite (F3 PC ltac:(discriminate)). apply supd_same.
  - rewrite M3. unfold st2. rewrite !supd_other by discriminate. reflexivity.
Qed.

Lemma decode_wfi : decode RV32IM 0x10500073 = CSRInstruction Wfi.
Proof. vm_compute. reflexivity. Qed.

Lemma nwfr_leak_wfi : nwfr (LeakageOfInstr.leakage_of_instr getRegister (CSRInstruction Wfi)).
Proof. cbn; nwfi. Qed.

Lemma execute_WFI_dispatch (u: unit) : execute (WFI u) = execute_WFI u.
Proof. reflexivity. Qed.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).
  Local Notation rel2 := (@rel2 Mem Registers).

  Variable dec_WFI_h : forall (w: mword 32) (st: sstate), known w 0xFFFFFFFF 0x10500073 -> run (encdec_backwards w) st = Some (WFI tt, st).

  Theorem sail_step_wfi_M_cond (wfi_is_nop: bool) (Hnop: wfi_is_nop = true) (st: sstate) (mem: pmem) (s: MPrivMachine) (reg1 reg2: PMA_Region) (z: Z) :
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
    z = 0x10500073 ->
    eq_vec (st elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
    exists st'' s'', runm (sail_step_w wfi_is_nop) (st, mem) = Some (tt, (st'', mem))
      /\ exec_free (run1 RV32IM) s = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ mpmode s'' = Spec.Machine.Machine /\ st'' cur_privilege = Machine
      /\ exists b, run sail_pro st = Some (tt, supd st minstret_increment b)
           /\ st'' minstret = (if b then add_vec_int (st minstret) 1 else st minstret).
  Proof.
    subst wfi_is_nop.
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
    assert (HuW: uint W = 0x10500073) by exact (eq_trans Hz Hzc).
    assert (HkW: known W 0xFFFFFFFF 0x10500073) by (apply (known_of_uint W 0x10500073 0xFFFFFFFF 0x10500073 HuW); vm_compute; reflexivity).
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
    assert (Hdc: decode RV32IM (uint W) = CSRInstruction Wfi) by exact (eq_trans (f_equal (decode RV32IM) HuW) decode_wfi).
    assert (Hleak: nwfr (LeakageOfInstr.leakage_of_instr getRegister (decode RV32IM (uint W)))) by (rewrite Hdc; exact nwfr_leak_wfi).
    destruct (spec_step_gen2 s W Hleak
                (fun s3 S3 G3 => ex_intro _ s3 (eq_trans (f_equal (fun i => exec_free (Execute.execute i) s3) Hdc)
                                                          (proj1 (proj2 (InvM_WFI st2 s3 (HIs3 s3 S3) Hc2 (Hsm3 s3 S3)))))) Hg Hx HlW)
      as (s3 & s4 & s5 & S3 & G3 & E4 & E5 & R1 & R2 & R3 & R4 & R5 & R6).
    destruct (InvM_WFI st2 s3 (HIs3 s3 S3) Hc2 (Hsm3 s3 S3)) as (R & E & HI').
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
