(** * Le pas de Sail pour une instruction de calcul en mode Machine, et la spécification

    [sail_step] est une TRANSCRIPTION À LA MAIN (non engendrée par Sail) de ce que fait [try_step] pour un mot de 32 bits retiré sans incident : le fichier
    [model/postlude/step.sail] de sail-riscv 0.16 (tag 0.16, commit e5acebb04ff573e93203596486b831a5974117c3), lignes 281 (prologue de [try_step]), 148 (fetch),
    192-221 (branche [F_Base] de [run_hart_active]), 363 et 377 (épilogue de [try_step]).  La fonction [try_step] elle-même n'est pas dans la sortie Rocq du modèle (non typable :
    état [hart_state], interruptions, triggers, hooks, rvfi).  Le texte Sail d'origine est reproduit en commentaire au-dessus de chaque morceau de la définition pour une relecture
    ligne à ligne ; ce qui est omis est listé ci-dessous (et dans docs/tcb.md).

    OMIS PAR LA TRANSCRIPTION (la transcription n'égale [try_step] que si ces points sont sans effet) :
    - [ext_pre_step_hook] (identité) et [update_mip] (écrit [mip], non protégé) : l. 270 et 273 ;
    - l'état d'attente [HART_WAITING] : [hart_state = HART_ACTIVE] est supposé ; [run_hart_waiting] ;
    - les triggers : [find_highest_priority_pending_trigger], [match_memory_trigger_before] (adresse et instruction), [prevent_reentrance], [match_icount_triggers],
      [fire_pending_before_triggers], [update_triggers] ;
    - les interruptions : [dispatchInterrupt] / [Step_Pending_Interrupt] / [handle_interrupt] (l. 130-133) : on suppose qu'aucune n'est prise ;
    - les erreurs de fetch ([F_Error], [F_Ext_Error]), le fetch compressé ([F_RVC]), et tous les résultats d'exécution autres que [Retire_Success], [Trap] et
      [Illegal_Instruction] ([Virtual_Instruction], [Enter_Wait], extensions) : la transcription ne fait rien dans ces cas, ce que ne fait PAS [try_step] ;
    - la branche du landing pad (Zicfilp : [trap(make_landing_pad_exception())]) : l'hypothèse [elp] du théorème l'exclut ;
    - les fonctions d'observation sans effet sur l'état architectural : [sail_instr_announce], [fetch_callback], [print_log_instr], [pc_write_callback], [instret_callback],
      [dispatch_events], [clear_written_event_index], [rvfi_*], [ext_post_step_hook], et le [tick_clock] de la boucle [loop] (qui incrémente [mcycle] et [mtime] ; hors de [try_step]).

    [spec_step_compute] ([SailStepSpecRun]) et [sail_step_compute_M] (ci-dessous) : voir les énoncés. *)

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
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailSpec Aizelin.Sail.SailEquiv Aizelin.Sail.SailDecode
  Aizelin.Sail.SailRunMem Aizelin.Sail.SailMemRel Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMs Aizelin.Sail.SailDecExecA
  Aizelin.Sail.SailStepFrame Aizelin.Sail.SailStepFrameA Aizelin.Sail.SailStepSpec Aizelin.Sail.SailStepSpecRun Aizelin.Sail.SailFetchLinkM
  Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailHiOff.
Import Defs.
Local Open Scope Z_scope.

(** step.sail, [try_step], l. 281 :
      [minstret_increment = should_inc_minstret(cur_privilege);]  *)
Definition sail_pro : M unit :=
  read_reg cur_privilege >>= fun p => should_inc_minstret p >>= fun inc => write_reg minstret_increment inc.

(** step.sail, [run_hart_active], l. 143-146 et 192-221 (branche [F_Base(w)], sans les lignes d'observation, de trigger et de log) :
      [let fetch_privilege = cur_privilege;]   (lu au fetch ; [fp] ci-dessous)
      [let fetched_instruction = ext_decode(w);]
      [if is_landing_pad_expected() & not(is_lpad_instruction(fetched_instruction)) then { let r = trap(make_landing_pad_exception()); ... Step_Execute(r, instr_info) }]
      [else {]
      [  nextPC = PC + 4;]
      [  let (executed_instruction, result) : (option(instruction), ExecutionResult) = match execute(fetched_instruction) {]
      [    ExecuteAs(other_inst) => (Some(other_inst), execute(other_inst)),]
      [    result => (Some(fetched_instruction), result), };]
      [  let instr_info = struct instr_info { fetch_privilege, fetch_trigger_reentrance, fetched_instruction, executed_instruction, instbits, compressed = false };]
      [  Step_Execute(result, instr_info) }]
    et [try_step], l. 340-345, 363 et 377 (cas [Step_Execute(Retire_Success(), _)] et [Step_Execute(Trap(priv, ctx, pc), instr_info)], avec [hart_state = HART_ACTIVE()]) :
      [Step_Execute(Trap(priv, ctx, pc), instr_info) => { let ctx = transform_exception_context(ctx, instr_info); set_next_pc(exception_handler(priv, ctx, pc)) }]
      [tick_pc();]
      [let retired : bool = match step_val { Step_Execute(Retire_Success(), _) => true, ... };]
      [if retired & minstret_increment then minstret = minstret + 1;]
    La branche [Illegal_Instruction] (ajoutée 2026-11-29) transcrit, l. 326-327 :
      [Step_Execute(Illegal_Instruction(), instr_info) => handle_exception(make_instr_exception_context(E_Illegal_Instr(), zero_extend(instr_info.instbits)))]
    suivi du [tick_pc()] commun (l. 363), sans incrément de [minstret] (non retirée) ; [instr_info.instbits] est le mot [w] du fetch, et [zero_extend] de 32 à 32 bits est l'identité
    ([zext32]).  Les résultats [Virtual_Instruction] (extension H absente), [Enter_Wait], [PendingTrigger], les erreurs d'extension et [ExecuteAs] chaîné restent remplacés par [returnM tt] (hors transcription).
    La branche du landing pad et les résultats autres que [Retire_Success], [Trap] et [Illegal_Instruction] sont remplacés par [returnM tt] (hors transcription).  Le champ
    [fetch_trigger_reentrance] de [instr_info] vaut [false] ici : [prevent_reentrance] n'est pas transcrite ; ce champ n'est lu que par [match_icount_triggers] (omise)
    et [transform_exception_context] ne lit pas [instr_info] quand l'extension H est absente ([transform_exception_context_id] : la fonction rend son contexte). *)
Definition sail_tail_core (fp: Privilege) (w: mword 32) : M unit :=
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

Definition sail_tail (w: mword 32) : M unit :=
  read_reg cur_privilege >>= fun fp => sail_tail_core fp w.

Lemma transform_exception_context_id (ctx: ExceptionContext) (info: instr_info) : transform_exception_context ctx info = returnM ctx.
Proof. unfold transform_exception_context. assert (E: currentlyEnabled Ext_H = returnM false) by reflexivity. rewrite E. reflexivity. Qed.

(** [zero_extend] de 32 à 32 bits (la branche [Illegal_Instruction] de [sail_tail_core]) est l'identité. *)
Lemma zext32 (w: mword 32) : (zero_extend w 32 : mword 32) = w.
Proof.
  apply mw_ext_gen. rewrite !uint_bv'. unfold zero_extend, extz_vec. cbn.
  unfold MachineWord.MachineWord.zero_extend.
  apply bv_zero_extend_unsigned. zify. lia.
Qed.

Lemma run_sail_tail (w: mword 32) (st: sstate) : run (sail_tail w) st = run (sail_tail_core (st cur_privilege) w) st.
Proof. unfold sail_tail. rewrite run_bind. reflexivity. Qed.

Lemma runm_sail_tail (w: mword 32) (ms: mstate) : runm (sail_tail w) ms = runm (sail_tail_core (fst ms cur_privilege) w) ms.
Proof. unfold sail_tail. rewrite runm_bind. reflexivity. Qed.

(** step.sail, [run_hart_active], l. 148 : [match ext_fetch_hook(fetch()) { ... F_Base(w) => { ... } }] ; les autres résultats du fetch sont hors transcription. *)
Definition sail_step : M unit :=
  sail_pro >>
  (fetch tt >>= fun fr =>
   match ext_fetch_hook fr with
   | F_Base w => sail_tail w
   | _ => returnM tt
   end).

Lemma add_vec_int_to_mw (a: W) : add_vec_int (to_mw a) 4 = to_mw (Zmod.add a 4).
Proof.
  apply mw_ext_gen. unfold add_vec_int. rewrite uint_add_vec. rewrite (uint_of_int 32 4) by lia. rewrite !uint_to_mw.
  rewrite Zmod.unsigned_add. change (Zmod.unsigned (4: W)) with 4. rewrite Z.add_mod_idemp_r by lia. reflexivity.
Qed.

Lemma run_pro (st: sstate) : exists b, run sail_pro st = Some (tt, supd st minstret_increment b).
Proof.
  unfold sail_pro. cbn. repeat match goal with |- context [if ?c then _ else _] => destruct c end; eexists; reflexivity.
Qed.

Lemma run_elp (st: sstate) : eq_vec (st elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
  run (is_landing_pad_expected tt) st = Some (false, st).
Proof. intros H. unfold is_landing_pad_expected. cbn -[eq_vec]. f_equal. f_equal. exact H. Qed.

Lemma run_tick (st: sstate) : run (tick_pc tt) st = Some (tt, supd st PC (st nextPC)).
Proof. unfold tick_pc. cbn. reflexivity. Qed.

Lemma run_setnext (st: sstate) : run (read_reg PC >>= fun pc => write_reg nextPC (add_vec_int pc 4)) st = Some (tt, supd st nextPC (add_vec_int (st PC) 4)).
Proof. cbn. reflexivity. Qed.

Lemma not_prot_PC : ~ prot PC. Proof. not_prot. Qed.
Lemma not_prot_nextPC : ~ prot nextPC. Proof. not_prot. Qed.
Lemma not_prot_minstret : ~ prot minstret. Proof. not_prot. Qed.
Lemma not_prot_minstret_increment : ~ prot minstret_increment. Proof. not_prot. Qed.

Lemma prot_same_supd (st: sstate) (r: register) (v: Arch.reg_type r) : ~ prot r -> prot_same st (supd st r v).
Proof. intros H r' Hr'. apply supd_other. intros E. apply H. rewrite E. exact Hr'. Qed.

Lemma prot_same_trans (a b c: sstate) : prot_same a b -> prot_same b c -> prot_same a c.
Proof. intros H1 H2 r Hr. rewrite (H2 r Hr). exact (H1 r Hr). Qed.

Lemma xreg_ne (r: register) (i: Z) : (r = minstret_increment \/ r = nextPC \/ r = minstret) -> r <> R_bitvector_32 (xreg i).
Proof.
  intros H E. unfold xreg in E. repeat (match goal with H0: context [if ?c then _ else _] |- _ => destruct c end);
    destruct H as [H|[H|H]]; rewrite H in E; discriminate E.
Qed.

Lemma run_minstret (st'': sstate) : exists st3, run (read_reg minstret_increment >>= fun inc =>
    if inc then (read_reg minstret >>= fun m => write_reg minstret (add_vec_int m 1)) else returnM tt) st'' = Some (tt, st3)
  /\ (forall r: register, r <> minstret -> st3 r = st'' r)
  /\ st3 minstret = (if st'' minstret_increment then add_vec_int (st'' minstret) 1 else st'' minstret).
Proof.
  rewrite run_bind.
  assert (Er: run (read_reg minstret_increment) st'' = Some (st'' minstret_increment, st'')) by reflexivity. rewrite Er. cbv iota beta.
  match goal with |- context [if ?b then _ else _] => destruct b eqn:E end.
  - cbn. eexists. split; [reflexivity|]. split; [intros r Hr; apply supd_other; exact (not_eq_sym Hr) | exact (supd_same st'' (R_bitvector_64 minstret) _)].
  - cbn. eexists. split; [reflexivity|]. split; [intros r Hr; reflexivity | reflexivity].
Qed.

Lemma run_tail (w: mword 32) (st1 st': sstate) :
  fam_compute w -> st1 misa = misa_coeur ->
  eq_vec (st1 elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
  run (encdec_backwards w >>= fun i => execute i) (supd st1 nextPC (add_vec_int (st1 PC) 4)) = Some (RETIRE_SUCCESS, st') ->
  exists st3, run (sail_tail w) st1 = Some (tt, st3) /\ (forall r: register, r <> PC -> r <> minstret -> st3 r = st' r) /\ st3 PC = st' nextPC
    /\ st3 minstret = (if st1 minstret_increment then add_vec_int (st1 minstret) 1 else st1 minstret).
Proof.
  intros Hw Hm Hlp R.
  destruct (dec_compute w Hw) as (ast & Hl & Hd).
  assert (Hm2: supd st1 nextPC (add_vec_int (st1 PC) 4) misa = misa_coeur) by (rewrite supd_other by discriminate; exact Hm).
  pose proof (frz_decexec_compute w _ st' Hw Hm2 R) as Hfz.
  assert (Hi': st' minstret_increment = st1 minstret_increment).
  { rewrite (Hfz minstret_increment ltac:(right; left; reflexivity)). apply supd_other. discriminate. }
  assert (Hmi: st' minstret = st1 minstret).
  { rewrite (Hfz minstret ltac:(right; right; reflexivity)). apply supd_other. discriminate. }
  rewrite run_bind, (Hd _ Hm2) in R. cbv iota beta in R.
  rewrite run_sail_tail. unfold sail_tail_core, ext_decode. rewrite run_bind, (Hd _ Hm). cbv iota beta.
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
  - rewrite M3. rewrite (supd_other st' PC _ minstret_increment ltac:(discriminate)), (supd_other st' PC _ minstret ltac:(discriminate)), Hi', Hmi. reflexivity.
Qed.

Lemma xreg_ne_PC (i: Z) : 1 <= i < 32 -> R_bitvector_32 (xreg i) <> PC.
Proof.
  intros Hi. unfold xreg.
  repeat match goal with |- context [if Z.eqb i ?k then _ else _] => destruct (Z.eqb_spec i k) end;
    first [ discriminate | (exfalso; lia) | idtac ].
Qed.

Lemma xreg_ne_minstret (i: Z) : R_bitvector_32 (xreg i) <> R_bitvector_64 minstret.
Proof.
  intros E. unfold xreg in E. repeat (match goal with H0: context [if ?c then _ else _] |- _ => destruct c end); discriminate E.
Qed.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Lemma rel_supd (st: sstate) (s: MPrivMachine) (r: register) (v: Arch.reg_type r) :
    rel st s -> r <> PC -> (forall i, r <> R_bitvector_32 (xreg i)) -> rel (supd st r v) s.
  Proof.
    intros [H1 H2] Hp Hx. split.
    - intros i Hi. rewrite supd_other by (exact (Hx i)). apply H1. exact Hi.
    - rewrite supd_other by exact Hp. exact H2.
  Qed.
  Lemma rel_same (st: sstate) (s s3: MPrivMachine) : rel st s -> same5 s s3 -> sregs s3 = sregs s -> rel st s3.
  Proof.
    intros [H1 H2] (A1 & _) G. split.
    - intros i Hi. unfold sgetr. rewrite G. exact (H1 i Hi).
    - rewrite A1. exact H2.
  Qed.

  Theorem sail_step_compute_M (st: sstate) (mem: pmem) (s: MPrivMachine) (reg1 reg2: PMA_Region) (z: Z) :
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
    (forall w: mword 32, uint w = z -> fam_compute w) ->
    eq_vec (st elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
    exists st'' s'', runm sail_step (st, mem) = Some (tt, (st'', mem))
      /\ exec_free (run1 RV32IM) s = ONormal tt s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ getMem s''.(mpbase).(MetricRiscvMachine.getMachine) = getMem s.(mpbase).(MetricRiscvMachine.getMachine)
      /\ exists b, run sail_pro st = Some (tt, supd st minstret_increment b)
           /\ st'' minstret = (if b then add_vec_int (st minstret) 1 else st minstret).
  Proof.
    intros HI Hrel Hmr Hc Ha Hh Hhi Hm1 Hr1 Hal1 Hm2 Hr2 Hal2 Hg Hx Hl Hsn Hz3 Hfam Hlp.
    (* prologue *)
    destruct (run_pro st) as (b & Hpro). set (st1 := supd st minstret_increment b) in *.
    assert (Hps1: prot_same st st1) by exact (prot_same_supd st minstret_increment b not_prot_minstret_increment).
    assert (HI1: InvM st1 (mpcsrs s)) by exact (invM_noncsr st st1 _ Hps1 HI).
    assert (Hrel1: rel st1 s) by (apply rel_supd; [exact Hrel | discriminate | intros i; apply xreg_ne; left; reflexivity]).
    assert (Hmisa: st1 misa = misa_coeur) by exact (InvM_misa _ _ HI1).
    (* fetch *)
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
    (* spécification *)
    assert (HlW: Memory.load_Z (width := 32) (getMem (MetricRiscvMachine.getMachine (mpbase s))) (spc s) 4 = Some (uint W)) by exact (eq_trans Hl (f_equal Some (eq_sym Hz))).
    destruct (spec_step_compute s W HfW Hg Hx HlW) as (s3 & s4 & s5 & S3 & G3 & E4 & S34 & E5 & R1 & R2 & R3 & R4 & R5 & R6).
    (* exécution côté Sail *)
    set (st2 := supd st1 nextPC (add_vec_int (st1 PC) 4)).
    assert (Hps2: prot_same st1 st2) by exact (prot_same_supd st1 nextPC _ not_prot_nextPC).
    assert (Hcs3: mpcsrs s3 = mpcsrs s) by (destruct S3 as (_ & _ & X & _); exact X).
    assert (HI2: InvM st2 (mpcsrs s3)) by (rewrite Hcs3; exact (invM_noncsr st1 st2 _ Hps2 HI1)).
    assert (Hrel2: rel st2 s3).
    { apply rel_supd; [exact (rel_same st1 s s3 Hrel1 S3 G3) | discriminate | intros i; apply xreg_ne; right; left; reflexivity]. }
    assert (Hmisa2: st2 misa = misa_coeur) by (unfold st2; rewrite supd_other by discriminate; exact Hmisa).
    destruct (InvM_decexec_compute W st2 s3 HfW HI2 Hrel2) as (st' & s4' & R & E & Rel' & HI').
    assert (Es: ONormal tt s4 = ONormal tt s4') by exact (eq_trans (eq_sym E4) E).
    injection Es as Hs4. subst s4'.
    pose proof (frz_decexec_compute W st2 st' HfW Hmisa2 R) as Hnp.
    assert (Hlp1: eq_vec (st1 elp) (landing_pad_bits_backwards LP_EXPECTED) = false) by (unfold st1; rewrite supd_other by discriminate; exact Hlp).
    destruct (run_tail W st1 st' HfW Hmisa Hlp1 R) as (st3 & Rt & F3 & P3 & Mi3).
    exists st3, s5.
    (* runm *)
    refine (conj _ _).
    { unfold sail_step. unfold bind0. rewrite runm_bind. rewrite (run_to_runm sail_pro st st1 tt mem Hpro). cbv iota beta.
      rewrite runm_bind, Hrun. unfold ext_fetch_hook. cbv iota beta.
      rewrite (run_to_runm (sail_tail W) st1 st3 tt mem Rt). reflexivity. }
    refine (conj E5 _).
    destruct S3 as (A1 & A2 & A3 & A4 & A5 & A6). destruct S34 as (B1 & B2 & B3 & B4 & B5 & B6).
    assert (Hnp2: st' nextPC = add_vec_int (st1 PC) 4) by (rewrite (Hnp nextPC ltac:(left; reflexivity)); unfold st2; apply supd_same).
    assert (Hsn4: snpc s4 = snpc s) by (rewrite B2, A2; reflexivity).
    assert (Hps': prot_same st' st3).
    { intros r Hr. apply F3; [intro Hq; apply not_prot_PC; rewrite <- Hq; exact Hr | intro Hq; apply not_prot_minstret; rewrite <- Hq; exact Hr]. }
    refine (conj _ (conj _ (conj _ _))).
    - split.
      + intros i Hi. rewrite (F3 _ (xreg_ne_PC i Hi) (xreg_ne_minstret i)). rewrite (proj1 Rel' i Hi). unfold sgetr. rewrite R1. reflexivity.
      + rewrite P3, Hnp2. unfold st1 at 1. rewrite supd_other by discriminate. rewrite (proj2 Hrel). rewrite add_vec_int_to_mw.
        rewrite R2, Hsn4, Hsn. reflexivity.
    - rewrite R3, R2. reflexivity.
    - rewrite R4. exact (invM_noncsr st' st3 _ Hps' HI').
    - split; [rewrite R6, B5, A5; reflexivity|].
      exists b. split; [exact Hpro|].
      rewrite Mi3. unfold st1. rewrite supd_same, (supd_other st minstret_increment b minstret ltac:(discriminate)). reflexivity.
  Qed.

End S.
