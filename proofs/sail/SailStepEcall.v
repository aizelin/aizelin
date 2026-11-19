(** * Le pas d'ECALL en mode Machine : entrée en trap

    [sail_step_ecall_M_cond] : pour le mot 0x00000073 ([ecall]) lu par le fetch en mode Machine, [sail_step] (avec la branche [Trap] transcrite de [try_step] : [SailStepA.sail_tail_core])
    et [exec_free (run1 RV32IM)] (qui rend [OEarly] : la spécification termine le cycle par [EndCycleEarly], pas par [endCycleNormal]) aboutissent à des états en relation qui conservent [InvM],
    en mode Machine des deux côtés.  Ce que dit [rel] : les registres entiers et le pc ; ce que disent les CSR de trap, c'est [InvM] ([csr_rel], [mst_rel], [mtv_rel]) avec [mpcsrs] de la spécification.
    En clair, depuis l'état de Sail : [mcause] = 11, [mepc] = pc de l'[ecall], pc d'arrivée = base de [mtvec] (mode direct), [mstatus] = [trap_ms] (MPP, MPIE, MIE).  Côté spécification
    [snpc s'' = spc s'' + 4] (le pc d'arrivée est [mtvec], [trap_result]).

    La branche [Trap] n'incrémente pas [minstret] (instruction non retirée).  Le décodage Sail du mot ([dec_ECALL_h] : [encdec_backwards] rend [ECALL ()]) est une HYPOTHÈSE de section, comme
    [SailStepMret.dec_MRET_h] : lemme non encore démontré (génération longue, hors rejeu).

    Axiomes : ceux de [SailInvMsEv], [SailTrapEq] et [SailStepB]. *)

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
  Aizelin.Sail.SailTrap Aizelin.Sail.SailTrapSpec Aizelin.Sail.SailTrapEq
  Aizelin.Sail.SailDecExecA Aizelin.Sail.SailStepSpec Aizelin.Sail.SailStepSpecRun Aizelin.Sail.SailFetchLinkM Aizelin.Sail.SailStepA Aizelin.Sail.SailStepMret.
Import Defs.
Local Open Scope Z_scope.

Lemma execute_ECALL_dispatch (u: unit) : execute (ECALL u) = execute_ECALL u.
Proof. reflexivity. Qed.

Lemma decode_ecall : decode RV32IM 0x73 = CSRInstruction Ecall.
Proof. vm_compute. reflexivity. Qed.

Lemma nwfr_leak_ecall : nwfr (LeakageOfInstr.leakage_of_instr getRegister (CSRInstruction Ecall)).
Proof. cbn; nwfi. Qed.

Lemma run_handle_exception_unfold (ctx: ExceptionContext) (st: sstate) :
  run (handle_exception ctx) st = run (exception_handler (st cur_privilege) ctx (st PC) >>= fun w => set_next_pc w) st.
Proof. unfold handle_exception. reflexivity. Qed.

Lemma run_next_rd {A} (r: register) (k: Arch.reg_type r -> monad exception A) (st: sstate) :
  run (Interface.Next (Interface.RegRead r None) k) st = run (k (st r)) st.
Proof. reflexivity. Qed.

(** La branche [Trap] de [sail_tail] : [transform_exception_context] est l'identité, puis [exception_handler] et [set_next_pc] (c'est [handle_exception]), puis [tick_pc]. *)
Lemma run_tail_trap (w: mword 32) (st1 stH: sstate) (ast: instruction) (p: Privilege) (ctx: ExceptionContext) :
  is_lpad_instruction ast = false ->
  (forall st: sstate, run (encdec_backwards w) st = Some (ast, st)) ->
  eq_vec (st1 elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
  let st2 := supd st1 nextPC (add_vec_int (st1 PC) 4) in
  run (execute ast) st2 = Some (Trap (p, ctx, st2 PC), st2) ->
  st2 cur_privilege = p ->
  run (handle_exception ctx) st2 = Some (tt, stH) ->
  run (sail_tail w) st1 = Some (tt, supd stH PC (stH nextPC)).
Proof.
  intros Hl Hd Hlp st2 Rex Hp Rh.
  rewrite (run_handle_exception_unfold ctx st2) in Rh. rewrite Hp in Rh. rewrite run_bind in Rh.
  unfold st2 in Rh, Rex, Hp.
  rewrite run_sail_tail. unfold sail_tail_core, ext_decode. rewrite run_bind, (Hd st1). cbv iota beta.
  assert (Eand: run (and_boolM (is_landing_pad_expected tt) (returnM (negb (is_lpad_instruction ast)))) st1 = Some (false, st1)).
  { unfold and_boolM. rewrite run_bind, (run_elp _ Hlp). cbv iota beta. reflexivity. }
  rewrite run_bind, Eand. cbv iota beta.
  rewrite run_bind0, run_setnext. cbv iota beta.
  rewrite run_bind, Rex. cbv iota beta.
  rewrite run_bind, run_ret. cbv iota beta.
  rewrite run_bind, transform_exception_context_id. rewrite run_ret. cbv iota beta.
  rewrite run_bind. destruct (run (exception_handler p ctx (supd st1 nextPC (add_vec_int (st1 PC) 4) PC)) (supd st1 nextPC (add_vec_int (st1 PC) 4))) as [[npc stX]|] eqn:Eh; [|discriminate Rh].
  cbv iota beta in Rh |- *. rewrite run_bind0, Rh. cbv iota beta. rewrite run_tick. reflexivity.
Qed.

Section S.
  Context {Mem: map.map W Init.Byte.byte} {Registers: map.map Register W}.
  Context {Regs_ok: map.ok Registers} {Mem_ok: map.ok Mem}.
  Local Notation rel := (@rel Mem Registers).

  Variable dec_ECALL_h : forall (w: mword 32) (st: sstate), known w 0xFFFFFFFF 0x73 -> run (encdec_backwards w) st = Some (ECALL tt, st).

  Theorem sail_step_ecall_M_cond (st: sstate) (mem: pmem) (s: MPrivMachine) (reg1 reg2: PMA_Region) (z: Z) :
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
    z = 0x73 ->
    eq_vec (st elp) (landing_pad_bits_backwards LP_EXPECTED) = false ->
    exists st'' s'', runm sail_step (st, mem) = Some (tt, (st'', mem))
      /\ exec_free (run1 RV32IM) s = OEarly s''
      /\ rel st'' s'' /\ snpc s'' = Zmod.add (spc s'') 4 /\ InvM st'' (mpcsrs s'')
      /\ st'' cur_privilege = Machine /\ mpmode s'' = Spec.Machine.Machine
      /\ uint (st'' mcause) = 11 /\ st'' mepc = st PC
      /\ st'' PC = concat_vec (_get_Mtvec_Base (st mtvec)) (('b"00") : mword 2)
      /\ st'' mstatus = trap_ms (st mstatus) Machine.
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
    assert (HuW: uint W = 0x73) by exact (eq_trans Hz Hzc).
    assert (HkW: known W 0xFFFFFFFF 0x73) by (apply (known_of_uint W 0x73 0xFFFFFFFF 0x73 HuW); vm_compute; reflexivity).
    assert (HlW: Memory.load_Z (width := 32) (getMem (MetricRiscvMachine.getMachine (mpbase s))) (spc s) 4 = Some (uint W)) by exact (eq_trans Hl (f_equal Some (eq_sym Hz))).
    set (st2 := supd st1 nextPC (add_vec_int (st1 PC) 4)).
    assert (Hps2: prot_same st1 st2) by exact (prot_same_supd st1 nextPC _ not_prot_nextPC).
    assert (Hps12: prot_same st st2) by exact (prot_same_trans _ _ _ Hps1 Hps2).
    assert (Hoth: forall r: register, r <> nextPC -> r <> minstret_increment -> st2 r = st r).
    { intros r H1 H2. unfold st2, st1. rewrite (supd_other _ nextPC _ r (not_eq_sym H1)). apply supd_other. exact (not_eq_sym H2). }
    assert (Hc2: st2 cur_privilege = Machine) by (rewrite (Hoth cur_privilege ltac:(discriminate) ltac:(discriminate)); exact Hc).
    assert (Hlp1: eq_vec (st1 elp) (landing_pad_bits_backwards LP_EXPECTED) = false) by (unfold st1; rewrite supd_other by discriminate; exact Hlp).
    assert (Hrel3: forall s3, same5 s s3 -> sregs s3 = sregs s -> rel st2 s3).
    { intros s3 S3 G3. apply rel_supd; [exact (rel_same st1 s s3 Hrel1 S3 G3) | discriminate | intros i; apply xreg_ne; right; left; reflexivity]. }
    assert (HIs3: forall s3, same5 s s3 -> InvM st2 (mpcsrs s3)).
    { intros s3 (_ & _ & A3 & _). rewrite A3. exact (invM_noncsr st st2 _ Hps12 HI). }
    assert (Hsm3: forall s3, same5 s s3 -> mpmode s3 = Spec.Machine.Machine) by (intros s3 (_ & _ & _ & A4 & _); rewrite A4; exact Hsm).
    assert (Hdc: decode RV32IM (uint W) = CSRInstruction Ecall) by exact (eq_trans (f_equal (decode RV32IM) HuW) decode_ecall).
    assert (Hleak: nwfr (LeakageOfInstr.leakage_of_instr getRegister (decode RV32IM (uint W)))) by (rewrite Hdc; exact nwfr_leak_ecall).
    destruct (spec_step_gen_early s W Hleak
                (fun s3 S3 G3 => match InvM_ecall st2 s3 Machine (HIs3 s3 S3) (Hrel3 s3 S3 G3) (or_introl eq_refl) Hc2 (Hsm3 s3 S3) with
                                 | ex_intro _ st1x (ex_intro _ s4' (conj _ (conj _ (conj E _)))) => ex_intro _ s4' (eq_trans (f_equal (fun i => exec_free (Execute.execute i) s3) Hdc) E) end) Hg Hx HlW)
      as (s3 & s4 & S3 & G3 & E4 & E5).
    destruct (InvM_ecall st2 s3 Machine (HIs3 s3 S3) (Hrel3 s3 S3 G3) (or_introl eq_refl) Hc2 (Hsm3 s3 S3)) as (st1x & s4' & Rex & Rh & E & Rel & HI' & Hpv & Hmd').
    assert (E': exec_free (Execute.execute (decode RV32IM (uint W))) s3 = OEarly s4') by (rewrite Hdc; exact E).
    assert (Es: OEarly s4 = OEarly s4') by exact (eq_trans (eq_sym E4) E').
    injection Es as Hs4. subst s4'.
    destruct (exec_Ecall s3 11 (or_introl (conj (Hsm3 s3 S3) eq_refl))) as (s0 & E0 & (_ & _ & Pc & Nc & _)).
    rewrite E in E0. injection E0 as Hs0. subst s0.
    assert (Hmtv: mtv_rel st2 (mpcsrs s3)) by (destruct (HIs3 s3 S3) as ((_ & _ & H3 & _) & _ & _); exact H3).
    destruct (hyps_ecall Machine) as (Hgen & Hval & Hgva).
    destruct (run_handle_exception (ctx_ecall Machine) None Hgen Hval Hgva eq_refl eq_refl st2 Machine (or_introl eq_refl) Hc2 (mtv_dir st2 _ Hmtv))
      as (stH & RH & M1 & C1 & V1 & E1 & P1 & T1 & F1).
    assert (HH: st1x = stH) by (rewrite Rh in RH; injection RH as HH; exact HH). subst st1x.
    assert (Rfull: run (execute (ECALL tt)) st2 = Some (Trap (Machine, ctx_ecall Machine, st2 PC), st2)) by (rewrite execute_ECALL_dispatch; exact Rex).
    pose proof (run_tail_trap W st1 stH (ECALL tt) Machine (ctx_ecall Machine) eq_refl (fun st => dec_ECALL_h W st HkW) Hlp1 Rfull Hc2 Rh) as Rt.
    exists (supd stH PC (stH nextPC)), s4.
    refine (conj _ (conj E5 _)).
    { unfold sail_step. unfold bind0. rewrite runm_bind. rewrite (run_to_runm sail_pro st st1 tt mem Hpro). cbv iota beta.
      rewrite runm_bind, Hrun. unfold ext_fetch_hook. cbv iota beta.
      rewrite (run_to_runm (sail_tail W) st1 _ tt mem Rt). reflexivity. }
    refine (conj Rel (conj _ (conj HI' (conj Hpv (conj Hmd' (conj _ (conj _ (conj _ _)))))))).
    - rewrite Nc, Pc. reflexivity.
    - rewrite supd_other by discriminate. rewrite C1. apply trap_mcause_val; [vm_compute; reflexivity | change (2 ^ 31) with 2147483648; lia].
    - rewrite supd_other by discriminate. rewrite E1. exact (Hoth PC ltac:(discriminate) ltac:(discriminate)).
    - rewrite supd_same. rewrite T1. rewrite (Hoth mtvec ltac:(discriminate) ltac:(discriminate)). reflexivity.
    - rewrite supd_other by discriminate. rewrite M1. rewrite (Hoth mstatus ltac:(discriminate) ltac:(discriminate)). reflexivity.
  Qed.
End S.
