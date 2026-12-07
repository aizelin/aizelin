(** * J6 : le cycle complet d'une trap.

    [trap_cycle] enchaîne, depuis la machine arrivée au vecteur de trap en mode M : [trap_entry]
    ([trap_entry_correct]), le tremplin d'arguments ([tramp_correct]), le noyau compilé
    ([kernel_trap_compiled_nt], trace oubliée) et [trap_exit] ([trap_exit_a0_correct]), à travers
    [tramp_kernel_exit].  La mémoire d'arrivée de [trap_entry] est décrite en logique de séparation
    par [KStore.entry_mem_array]. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import compiler.util.Common.
Require Import riscv.Platform.MinimalLogging bedrock2.MetricLogging riscv.Platform.MetricMinimal.
Require Import riscv.Utility.Utility riscv.Utility.Encode coqutil.Map.SortedList coqutil.Tactics.fwd.
Require Import compiler.MemoryLayout compiler.StringNameGen riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MMIO bedrock2.FE310CSemantics coqutil.Map.SortedListZ.
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom.
Require Import processor.KernelProgs.
Require Import processor.KernelPmpProc.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Utility.runsToNonDet.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Section Cycle.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.
  Local Notation word := (bits 32).
  Local Notation RiscvMachine := MetricRiscvMachine.
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

  Lemma no_inv_entry ie : forall i, In i (entry_prog ie) -> GoFlatToRiscv.not_InvalidInstruction i.
  Proof.
    intros i Hi. unfold entry_prog, entry_tail, entry_c, save_code, save_list, save_regs in Hi.
    cbn [app map] in Hi. repeat (destruct Hi as [ <- | Hi ]; [exact I|]). destruct Hi.
  Qed.

  (** Une mémoire qui satisfait [A * P] satisfait [A * eq mH] pour un certain [mH] qui satisfait [P]. *)
  Lemma sep_to_eq (A P : mem32 -> Prop) (m : mem32) :
    (A * P)%sep m -> exists mH, P mH /\ (A * eq mH)%sep m.
  Proof.
    intros (mA & mP & Hs & HA & HP). exists mP. split; [exact HP|].
    exists mA, mP. split; [exact Hs|]. split; [exact HA|reflexivity].
  Qed.

  (** [LowerPipeline.machine_ok] sans la clause [sp = stack_pastend] : à l'arrivée d'un trap, [sp] est
      celui du programme utilisateur ; c'est [trap_entry] qui installe la pile du noyau. *)
  Definition machine_ok_in (p_functions stack_start stack_pastend : word) (finstrs : list Instruction)
             (mH : mem32) (Rdata Rexec : mem32 -> Prop) (mach : MetricRiscvMachine) : Prop :=
    (compiler.SeparationLogic.program RV32IM p_functions finstrs *
     LowerPipeline.mem_available stack_start stack_pastend * Rdata * Rexec * eq mH)%sep (getMem mach) /\
    PropSet.subset (footpr.footpr (compiler.SeparationLogic.program RV32IM p_functions finstrs * Rexec)%sep)
                   (PropSet.of_list (getXAddrs mach)) /\
    Zmod.unsigned (getPc mach) mod 4 = 0 /\
    getNextPc mach = Zmod.add (getPc mach) (bits.of_Z 32 4) /\
    regs_initialized.regs_initialized (getRegs mach) /\
    Primitives.valid_machine mach.

  Definition ctx_of (cbase : word) (p : nat) : word := Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat p)).
  Definition tramp_of (entry : word) (ie : Z) : word := Utility.add (adv entry 41) (ZToReg ie).
  Definition ret_of (entry : word) : word := Utility.add (adv entry 41) (ZToReg 4).

  (** Tout le code exécutable de la trap : tremplin, sortie et code d'entrée (que le noyau compilé laisse
      exécutable, pour que la trap suivante puisse y entrer). *)
  (** Le code des trois programmes utilisateur (0x2000, 0x3000 et, pour le processus 2, 0x1C00 ; voir [KernelProgs.v]) : exécutable, donc conservé comme
      tel par le noyau compilé, et dans l'empreinte du noyau (la PMP de [boot.s] ne permet pas de l'écrire). *)
  Definition RuserCode : mem32 -> Prop :=
    (compiler.SeparationLogic.program RV32IM (ZToReg 0x2000 : word) prod_prog *
     (compiler.SeparationLogic.program RV32IM (ZToReg 0x3000 : word) cons_prog *
      compiler.SeparationLogic.program RV32IM (ZToReg 0x1C00 : word) idle_prog))%sep.

  Definition RexE (entry : word) (ie it : Z) : mem32 -> Prop :=
    RexecKx (tramp_of entry ie) it (ret_of entry)
      (compiler.SeparationLogic.program RV32IM entry (entry_prog ie) * RuserCode)%sep.

  Lemma ctx_load_val (cbase : word) (ctxs : list word) p k R (m : mem32) :
    (36 * p + k < length ctxs)%nat ->
    (array scalar32 (bits.of_Z 32 4) cbase ctxs * R)%sep m ->
    Memory.load_Z m (slot (ctx_of cbase p) (4 * Z.of_nat k)) 4
    = Some (Zmod.unsigned (nth (36 * p + k) ctxs (bits.of_Z 32 0))).
  Proof.
    intros Hi Hm.
    destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) cbase (36 * p + k) ctxs R m Hi Hm) as (Rest & Hc & _).
    unfold ctx_of. rewrite slot_addr.
    refine (eq_trans (Scalars.load_Z_of_sep Syntax.access_size.four _ _ _ _ Hc) _).
    f_equal. cbv [Scalars.truncate_Z]. cbn.
    change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
    pose proof (bits.unsigned_range (nth (36 * p + k) ctxs (bits.of_Z 32 0)) ltac:(lia)) as Hr.
    apply Z.mod_small. exact Hr.
  Qed.

  Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).

  Lemma nth_saves_ctxs_far0 p (regs : regsT) L : forall ctxs i,
    (forall ro, In ro L -> (36 * p + Z.to_nat (snd ro / 4) <> i /\ 36 * p + Z.to_nat (snd ro / 4) < length ctxs)%nat) ->
    nth i (saves_ctxs p regs L ctxs) (bits.of_Z 32 0) = nth i ctxs (bits.of_Z 32 0).
  Proof.
    induction L as [|ro L IH]; intros ctxs i H; [reflexivity|].
    cbn [saves_ctxs fold_left].
    change (nth i (saves_ctxs p regs L (setn (36 * p + Z.to_nat (snd ro / 4)) (getReg regs (fst ro)) ctxs)) (bits.of_Z 32 0)
            = nth i ctxs (bits.of_Z 32 0)).
    destruct (H ro (or_introl eq_refl)) as [Hne Hlt].
    rewrite IH.
    - apply nth_setn_other; [exact Hlt|lia].
    - intros ro' Hro'. destruct (H ro' (or_intror Hro')) as [A B]. split; [exact A|].
      rewrite length_setn by exact Hlt. exact B.
  Qed.

  Ltac solve_len0 := first [ lia | (rewrite length_setn; solve_len0) ].

  (** Le mot 0 de chaque contexte n'est jamais touché par la sauvegarde d'entrée. *)
  Lemma nth_entry_ctxs_zero p (regs : regsT) (h : HW) ctxs npn j :
    (p < npn)%nat -> (j < npn)%nat -> length ctxs = (36 * npn)%nat ->
    nth (36 * j) (entry_ctxs p regs h ctxs) (bits.of_Z 32 0) = nth (36 * j) ctxs (bits.of_Z 32 0).
  Proof.
    intros Hp Hj Hl.
    assert (Hsl: forall ro, In ro save_list -> (36 * p + Z.to_nat (snd ro / 4) <> 36 * j /\
                                              36 * p + Z.to_nat (snd ro / 4) < length ctxs)%nat).
    { intros ro Hro. cbv [save_list] in Hro. apply in_map_iff in Hro as [ r [ <- Hr ] ]. cbn [snd].
      pose proof (save_regs_range (width := 32) r Hr) as Rg.
      assert (Hd: Z.to_nat (4 * r / 4) = Z.to_nat r) by (rewrite Z.mul_comm, Z.div_mul by lia; reflexivity).
      rewrite Hd. split; lia. }
    assert (Hl0: length (saves_ctxs p regs save_list ctxs) = length ctxs).
    { apply length_saves_ctxs. intros ro Hro. destruct (Hsl ro Hro) as [_ H2]. exact H2. }
    unfold entry_ctxs.
    rewrite nth_setn_other by solve_len0.
    rewrite nth_setn_other by solve_len0.
    rewrite nth_setn_other by solve_len0.
    rewrite nth_setn_other by solve_len0.
    exact (nth_saves_ctxs_far0 p regs save_list ctxs _ Hsl).
  Qed.

  Theorem trap_cycle :
    forall p_funcs stack_hi,
    forall (cur cbase qbase tdom tsrc tdst ne cap curp : word) (ctxs : list word)
           (qs : list (list word * list word)) (doms srcs dsts : list word) (npn nen capn : nat)
           (R : mem32 -> Prop) (mH : mem32) stack_lo (Rdata00 : mem32 -> Prop) (b_in : RiscvMachine) (h0 : HW)
           (entry : word) (ie it : Z),
      (Separation.sep (Separation.sep (Separation.sep (Scalars.scalar32 cur curp)
          (Scalars.scalar32 (cur + bits.of_Z 32 4)%Zmod (N2W npn)))
          (KArrs cbase qbase tdom tsrc tdst capn ctxs qs doms srcs dsts)) R) mH ->
      ne = N2W nen -> cap = N2W capn ->
      (0 < npn)%nat -> length ctxs = (36 * npn)%nat -> length qs = nen ->
      length doms = npn -> length srcs = nen -> length dsts = nen ->
      (W2N curp < npn)%nat ->
      (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = capn)%nat) ->
      Z.of_nat (npn + nen + capn)%nat < 2 ^ 20 ->
      req_stack_size_kernel <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / SeparationLogic.bytes_per_word ->
      Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod SeparationLogic.bytes_per_word = 0 ->
      (* l'entrée *)
      getPc b_in = entry ->
      ZToReg (h_mscratch h0) = ctx_of cbase (W2N curp) ->
      nth (36 * W2N curp + 35) ctxs (bits.of_Z 32 0) = stack_hi ->
      Zmod.unsigned entry mod 4 = 0 -> Zmod.unsigned entry + 4 * 42 < 2 ^ 32 ->
      (Zmod.unsigned (ctx_of cbase (W2N curp)) + 144 <= Zmod.unsigned entry \/
       Zmod.unsigned entry + 168 <= Zmod.unsigned (ctx_of cbase (W2N curp))) ->
      Utility.remu (tramp_of entry ie) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (tramp_of entry ie) mod 4 = 0 ->
      (* le tremplin et le noyau *)
      Utility.add (adv (tramp_of entry ie) 9) (ZToReg it) = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) ->
      Utility.remu (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) mod 4 = 0 ->
      Zmod.unsigned (ret_of entry) mod 4 = 0 ->
      Zmod.unsigned stack_hi mod 4 = 0 -> Zmod.unsigned stack_hi + 144 <= 2 ^ 32 ->
      machine_ok_in p_funcs stack_lo stack_hi instrs_kernel mH
        (RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] Rdata00)
        (RexE entry ie it) b_in ->
      (* le bloc de contexte est disjoint de tout le code exécutable *)
      (forall b, footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                                  (RexE entry ie it)) b ->
         forall o, zone_p o -> forall i, (i < 4)%nat ->
           b <> Zmod.add (slot (ctx_of cbase (W2N curp)) o) (bits.of_Z 32 (Z.of_nat i))) ->
      CtxCfg npn ctxs ->
      @hw_okM 32 h0 ->
      Zmod.unsigned cbase mod 4 = 0 -> Zmod.unsigned cbase + 144 * Z.of_nat npn <= 2 ^ 32 ->
      RT (mkMPrivMachine b_in (of_hw h0) Machine) PostU ->
      exists b1 : RiscvMachine,
        getPc b1 = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) /\
        RT (mkMPrivMachine b1 (of_hw (hclr (hs_mscratch h0 0))) Machine)
           (fun s => exists b', s = mkMPrivMachine b' (of_hw (hclr (hs_mscratch h0 0))) Machine /\
              KPostM p_funcs (ret_of entry) stack_lo stack_hi
                (RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] Rdata00)
                (RexE entry ie it) cur cbase qbase tdom tsrc tdst curp
                (entry_ctxs (W2N curp) (getRegs b_in) h0 ctxs) qs doms srcs dsts npn nen capn R b' /\
              exists sf, ExitFinalA (ret_of entry)
                (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)))
                (hclr (hs_mscratch h0 0)) b' sf /\
                RT sf PostU).
  Proof.
    intros p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
      R mH stack_lo Rdata00 b_in h0 entry ie it HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
      Hpc_in Hmscr Hksp Hea Her Hdisj Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4 Hmok Hcodefar HCfg Hhw Hca Hcb Hrt.
    destruct b_in as [ m0 mc0 ].
    unfold machine_ok_in in Hmok.
    destruct Hmok as (Hmem & Hsub & Hal4 & Hnpc & Hinit & Hvalid).
    set (p := W2N curp) in *.
    set (ctx := ctx_of cbase p) in *.
    set (args := [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap]) in *.
    pose proof (sep_eq_mem _ _ _ _ Hmem HM) as HP0.
    eassert (Harr: (array scalar32 (bits.of_Z 32 4) cbase ctxs * ?[R1])%sep (getMem (mkMetricRiscvMachine m0 mc0))).
    { unfold KArrs in HP0. ecancel_assumption. }
    assert (Hctxu: Zmod.unsigned ctx = Zmod.unsigned cbase + 144 * Z.of_nat p).
    { exact (ctx_unsigned cbase npn p Hcur Hcb). }
    assert (Hca': Zmod.unsigned ctx mod 4 = 0) by (rewrite Hctxu; Z.div_mod_to_equations; lia).
    assert (Hcr': Zmod.unsigned ctx + 144 <= 2 ^ 32) by (rewrite Hctxu; lia).
    assert (Hrd: forall o, zone_p o -> exists z, Memory.load_Z (getMem (mkMetricRiscvMachine m0 mc0)) (slot ctx o) 4 = Some z).
    { intros o (Ho1 & Ho2).
      assert (Hk: o = 4 * Z.of_nat (Z.to_nat (o / 4))) by (rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); Z.div_mod_to_equations; lia).
      rewrite Hk. eexists. eapply (ctx_load_val cbase ctxs p (Z.to_nat (o / 4)) _); [|exact Harr].
      rewrite Hl1. assert (o / 4 < 36) by (Z.div_mod_to_equations; lia). lia. }
    assert (Hcode_e: CodeAt (getMem (mkMetricRiscvMachine m0 mc0)) entry (entry_prog ie)).
    { eapply program_CodeAt; [apply no_inv_entry|]. unfold RexE, RexecKx, RexecK in Hmem. ecancel_assumption. }
    assert (Hxa_e : XAt (getXAddrs (mkMetricRiscvMachine m0 mc0)) entry 42).
    { assert (Hlen : length (entry_prog ie) = 42%nat) by reflexivity.
      rewrite <- Hlen. apply program_XAt.
      pose proof (footpr.footpr_sep_subset_r _ _ _ Hsub) as H1. unfold RexE, RexecKx in H1.
      pose proof (footpr.footpr_sep_subset_r _ _ _ H1) as H2.
      exact (footpr.footpr_sep_subset_l _ _ _ H2). }
    assert (Hksp_val: Memory.load_Z (getMem (mkMetricRiscvMachine m0 mc0)) (slot ctx 140) 4 = Some (Zmod.unsigned stack_hi)).
    { rewrite <- Hksp. exact (ctx_load_val cbase ctxs p 35 _ _ ltac:(rewrite Hl1; lia) Harr). }
    pose proof (trap_entry_correct (Hw := eq_refl) entry ctx ie (getRegs (mkMetricRiscvMachine m0 mc0))
                  (getMem (mkMetricRiscvMachine m0 mc0)) (getXAddrs (mkMetricRiscvMachine m0 mc0)) (getLog (mkMetricRiscvMachine m0 mc0)) h0
                  Hea Her Hmscr Hca' Hcr' Hdisj Hcode_e Hxa_e Hrd Hrem_t) as TE.
    destruct TE as (regs' & mem' & xa' & h' & ksp & T & Hh' & Hksp' & Hra1 & Hsp1 & Hr5 & Hoth & Hsaves & Hl8 & Hl128
                    & Hl132 & Hl136 & Hunch & Hmeq & Hxeq & Hmapoth & Hmap1 & Hmap2 & Hmap5).
    assert (Hkspw: ksp = Zmod.unsigned stack_hi) by congruence.
    destruct (T _ PostU (fun s' H => H)
       (conj Hhw (ex_intro _ m0 (ex_intro _ mc0 (conj eq_refl (conj Hpc_in
          (conj (eq_trans Hnpc (f_equal (fun x => Zmod.add x (bits.of_Z 32 4)) Hpc_in)) (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))))))
       Hrt) as (s1 & HQ & HR1).
    destruct HQ as (Hok1 & m1 & mc1 & -> & Hpc1 & Hnp1 & Hr1 & Hm1 & Hx1 & Hlg1).
    subst h'.
    set (regs0 := getRegs (mkMetricRiscvMachine m0 mc0)) in *.
    assert (Hmeq': mem' = stw ctx 136 (ZToReg (h_mtval h0)) (stw ctx 132 (ZToReg (h_mcause h0))
                    (stw ctx 128 (ZToReg (h_mepc h0)) (stw ctx 8 (getReg regs0 2)
                      (saves_mem ctx regs0 save_list (getMem (mkMetricRiscvMachine m0 mc0))))))).
    { rewrite Hmeq. do 4 f_equal. apply saves_mem_congr. intros ro Hro. cbv [save_list] in Hro.
      apply in_map_iff in Hro as [ r [ <- Hr ] ]. cbn [fst]. apply getReg_setReg_diff.
      intros E. subst r. exact (not_in_save_regs_2 Hr). }
    eassert (Hall: (array scalar32 (bits.of_Z 32 4) cbase (entry_ctxs p regs0 h0 ctxs) * ?[R2])%sep mem').
    { eapply entry_mem_array; [rewrite Hl1; lia|exact Harr|exact Hmeq']. }
    assert (HAP': (Separation.sep
        (Separation.sep (Separation.sep (Separation.sep
           (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
           (LowerPipeline.mem_available stack_lo stack_hi))
           (RdataK stack_hi args Rdata00))
           (RexE entry ie it))
        (Separation.sep (Separation.sep (Separation.sep (Scalars.scalar32 cur curp)
           (Scalars.scalar32 (cur + bits.of_Z 32 4)%Zmod (N2W npn)))
           (KArrs cbase qbase tdom tsrc tdst capn (entry_ctxs p regs0 h0 ctxs) qs doms srcs dsts)) R)) mem').
    { unfold KArrs in *. ecancel_assumption. }
    destruct (sep_to_eq _ _ _ HAP') as (mH' & HP' & Hmem').
    (* l'état d'arrivée au tremplin *)
    assert (Hpcb1: getPc (mkMetricRiscvMachine m1 mc1) = tramp_of entry ie) by exact Hpc1.
    assert (Hxsub: forall b, In b xa' -> In b (getXAddrs (mkMetricRiscvMachine m0 mc0))).
    { intros b Hb. rewrite Hxeq in Hb.
      apply inv_sub in Hb. apply inv_sub in Hb. apply inv_sub in Hb. apply inv_sub in Hb.
      exact (saves_xa_sub _ _ _ _ Hb). }
    assert (Hzs: forall ro, In ro save_list -> zone_p (snd ro)).
    { intros ro Hro. cbv [save_list] in Hro. apply in_map_iff in Hro as [ r [ <- Hr ] ]. cbn [snd].
      pose proof (save_regs_range (width := 32) r Hr) as Rg.
      split; [split; lia|rewrite Z.mul_comm; apply Z.mod_mul; lia]. }
    assert (Hz8: zone_p 8) by (split; [split; lia|reflexivity]).
    assert (Hz128: zone_p 128) by (split; [split; lia|reflexivity]).
    assert (Hz132: zone_p 132) by (split; [split; lia|reflexivity]).
    assert (Hz136: zone_p 136) by (split; [split; lia|reflexivity]).
    assert (Hsub': PropSet.subset (footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                       (RexE entry ie it))) (PropSet.of_list xa')).
    { intros b Hb. pose proof (Hsub b Hb) as Hb0. rewrite Hxeq.
      apply inv_keep; [|intros i Hi; exact (Hcodefar b Hb 136 Hz136 i Hi)].
      apply inv_keep; [|intros i Hi; exact (Hcodefar b Hb 132 Hz132 i Hi)].
      apply inv_keep; [|intros i Hi; exact (Hcodefar b Hb 128 Hz128 i Hi)].
      apply inv_keep; [|intros i Hi; exact (Hcodefar b Hb 8 Hz8 i Hi)].
      apply saves_xa_keep; [exact Hb0|]. intros ro Hro i Hi. exact (Hcodefar b Hb _ (Hzs ro Hro) i Hi). }
    assert (Hinit1: regs_initialized.regs_initialized (getRegs (mkMetricRiscvMachine m1 mc1))).
    { replace (getRegs (mkMetricRiscvMachine m1 mc1)) with regs' by (symmetry; exact Hr1).
      intros r Hr.
      destruct (Z.eq_dec r 1) as [->|N1]; [eexists; exact Hmap1|].
      destruct (Z.eq_dec r 2) as [->|N2]; [eexists; exact Hmap2|].
      destruct (Z.eq_dec r 5) as [->|N5]; [exact Hmap5|].
      rewrite (Hmapoth r N1 N2 N5). exact (Hinit r Hr). }
    assert (Hsp': map.get (getRegs (mkMetricRiscvMachine m1 mc1)) RegisterNames.sp = Some stack_hi).
    { replace (getRegs (mkMetricRiscvMachine m1 mc1)) with regs' by (symmetry; exact Hr1).
      change (map.get regs' 2 = Some stack_hi). rewrite Hmap2, Hkspw. f_equal.
      apply Zmod.unsigned_inj. rewrite (unsigned_int32ToReg (Hw := eq_refl)); [reflexivity|].
      exact (bits.unsigned_range stack_hi ltac:(lia)). }
    (* [valid_machine] : le domaine de la mémoire est inchangé, les xaddrs ne font que diminuer *)
    assert (Hdom: map.same_domain (getMem (mkMetricRiscvMachine m0 mc0)) mem').
    { assert (Q0: Qzone ctx (getMem (mkMetricRiscvMachine m0 mc0))) by exact Hrd.
      destruct (saves_mem_dom ctx regs0 save_list _ Q0 Hzs) as [D1 Q1].
      destruct (stw_Qzone ctx 8 (getReg regs0 2) _ Q1 Hz8) as [D2 Q2].
      destruct (stw_Qzone ctx 128 (ZToReg (h_mepc h0)) _ Q2 Hz128) as [D3 Q3].
      destruct (stw_Qzone ctx 132 (ZToReg (h_mcause h0)) _ Q3 Hz132) as [D4 Q4].
      destruct (stw_Qzone ctx 136 (ZToReg (h_mtval h0)) _ Q4 Hz136) as [D5 Q5].
      rewrite Hmeq'.
      exact (same_domain_trans _ _ _ D1 (same_domain_trans _ _ _ D2 (same_domain_trans _ _ _ D3
               (same_domain_trans _ _ _ D4 D5)))). }
    assert (Hvalid1: Primitives.valid_machine (mkMetricRiscvMachine m1 mc1)).
    { destruct Hvalid as [V1 V2]. split.
      - replace (getMem (mkMetricRiscvMachine m1 mc1)) with mem' by (symmetry; exact Hm1).
        exact (same_domain_undef _ _ _ Hdom V1).
      - replace (getXAddrs (mkMetricRiscvMachine m1 mc1)) with xa' by (symmetry; exact Hx1).
        intros b. destruct (V2 b) as [N|N]; [left; intro Hin; apply N; exact (Hxsub b Hin)|right; exact N]. }
    assert (Hmok_t: LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs_kernel mH'
                      (RdataK stack_hi args Rdata00)
                      (RexE entry ie it) (mkMetricRiscvMachine m1 mc1)).
    { unfold LowerPipeline.machine_ok.
      replace (getMem (mkMetricRiscvMachine m1 mc1)) with mem' by (symmetry; exact Hm1).
      replace (getXAddrs (mkMetricRiscvMachine m1 mc1)) with xa' by (symmetry; exact Hx1).
      refine (conj Hmem' (conj Hsub' (conj _ (conj _ (conj Hinit1 (conj Hsp' Hvalid1)))))).
      - rewrite Hpcb1. exact Hal_t.
      - change (getNextPc m1 = Zmod.add (getPc m1) (bits.of_Z 32 4)). rewrite Hnp1, Hpc1. reflexivity. }
    assert (Hl1': length (entry_ctxs p regs0 h0 ctxs) = (36 * npn)%nat).
    { rewrite length_entry_ctxs by (rewrite Hl1; lia). exact Hl1. }
    assert (Hhw': @hw_okM 32 (hs_mscratch h0 0)).
    { split; [exact (hw_ok_hs_mscratch h0 0 (proj1 Hhw) ltac:(split; [lia|reflexivity])) | exact (proj2 Hhw)]. }
    assert (Hra': map.get (getRegs (mkMetricRiscvMachine m1 mc1)) RegisterNames.ra = Some (ret_of entry)).
    { replace (getRegs (mkMetricRiscvMachine m1 mc1)) with regs' by (symmetry; exact Hr1). exact Hmap1. }
    assert (HCfg': CtxCfg npn (entry_ctxs p regs0 h0 ctxs)).
    { intros q Hq. rewrite (nth_entry_ctxs_zero p regs0 h0 ctxs npn q Hcur Hq Hl1). exact (HCfg q Hq). }
    destruct (tramp_kernel_exit p_funcs stack_hi (ret_of entry) cur cbase qbase tdom tsrc tdst ne cap curp
                (entry_ctxs p regs0 h0 ctxs) qs doms srcs dsts npn nen capn R mH' stack_lo
                Rdata00 (compiler.SeparationLogic.program RV32IM entry (entry_prog ie) * RuserCode)%sep
                (mkMetricRiscvMachine m1 mc1) (hs_mscratch h0 0) (tramp_of entry ie) it
                HP' Hne Hcap Hnp Hl1' Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpcb1 Hjal Halr Halu Hra' Hra4 Hca4 Hcr4
                Hmok_t HCfg' Hhw' Hca Hcb HR1) as (b1 & Hb1pc & Hb1RT).
    exists b1. exact (conj Hb1pc Hb1RT).
  Unshelve. all: try reflexivity.
  Qed.
End Cycle.
