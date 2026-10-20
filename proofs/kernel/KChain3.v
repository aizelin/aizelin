(** * J6 : du programme utilisateur au noyau — [ecall] en mode U suivi du cycle complet.

    [user_trap_cycle] compose le pas matériel [ecall] en mode U ([KernelUser.step_ecall_user]) avec
    [KChain2.trap_cycle] : la machine utilisateur, sûre jusqu'au retour en mode utilisateur, exécute
    l'[ecall] ; l'état d'arrivée du trap (mode M, pc = base de [mtvec], registres inchangés, CSR
    [trap_hw h User pc 8]) satisfait les hypothèses de [trap_cycle] ; la conclusion est celle du
    cycle : le noyau a tourné, les contextes sont sauvegardés et rechargés, la sortie est prête.

    Les hypothèses sur la machine sont portées par la machine d'avant le trap ([machine_inv] : mémoire
    découpée en code du noyau, pile, données, code exécutable ; registres initialisés ; adresses
    exécutables hors MMIO) ; [machine_inv_in] les transporte à l'état d'arrivée. *)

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
Require Import KSend KRecv KArr Kernel KCompile KLink KIso KEnd KChain KStore KDom KChain2.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Section UserCycle.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

  (** L'invariant de la machine d'avant le trap : [machine_ok_in] sans les clauses du compteur ordinal. *)
  Definition machine_inv (p_functions stack_start stack_pastend : word) (finstrs : list Instruction)
             (mH : mem32) (Rdata Rexec : mem32 -> Prop) (mach : MetricRiscvMachine) : Prop :=
    (compiler.SeparationLogic.program RV32IM p_functions finstrs *
     LowerPipeline.mem_available stack_start stack_pastend * Rdata * Rexec * eq mH)%sep (getMem mach) /\
    PropSet.subset (footpr.footpr (compiler.SeparationLogic.program RV32IM p_functions finstrs * Rexec)%sep)
                   (PropSet.of_list (getXAddrs mach)) /\
    regs_initialized.regs_initialized (getRegs mach) /\
    Primitives.valid_machine mach.

  Lemma machine_inv_in p_functions stack_start stack_pastend finstrs mH Rdata Rexec
        (m : RiscvMachine.RiscvMachine) (mc : Platform.MetricLogging.MetricLog) (h : HW) (entry : word)
        (le : option LeakageOfInstr.LeakageEvent) (mc' : Platform.MetricLogging.MetricLog) :
    machine_inv p_functions stack_start stack_pastend finstrs mH Rdata Rexec (mkMetricRiscvMachine m mc) ->
    Zmod.unsigned entry mod 4 = 0 -> entry = trap_target h ->
    machine_ok_in p_functions stack_start stack_pastend finstrs mH Rdata Rexec
      (mkMetricRiscvMachine (trap_mach h m le) mc').
  Proof.
    intros Hm Hal Hent. subst entry.
    unfold machine_inv in Hm. destruct Hm as (A & B & C & D).
    destruct D as [V1 V2].
    destruct m as [regs pc npc mem xa lg tr].
    unfold machine_ok_in.
    refine (conj A (conj B (conj _ (conj _ (conj C (conj V1 V2)))))).
    - exact Hal.
    - reflexivity.
  Qed.

  Theorem user_trap_cycle :
    forall p_funcs stack_hi,
    forall (cur cbase qbase tdom tsrc tdst ne cap curp : word) (ctxs : list word)
           (qs : list (list word * list word)) (doms srcs dsts : list word) (npn nen capn : nat)
           (R : mem32 -> Prop) (mH : mem32) stack_lo (Rdata00 : mem32 -> Prop)
           (m : RiscvMachine.RiscvMachine) (mc : Platform.MetricLogging.MetricLog) (h h0 : HW) (z : Z)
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
      (* l'[ecall] exécuté en mode utilisateur, sûr jusqu'au retour en mode utilisateur *)
      @hw_ok 32 h ->
      isXAddr4 (RiscvMachine.getPc m) (RiscvMachine.getXAddrs m) ->
      Memory.load_Z (RiscvMachine.getMem m) (RiscvMachine.getPc m) 4 = Some z ->
      riscv.Spec.Decode.decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = CSRInstruction Ecall ->
      mcomp_sat_priv (run1 RV32IM : free action result unit)
        (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h) User)
        (fun _ s => RT s PostU) (fun s => RT s PostU) ->
      (* l'état d'arrivée *)
      entry = trap_target h ->
      h0 = trap_hw h User (regToZ_unsigned (RiscvMachine.getPc m)) 8 ->
      ZToReg (h_mscratch h) = ctx_of cbase (W2N curp) ->
      nth (36 * W2N curp + 35) ctxs (bits.of_Z 32 0) = stack_hi ->
      Zmod.unsigned entry mod 4 = 0 -> Zmod.unsigned entry + 4 * 42 < 2 ^ 32 ->
      (Zmod.unsigned (ctx_of cbase (W2N curp)) + 144 <= Zmod.unsigned entry \/
       Zmod.unsigned entry + 168 <= Zmod.unsigned (ctx_of cbase (W2N curp))) ->
      XAt (RiscvMachine.getXAddrs m) entry 42 ->
      Utility.remu (tramp_of entry ie) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (tramp_of entry ie) mod 4 = 0 ->
      (* le tremplin et le noyau *)
      Utility.add (adv (tramp_of entry ie) 8) (ZToReg it) = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) ->
      Utility.remu (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) mod 4 = 0 ->
      Zmod.unsigned (ret_of entry) mod 4 = 0 ->
      Zmod.unsigned stack_hi mod 4 = 0 -> Zmod.unsigned stack_hi + 144 <= 2 ^ 32 ->
      machine_inv p_funcs stack_lo stack_hi instrs_kernel mH
        (RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap]
           (Separation.sep (compiler.SeparationLogic.program RV32IM entry (entry_prog ie)) Rdata00))
        (RexecK (tramp_of entry ie) it (ret_of entry)) (mkMetricRiscvMachine m mc) ->
      (* le bloc de contexte est disjoint de tout le code exécutable *)
      (forall b, footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                                  (RexecK (tramp_of entry ie) it (ret_of entry))) b ->
         forall o, zone_p o -> forall i, (i < 4)%nat ->
           b <> Zmod.add (slot (ctx_of cbase (W2N curp)) o) (bits.of_Z 32 (Z.of_nat i))) ->
      (forall src at_ x n, pmp_gate src (of_hw h) Machine at_ x n = true) ->
      Zmod.unsigned cbase mod 4 = 0 -> Zmod.unsigned cbase + 144 * Z.of_nat npn <= 2 ^ 32 ->
      exists b1 : MetricRiscvMachine,
        getPc b1 = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) /\
        RT (mkMPrivMachine b1 (of_hw (hs_mscratch h0 0)) Machine)
           (fun s => exists b', s = mkMPrivMachine b' (of_hw (hs_mscratch h0 0)) Machine /\
              KPostM p_funcs (ret_of entry) stack_lo stack_hi
                (RdataK stack_hi [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap]
                   (Separation.sep (compiler.SeparationLogic.program RV32IM entry (entry_prog ie)) Rdata00))
                (RexecK (tramp_of entry ie) it (ret_of entry)) cur cbase qbase tdom tsrc tdst curp
                (entry_ctxs (W2N curp) (RiscvMachine.getRegs m) h0 ctxs) qs doms srcs dsts npn nen capn R b' /\
              exists sf, ExitFinalA (ret_of entry)
                (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)))
                (hs_mscratch h0 0) b' sf /\
                RT sf PostU).
  Proof.
    intros p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
      R mH stack_lo Rdata00 m mc h h0 z entry ie it HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
      Hok Hx Hl Hd Hsafe Hent Hh0 Hmscr Hksp Hea Her Hdisj Hxa_e Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4
      Hmok Hcodefar Hpmp Hca Hcb.
    destruct (step_ecall_user (Hw := eq_refl) m mc h z (fun s => RT s PostU) Hok Hx Hl Hd Hsafe) as (le & Hrt).
    pose proof (bits.unsigned_range (RiscvMachine.getPc m) ltac:(lia)) as Hpc.
    assert (Hhw : @hw_ok 32 h0).
    { rewrite Hh0. exact (hw_ok_trap_user (Hw := eq_refl) h _ Hok Hpc). }
    pose proof (machine_inv_in p_funcs stack_lo stack_hi instrs_kernel mH _ _ m mc h entry le
                  (Platform.MetricLogging.addMetricInstructions 1 (Platform.MetricLogging.addMetricJumps 1
                     (Platform.MetricLogging.addMetricLoads 1 mc))) Hmok Hea Hent) as Hmok'.
    subst h0.
    destruct m as [regs pc npc mem xa lg tr].
    refine (trap_cycle p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
              R mH stack_lo Rdata00 _ _ entry ie it HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 _ _ Hksp Hea Her Hdisj _
              Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4 Hmok' Hcodefar Hhw _ Hca Hcb _).
    - exact (eq_trans (trap_mach_pc h _ le) (eq_sym Hent)).
    - exact Hmscr.
    - exact Hxa_e.
    - exact Hpmp.
    - exact Hrt.
  Qed.
End UserCycle.
