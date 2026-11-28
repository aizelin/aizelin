(** * Interruptions, palier 3 : le cycle du noyau après une interruption prise en mode utilisateur.

    [irq_leaf_cycle] : même énoncé que [KChain4.leaf_cycle], où l'état d'arrivée [t] est l'entrée d'interruption
    [irq_entry sl] de l'état utilisateur [sl] atteint depuis [s0] sans toucher à l'empreinte du noyau ([PC K]) : c'est
    un [TrapStateG] ([KTrapG.TrapStateG_irq]), la cause [2^31 + 3] ou [2^31 + 7] n'étant pas bornée par [2^31]. *)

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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KTrapG.
Require Import processor.KernelPmpProc.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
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


Section SystemCycleI.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

  Lemma irq_leaf_cycle :
    forall p_funcs stack_hi,
    forall (cur cbase qbase tdom tsrc tdst ne cap curp : word) (ctxs : list word)
           (qs : list (list word * list word)) (doms srcs dsts : list word) (npn nen capn : nat)
           (R : mem32 -> Prop) stack_lo (Rdata00 : mem32 -> Prop)
           (m0 : RiscvMachine.RiscvMachine) (mc0 : Platform.MetricLogging.MetricLog) (h0 : HW)
           (entry : word) (ie it : Z) (sl t : MPrivMachine),
      ne = N2W nen -> cap = N2W capn ->
      (0 < npn)%nat -> length ctxs = (36 * npn)%nat -> length qs = nen ->
      length doms = npn -> length srcs = nen -> length dsts = nen ->
      (W2N curp < npn)%nat ->
      (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = capn)%nat) ->
      Z.of_nat (npn + nen + capn)%nat < 2 ^ 20 ->
      req_stack_size_kernel <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / SeparationLogic.bytes_per_word ->
      Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod SeparationLogic.bytes_per_word = 0 ->
      CtxCfg npn ctxs ->
      @hw_okM 32 h0 ->
      entry = trap_target h0 ->
      ZToReg (h_mscratch h0) = ctx_of cbase (W2N curp) ->
      nth (36 * W2N curp + 35) ctxs (bits.of_Z 32 0) = stack_hi ->
      Zmod.unsigned entry mod 4 = 0 -> Zmod.unsigned entry + 4 * 42 < 2 ^ 32 ->
      (Zmod.unsigned (ctx_of cbase (W2N curp)) + 144 <= Zmod.unsigned entry \/
       Zmod.unsigned entry + 168 <= Zmod.unsigned (ctx_of cbase (W2N curp))) ->
      Utility.remu (tramp_of entry ie) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (tramp_of entry ie) mod 4 = 0 ->
      Utility.add (adv (tramp_of entry ie) 9) (ZToReg it) = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) ->
      Utility.remu (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) mod 4 = 0 ->
      Zmod.unsigned (ret_of entry) mod 4 = 0 ->
      Zmod.unsigned stack_hi mod 4 = 0 -> Zmod.unsigned stack_hi + 144 <= 2 ^ 32 ->
      (forall b, footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                                  (RexE entry ie it)) b ->
         forall o, zone_p o -> forall i, (i < 4)%nat ->
           b <> Zmod.add (slot (ctx_of cbase (W2N curp)) o) (bits.of_Z 32 (Z.of_nat i))) ->
      Zmod.unsigned cbase mod 4 = 0 -> Zmod.unsigned cbase + 144 * Z.of_nat npn <= 2 ^ 32 ->
      (* l'état initial *)
      (Separation.sep (Fk p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
                         cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn) R)
        (RiscvMachine.getMem m0) ->
      PropSet.subset (footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                                       (RexE entry ie it)))
                     (PropSet.of_list (RiscvMachine.getXAddrs m0)) ->
      regs_initialized.regs_initialized (RiscvMachine.getRegs m0) ->
      ValidB m0 ->
      (* l'état de la feuille *)
      PC (Kset p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
            cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn)
         (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
      t = irq_entry sl ->
      RT t PostU ->
      Qcycle p_funcs stack_hi stack_lo cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
        Rdata00 entry ie it t.
  Proof.
    intros p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
      R stack_lo Rdata00 m0 mc0 h0 entry ie it sl t Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
      HCfg Hok0 Hent Hmscr Hksp Hea Her Hdisj Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4 Hcodefar Hca Hcb
      HF0 Hsub0 Hregs0 Hvalid0 HPC Ht Hrt.
    destruct sl as [ [ml mcl] csl mdl ].
    pose proof HPC as HPC0.
    destruct HPC as (_ & Hcs & Hmd). cbn [mpcsrs mpmode] in Hcs, Hmd. subst csl mdl.
    subst t.
    exact (leaf_cycle p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
             R stack_lo Rdata00 m0 mc0 h0 entry ie it _ _ Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
             HCfg Hok0 Hent Hmscr Hksp Hea Her Hdisj Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4 Hcodefar Hca Hcb
             HF0 Hsub0 Hregs0 Hvalid0 HPC0 (TrapStateG_irq (Hw := eq_refl) h0 ml mcl (proj1 Hok0)) Hrt).
  Qed.
End SystemCycleI.
