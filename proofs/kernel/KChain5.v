(** * J6 : de l'initialisation [boot.s] à la phase utilisateur.

    [boot_phase_cycle] : tout état [s0] atteint par [mret] à la fin de [boot.s] (l'état exact décrit
    par [KernelBoot.boot_correct] : mode U, pc = 0x2000, CSR [hfirst h], registres et mémoire de
    l'image) satisfait les hypothèses de [KChain4.user_phase_cycle] : vecteur de trap [0x100],
    [mscratch = 0x840] (contexte du processus 0), PMP qui n'autorise l'écriture qu'à partir de
    [0x4000].  On obtient donc, pour le premier programme utilisateur, la phase suivie du cycle du
    noyau — sans plus aucune hypothèse sur les CSR (elles viennent de [boot.s], prouvé), mais avec
    les hypothèses de disposition de l'image (le noyau est au-dessous de 0x4000 ; le contexte du
    processus 0 est à 0x840 ; le code d'entrée est au vecteur 0x100). *)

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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4.
Require Import processor.KernelPmpProc.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt
  processor.KernelBoot.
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

Section BootPhase.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

  (** Les registres restent initialisés pendant [boot.s] (seul [t0] est écrit). *)
  Lemma ri_setReg (regs : @Interface.map.rep Z word KCompile.localsL32) r v :
    regs_initialized.regs_initialized regs -> regs_initialized.regs_initialized (setReg r v regs).
  Proof.
    intros H. unfold setReg.
    destruct ((Z.ltb 0 r && Z.ltb r 32)%bool); [apply regs_initialized.regs_initialized_put; exact H | exact H].
  Qed.

  Lemma ri_exec1 i (regs : @Interface.map.rep Z word KCompile.localsL32) h :
    regs_initialized.regs_initialized regs -> regs_initialized.regs_initialized (fst (exec1 i regs h)).
  Proof.
    intros Hr.
    destruct i as [ii | ? | ? | ? | ? | ? | ? | ? | ci | ?];
      [ destruct ii | | | | | | | | destruct ci | ];
      cbn [exec1 fst]; try exact Hr;
      first [ (apply ri_setReg; exact Hr)
            | (match goal with |- context [if ?c then _ else _] => destruct c; [apply ri_setReg; exact Hr | exact Hr] end) ].
  Qed.

  Lemma ri_exec_list L : forall (regs : @Interface.map.rep Z word KCompile.localsL32) h,
    regs_initialized.regs_initialized regs -> regs_initialized.regs_initialized (fst (exec_list L regs h)).
  Proof.
    induction L as [|i L IH]; intros regs h Hr; cbn [exec_list]; [exact Hr|].
    apply IH. apply ri_exec1. exact Hr.
  Qed.

  Lemma ri_boot_regs (regs : @Interface.map.rep Z word KCompile.localsL32) h :
    regs_initialized.regs_initialized regs -> regs_initialized.regs_initialized (boot_regs regs h).
  Proof. intros Hr. unfold boot_regs, boot_regs1, boot_hw1. apply ri_exec_list. apply ri_exec_list. exact Hr. Qed.

  (** ** Le théorème *)
  Theorem boot_phase_cycle :
    forall p_funcs stack_hi,
    forall (cur cbase qbase tdom tsrc tdst ne cap curp : word) (ctxs : list word)
           (qs : list (list word * list word)) (doms srcs dsts : list word) (npn nen capn : nat)
           (R : mem32 -> Prop) stack_lo (Rdata00 : mem32 -> Prop)
           (mb : RiscvMachine.RiscvMachine) (h : HW)
           (entry : word) (ie it : Z),
      ne = N2W nen -> cap = N2W capn ->
      (0 < npn)%nat -> length ctxs = (36 * npn)%nat -> length qs = nen ->
      length doms = npn -> length srcs = nen -> length dsts = nen ->
      (W2N curp < npn)%nat ->
      (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = capn)%nat) ->
      Z.of_nat (npn + nen + capn)%nat < 2 ^ 20 ->
      req_stack_size_kernel <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / SeparationLogic.bytes_per_word ->
      Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod SeparationLogic.bytes_per_word = 0 ->
      CtxCfg npn ctxs ->
      (* l'état de reset du processeur *)
      @hw_okM 32 h ->
      (* disposition de l'image : le code d'entrée est au vecteur de trap de boot.s (0x100), le contexte du
         processus courant à 0x840 (valeur de mscratch écrite par boot.s) *)
      entry = ZToReg 0x100 ->
      ZToReg 0x840 = ctx_of cbase (W2N curp) ->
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
      (* la mémoire de l'image au reset : le noyau et le reste *)
      (Separation.sep (Fk p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
                         cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn) R)
        (RiscvMachine.getMem mb) ->
      PropSet.subset (footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                                       (RexE entry ie it)))
                     (PropSet.of_list (RiscvMachine.getXAddrs mb)) ->
      regs_initialized.regs_initialized (RiscvMachine.getRegs mb) ->
      ValidB mb ->
      (* le noyau (et le code des programmes utilisateur) est entièrement au-dessous de 0x4000, début des régions inscriptibles de la PMP de boot.s *)
      (forall x, Kset p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
                   cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn x ->
                 Zmod.unsigned x < 0x4000) ->
      (* toute exécution du premier programme utilisateur est sûre jusqu'à un trap, dont la suite est sûre *)
      (forall s0, StRet (boot_regs (RiscvMachine.getRegs mb) h)
                    (RiscvMachine.getMem mb) (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
         UT s0 (fun t => t.(mpmode) = Machine /\ RT t PostU)) ->
      forall s0, StRet (boot_regs (RiscvMachine.getRegs mb) h)
                   (RiscvMachine.getMem mb) (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
      Phase (Kset p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
               cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn) (hfirst h) s0 s0
        (fun _ t => Qcycle p_funcs stack_hi stack_lo cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts
                      npn nen capn Rdata00 entry ie it t).
  Proof.
    intros p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
      R stack_lo Rdata00 mb h entry ie it Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
      HCfg Hok Hent Hmscr Hksp Hea Her Hdisj Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4 Hcodefar Hca Hcb
      HF0 Hsub0 Hregs0 Hvalid0 Hklt HUT s0 Hs0.
    pose proof (HUT s0 Hs0) as HUT0.
    destruct Hs0 as (Hok1 & m & mc & Hs & Hpc & Hnp' & Hr & Hm & Hxa & Hlg).
    destruct m as [r0 p0 n0 m0 x0 l0 t0].
    cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs] in Hpc, Hnp', Hr, Hm, Hxa.
    subst r0 m0 x0.
    destruct (boot_first h) as (Hscr & Htt & _ & Hmode & _ & _).
    assert (Hmode' : decodePrivMode (h_mpp (hboot h)) = User) by exact Hmode.
    rewrite Hmode' in Hs. subst s0.
    assert (Hmprv1 : h_mprv (hfirst h) = 0) by reflexivity.
    pose proof (user_phase_cycle p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts
                  npn nen capn R stack_lo Rdata00
                  (RiscvMachine.mkRiscvMachine (boot_regs (RiscvMachine.getRegs mb) h) p0 n0
                     (RiscvMachine.getMem mb) (RiscvMachine.getXAddrs mb) l0 t0)
                  mc (hfirst h) 0x4000 entry ie it
                  Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
                  HCfg (conj Hok1 Hmprv1)
                  (eq_trans Hent (eq_sym Htt))
                  (eq_trans (f_equal ZToReg Hscr) Hmscr)
                  Hksp Hea Her Hdisj Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4 Hcodefar Hca Hcb
                  HF0 Hsub0
                  (ri_boot_regs _ _ Hregs0)
                  Hvalid0 (boot_first_pmp (width := 32) h) Hklt HUT0) as Hph.
    exact Hph.
  Qed.
End BootPhase.
