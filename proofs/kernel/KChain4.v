(** * J6 : la phase utilisateur suivie du cycle du noyau — le confinement ferme [CUser].

    [user_phase_cycle] : depuis un état utilisateur [s0] dont la mémoire se découpe en « mémoire du
    noyau » [Fk] (code du noyau, pile, arguments, code d'entrée, tremplin et sortie, structures de
    données de l'ordonnanceur) et « reste » [R], si la PMP interdit à l'utilisateur d'écrire dans
    l'empreinte de [Fk] et du code ([Prot]), et si toute exécution est sûre jusqu'à un trap dont la
    suite (le noyau) est sûre jusqu'au retour en mode utilisateur, alors **toute exécution** de la
    phase utilisateur finit par un trap dont l'état d'arrivée satisfait les hypothèses de
    [KChain2.trap_cycle] — avec le **même** noyau, les **mêmes** contextes et files — et donc le
    cycle complet (sauvegarde, tremplin, noyau compilé, restauration) s'applique ; ou bien atteint une
    instruction privilégiée de niveau utilisateur qui se termine sans trap (cas non traité,
    [Ph_other]).

    C'est l'hypothèse de modèle [CUser] de [KIso] : l'exécution du programme utilisateur ne touche ni
    au noyau, ni aux contextes, ni aux files ; seuls ses propres registres et sa propre mémoire
    changent. *)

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
Require Import KSend KRecv KArr Kernel KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf.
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

Section SystemCycle.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

  Definition args8 (cur cbase qbase tdom tsrc tdst ne cap : word) : list word :=
    [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap].

  (** Code du noyau, pile, arguments + code d'entrée, tremplin et sortie : la partie de [machine_ok_in]. *)
  Definition Aker p_funcs stack_lo stack_hi (args : list word) (entry : word) (ie it : Z) (Rdata00 : mem32 -> Prop)
    : mem32 -> Prop :=
    (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel *
     LowerPipeline.mem_available stack_lo stack_hi *
     RdataK stack_hi args (Separation.sep (compiler.SeparationLogic.program RV32IM entry (entry_prog ie)) Rdata00) *
     RexecK (tramp_of entry ie) it (ret_of entry))%sep.

  (** Les structures de données de l'ordonnanceur : la partie de la précondition de [kernel_trap_ok]. *)
  Definition Bker (cur cbase qbase tdom tsrc tdst curp : word) (ctxs : list word)
    (qs : list (list word * list word)) (doms srcs dsts : list word) (npn capn : nat) : mem32 -> Prop :=
    Separation.sep (Separation.sep (Scalars.scalar32 cur curp)
        (Scalars.scalar32 (cur + bits.of_Z 32 4)%Zmod (N2W npn)))
      (KArrs cbase qbase tdom tsrc tdst capn ctxs qs doms srcs dsts).

  Definition Fk p_funcs stack_lo stack_hi (args : list word) (entry : word) (ie it : Z) (Rdata00 : mem32 -> Prop)
    (cur cbase qbase tdom tsrc tdst curp : word) (ctxs : list word)
    (qs : list (list word * list word)) (doms srcs dsts : list word) (npn capn : nat) : mem32 -> Prop :=
    Separation.sep (Aker p_funcs stack_lo stack_hi args entry ie it Rdata00)
                   (Bker cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn).

  Definition Pcode p_funcs (entry : word) (ie it : Z) : mem32 -> Prop :=
    Separation.sep (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                                   (RexecK (tramp_of entry ie) it (ret_of entry)))
                   (compiler.SeparationLogic.program RV32IM entry (entry_prog ie)).

  (** Les octets que l'utilisateur ne doit pas pouvoir écrire. *)
  Definition Kset p_funcs stack_lo stack_hi (args : list word) (entry : word) (ie it : Z) (Rdata00 : mem32 -> Prop)
    (cur cbase qbase tdom tsrc tdst curp : word) (ctxs : list word)
    (qs : list (list word * list word)) (doms srcs dsts : list word) (npn capn : nat) (x : word) : Prop :=
    footprint_overapprox (Fk p_funcs stack_lo stack_hi args entry ie it Rdata00 cur cbase qbase tdom tsrc tdst curp
                            ctxs qs doms srcs dsts npn capn) x
    \/ footpr (Pcode p_funcs entry ie it) x.


  (** La conclusion de [trap_cycle] pour l'état d'arrivée [t] d'un trap : il existe un état [R'] du reste de la
      mémoire (qui a pu changer pendant la phase utilisateur). *)
  Definition Qcycle p_funcs stack_hi stack_lo (cur cbase qbase tdom tsrc tdst ne cap curp : word) (ctxs : list word)
    (qs : list (list word * list word)) (doms srcs dsts : list word) (npn nen capn : nat)
    (Rdata00 : mem32 -> Prop) (entry : word) (ie it : Z) (t : MPrivMachine) : Prop :=
    exists (b_in : MetricRiscvMachine) (h' : HW) (R' : mem32 -> Prop),
      t = mkMPrivMachine b_in (of_hw h') Machine /\
      exists b1 : MetricRiscvMachine,
        getPc b1 = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) /\
        RT (mkMPrivMachine b1 (of_hw (hs_mscratch h' 0)) Machine)
           (fun s => exists b', s = mkMPrivMachine b' (of_hw (hs_mscratch h' 0)) Machine /\
              KPostM p_funcs (ret_of entry) stack_lo stack_hi
                (RdataK stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap)
                   (Separation.sep (compiler.SeparationLogic.program RV32IM entry (entry_prog ie)) Rdata00))
                (RexecK (tramp_of entry ie) it (ret_of entry)) cur cbase qbase tdom tsrc tdst curp
                (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) qs doms srcs dsts npn nen capn R' b' /\
              exists sf, ExitFinalA (ret_of entry)
                (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)))
                (hs_mscratch h' 0) b' sf /\
                RT sf PostU).


  (** Une feuille de la phase : de l'état utilisateur initial [s0] à l'état d'arrivée [t] d'un trap, atteint
      sans toucher à l'empreinte du noyau, le cycle du noyau s'applique. *)
  Lemma leaf_cycle :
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
      @hw_ok 32 h0 ->
      entry = trap_target h0 ->
      ZToReg (h_mscratch h0) = ctx_of cbase (W2N curp) ->
      nth (36 * W2N curp + 35) ctxs (bits.of_Z 32 0) = stack_hi ->
      Zmod.unsigned entry mod 4 = 0 -> Zmod.unsigned entry + 4 * 42 < 2 ^ 32 ->
      (Zmod.unsigned (ctx_of cbase (W2N curp)) + 144 <= Zmod.unsigned entry \/
       Zmod.unsigned entry + 168 <= Zmod.unsigned (ctx_of cbase (W2N curp))) ->
      Utility.remu (tramp_of entry ie) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (tramp_of entry ie) mod 4 = 0 ->
      Utility.add (adv (tramp_of entry ie) 8) (ZToReg it) = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) ->
      Utility.remu (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) mod 4 = 0 ->
      Zmod.unsigned (ret_of entry) mod 4 = 0 ->
      Zmod.unsigned stack_hi mod 4 = 0 -> Zmod.unsigned stack_hi + 144 <= 2 ^ 32 ->
      (forall b, footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                                  (RexecK (tramp_of entry ie) it (ret_of entry))) b ->
         forall o, zone_p o -> forall i, (i < 4)%nat ->
           b <> Zmod.add (slot (ctx_of cbase (W2N curp)) o) (bits.of_Z 32 (Z.of_nat i))) ->
      (forall src at_ x n, pmp_gate src (of_hw h0) Machine at_ x n = true) ->
      Zmod.unsigned cbase mod 4 = 0 -> Zmod.unsigned cbase + 144 * Z.of_nat npn <= 2 ^ 32 ->
      (* l'état initial *)
      (Separation.sep (Fk p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
                         cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn) R)
        (RiscvMachine.getMem m0) ->
      PropSet.subset (footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                                       (RexecK (tramp_of entry ie) it (ret_of entry))))
                     (PropSet.of_list (RiscvMachine.getXAddrs m0)) ->
      PropSet.subset (footpr.footpr (compiler.SeparationLogic.program RV32IM entry (entry_prog ie)))
                     (PropSet.of_list (RiscvMachine.getXAddrs m0)) ->
      regs_initialized.regs_initialized (RiscvMachine.getRegs m0) ->
      ValidB m0 ->
      (* l'état de la feuille *)
      PC (Kset p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
            cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn)
         (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
      TrapState h0 sl t ->
      RT t PostU ->
      Qcycle p_funcs stack_hi stack_lo cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
        Rdata00 entry ie it t.
  Proof.
    intros p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
      R stack_lo Rdata00 m0 mc0 h0 entry ie it sl t Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
      Hok0 Hent Hmscr Hksp Hea Her Hdisj Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4 Hcodefar Hpmp Hca Hcb
      HF0 Hsub0 Hxe0 Hregs0 Hvalid0 HPC HTS Hrt.
    destruct sl as [ [ml mcl] csl mdl ].
    pose proof HPC as HPC0.
    destruct HPC as (Hbc & Hcs & Hmd).
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & Hc & Hi & Ht & Hpc' & Hnpc' & Hregs' & Hmem' & Hxa').
    cbn [mpbase getMachine] in Hregs', Hmem', Hxa', Ht.
    subst t.
    cbn [mpbase getMachine] in Hbc.
    pose proof Hbc as Hbc0.
    destruct Hbc as (Bd & Bk & Bx & Bkx & Br).
    (* le cadre séparant se transporte *)
    destruct (frame_transport _ R (RiscvMachine.getMem m0) (RiscvMachine.getMem ml) HF0
                (fun x Hx => Bk x (or_introl Hx))) as (R' & HFR').
    unfold Fk in HFR'.
    pose proof (proj1 (sep_assoc _ _ _ _) HFR') as Hassoc.
    destruct (sep_to_eq _ _ _ Hassoc) as (mH' & HBR' & HAeq).
    set (h' := trap_hw_i h0 User (regToZ_unsigned (RiscvMachine.getPc ml)) cause info).
    assert (Hpcw: 0 <= regToZ_unsigned (RiscvMachine.getPc ml) < 2 ^ 32).
    { pose proof (bits.unsigned_range (RiscvMachine.getPc ml) ltac:(lia)) as R0. exact R0. }
    assert (Hhw': @hw_ok 32 h').
    { exact (hw_ok_trap_i_user (Hw := eq_refl) h0 _ cause info Hok0 Hpcw Hc Hi). }
    assert (Hvl: ValidB mach').
    { pose proof (ValidB_BC _ _ _ Hvalid0 Hbc0) as V. unfold ValidB in *. rewrite Hmem', Hxa'. exact V. }
    assert (Hmok': machine_ok_in p_funcs stack_lo stack_hi instrs_kernel mH'
                     (RdataK stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap)
                        (Separation.sep (compiler.SeparationLogic.program RV32IM entry (entry_prog ie)) Rdata00))
                     (RexecK (tramp_of entry ie) it (ret_of entry)) (mkMetricRiscvMachine mach' mc')).
    { unfold machine_ok_in.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
      - change ((Aker p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00 * eq mH')%sep
                  (RiscvMachine.getMem mach')).
        rewrite Hmem'. exact HAeq.
      - intros x Hx. change (In x (RiscvMachine.getXAddrs mach')). rewrite Hxa'.
        apply (Bkx x); [right; exact (in_footpr_sep_l _ _ _ Hx) | exact (Hsub0 x Hx)].
      - change (Zmod.unsigned (RiscvMachine.getPc mach') mod 4 = 0). rewrite Hpc', <- Hent. exact Hea.
      - change (RiscvMachine.getNextPc mach' = Zmod.add (RiscvMachine.getPc mach') (bits.of_Z 32 4)).
        rewrite Hnpc', Hpc'. reflexivity.
      - change (regs_initialized.regs_initialized (RiscvMachine.getRegs mach')). rewrite Hregs'.
        intros r Hr. destruct (Hregs0 r Hr) as (v & Hv). exact (Br r (ex_intro _ v Hv)).
      - exact Hvl. }
    assert (Hxa_e : XAt (RiscvMachine.getXAddrs mach') entry 42).
    { assert (Hlen: length (entry_prog ie) = 42%nat) by reflexivity.
      rewrite <- Hlen. rewrite Hxa'. apply program_XAt. intros x Hx.
      apply (Bkx x); [right; exact (in_footpr_sep_r _ _ _ Hx) | exact (Hxe0 x Hx)]. }
    destruct (trap_cycle p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts
                npn nen capn R' mH' stack_lo Rdata00 (mkMetricRiscvMachine mach' mc') h' entry ie it
                HBR' Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
                (eq_trans Hpc' (eq_sym Hent)) Hmscr Hksp Hea Her Hdisj Hxa_e Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4
                Hmok' Hcodefar Hhw' Hpmp Hca Hcb Hrt) as (b1 & Hb1 & Hrt1).
    exists (mkMetricRiscvMachine mach' mc'), h', R'. split; [reflexivity|].
    exists b1. exact (conj Hb1 Hrt1).
  Qed.


  (** ** Le théorème : la phase utilisateur puis le cycle du noyau *)
  Theorem user_phase_cycle :
    forall p_funcs stack_hi,
    forall (cur cbase qbase tdom tsrc tdst ne cap curp : word) (ctxs : list word)
           (qs : list (list word * list word)) (doms srcs dsts : list word) (npn nen capn : nat)
           (R : mem32 -> Prop) stack_lo (Rdata00 : mem32 -> Prop)
           (m0 : RiscvMachine.RiscvMachine) (mc0 : Platform.MetricLogging.MetricLog) (h0 : HW) (lo : Z)
           (entry : word) (ie it : Z),
      ne = N2W nen -> cap = N2W capn ->
      (0 < npn)%nat -> length ctxs = (36 * npn)%nat -> length qs = nen ->
      length doms = npn -> length srcs = nen -> length dsts = nen ->
      (W2N curp < npn)%nat ->
      (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = capn)%nat) ->
      Z.of_nat (npn + nen + capn)%nat < 2 ^ 20 ->
      req_stack_size_kernel <= Zmod.unsigned (Zmod.sub stack_hi stack_lo) / SeparationLogic.bytes_per_word ->
      Zmod.unsigned (Zmod.sub stack_hi stack_lo) mod SeparationLogic.bytes_per_word = 0 ->
      @hw_ok 32 h0 ->
      entry = trap_target h0 ->
      ZToReg (h_mscratch h0) = ctx_of cbase (W2N curp) ->
      nth (36 * W2N curp + 35) ctxs (bits.of_Z 32 0) = stack_hi ->
      Zmod.unsigned entry mod 4 = 0 -> Zmod.unsigned entry + 4 * 42 < 2 ^ 32 ->
      (Zmod.unsigned (ctx_of cbase (W2N curp)) + 144 <= Zmod.unsigned entry \/
       Zmod.unsigned entry + 168 <= Zmod.unsigned (ctx_of cbase (W2N curp))) ->
      Utility.remu (tramp_of entry ie) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (tramp_of entry ie) mod 4 = 0 ->
      Utility.add (adv (tramp_of entry ie) 8) (ZToReg it) = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) ->
      Utility.remu (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) (ZToReg 4) = ZToReg 0 ->
      Zmod.unsigned (Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel)) mod 4 = 0 ->
      Zmod.unsigned (ret_of entry) mod 4 = 0 ->
      Zmod.unsigned stack_hi mod 4 = 0 -> Zmod.unsigned stack_hi + 144 <= 2 ^ 32 ->
      (forall b, footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                                  (RexecK (tramp_of entry ie) it (ret_of entry))) b ->
         forall o, zone_p o -> forall i, (i < 4)%nat ->
           b <> Zmod.add (slot (ctx_of cbase (W2N curp)) o) (bits.of_Z 32 (Z.of_nat i))) ->
      (forall src at_ x n, pmp_gate src (of_hw h0) Machine at_ x n = true) ->
      Zmod.unsigned cbase mod 4 = 0 -> Zmod.unsigned cbase + 144 * Z.of_nat npn <= 2 ^ 32 ->
      (* l'état utilisateur initial *)
      (Separation.sep (Fk p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
                         cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn) R)
        (RiscvMachine.getMem m0) ->
      PropSet.subset (footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM p_funcs instrs_kernel)
                                       (RexecK (tramp_of entry ie) it (ret_of entry))))
                     (PropSet.of_list (RiscvMachine.getXAddrs m0)) ->
      PropSet.subset (footpr.footpr (compiler.SeparationLogic.program RV32IM entry (entry_prog ie)))
                     (PropSet.of_list (RiscvMachine.getXAddrs m0)) ->
      regs_initialized.regs_initialized (RiscvMachine.getRegs m0) ->
      ValidB m0 ->
      (* la PMP n'autorise l'écriture qu'à partir de [lo], et le noyau est entièrement au-dessous de [lo] *)
      pmp_writable_from (of_hw h0) lo ->
      (forall x, Kset p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
                   cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn x ->
                 Zmod.unsigned x < lo) ->
      (* toute exécution utilisateur est sûre jusqu'à un trap, dont la suite (le noyau) est sûre *)
      UT (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User)
         (fun t => t.(mpmode) = Machine /\ RT t PostU) ->
      Phase (Kset p_funcs stack_lo stack_hi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it Rdata00
               cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn) h0
        (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User)
        (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User)
        (fun _ t => Qcycle p_funcs stack_hi stack_lo cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts
                      npn nen capn Rdata00 entry ie it t).
  Proof.
    intros p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
      R stack_lo Rdata00 m0 mc0 h0 lo entry ie it Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
      Hok0 Hent Hmscr Hksp Hea Her Hdisj Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4 Hcodefar Hpmp Hca Hcb
      HF0 Hsub0 Hxe0 Hregs0 Hvalid0 Hwr Hklt HUT.
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    pose proof (prot_of_range (Hw := eq_refl) (of_hw h0) lo _ Hwr Hklt) as Hprot.
    pose proof (phase_of_UT (Hw := eq_refl) _ s0 h0 (fun t => t.(mpmode) = Machine /\ RT t PostU) Hok0 eq_refl eq_refl Hprot
                  (fun t Ht => proj1 Ht) s0 HUT (PC_refl _ _) Hvalid0) as Hph.
    eapply Phase_mono; [| exact Hph].
    intros sl t HPC HTS HP.
    exact (leaf_cycle p_funcs stack_hi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
             R stack_lo Rdata00 m0 mc0 h0 entry ie it sl t Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2
             Hok0 Hent Hmscr Hksp Hea Her Hdisj Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4 Hcodefar Hpmp Hca Hcb
             HF0 Hsub0 Hxe0 Hregs0 Hvalid0 HPC HTS (proj2 HP)).
  Qed.
End SystemCycle.
