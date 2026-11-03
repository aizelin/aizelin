(** * J8 (partiel) : du démarrage ([boot.s]) à autant de phases qu'on veut.

    [boot_good] : tout état d'arrivée de [boot.s] (mode U, CSR [hfirst h]) est « bon » au sens de [KChain6.Good]
    — les hypothèses sur les CSR (vecteur de trap, [mscratch], PMP inscriptible à partir de [0x4000]) viennent de
    [KernelBoot], prouvé ; restent les hypothèses sur l'image (mémoire découpée en noyau + reste, mots [ksp],
    registres initialisés).  [boot_live] : si toute exécution utilisateur d'un état bon est sûre, alors depuis le
    démarrage le système traverse autant de cycles complets (phase utilisateur, trap, noyau, retour) qu'on veut. *)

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
Require Import KSend KRecv KArr Kernel KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt processor.KernelBoot.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.
Require Import processor.KernelPmpProc.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.


Section Boot.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

  (** Ce qui, dans [Dyn], ne dépend ni du matériel ni de l'histoire : les données du noyau et la mémoire de l'image. *)
  Definition DynBoot (P : Params) (curp : word) (ctxs : list word) (qs : list (list word * list word))
    (R : mem32 -> Prop) (m0 : RiscvMachine.RiscvMachine) : Prop :=
    let 'mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo := P in
    length ctxs = (36 * npn)%nat /\ length qs = nen /\ (W2N curp < npn)%nat /\
    (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = capn)%nat) /\
    (forall p, (p < npn)%nat -> nth (36 * p + 35) ctxs (bits.of_Z 32 0) = shi) /\
    (Separation.sep (Fk pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                       cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn) R)
      (RiscvMachine.getMem m0) /\
    PropSet.subset (footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM pf instrs_kernel)
                                     (RexE entry ie it)))
                   (PropSet.of_list (RiscvMachine.getXAddrs m0)) /\
    regs_initialized.regs_initialized (RiscvMachine.getRegs m0) /\
    ValidB m0.

  (** Tout état d'arrivée de [boot.s] est un bon état utilisateur. *)
  Theorem boot_good (P : Params) (mb : RiscvMachine.RiscvMachine) (h : HW) curp ctxs qs R :
    pr_lo P = 0x4000 -> pr_entry P = ZToReg 0x100 -> ZToReg 0x840 = ctx_of (pr_cbase P) (W2N curp) ->
    @hw_okM 32 h -> DynBoot P curp ctxs qs R mb ->
    CtxCfg (pr_npn P) ctxs -> Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0)) = 0x60 ->
    forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
                 (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 -> Good P s0.
  Proof.
    intros Hlo Hentry Hctx Hok DB HCfg Hc0 s0 Hs0.
    destruct Hs0 as (Hok1 & m & mc & Hs & Hpc & Hnp' & Hr & Hm & Hx & Hlg).
    destruct m as [r0 p0 n0 m0 x0 l0 t0].
    cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs] in Hpc, Hnp', Hr, Hm, Hx.
    subst r0 m0 x0.
    destruct (boot_first h) as (Hscr & Htt & _ & Hmode & _ & _).
    assert (Hmode' : decodePrivMode (h_mpp (hboot h)) = User) by exact Hmode.
    rewrite Hmode' in Hs.
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbn [pr_lo pr_entry pr_cbase] in Hlo, Hentry, Hctx.
    cbv [DynBoot] in DB.
    destruct DB as (Hl1 & Hl2 & Hcur & Hinv & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0).
    exists curp, ctxs, qs, R, (RiscvMachine.mkRiscvMachine (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) p0 n0
                                 (RiscvMachine.getMem mb) (RiscvMachine.getXAddrs mb) l0 t0), mc, (hfirst h).
    split; [exact Hs|].
    cbv [Dyn].
    refine (conj Hl1 (conj Hl2 (conj Hcur (conj Hinv (conj (conj Hok1 (eq_refl : h_mprv (hfirst h) = 0)) (conj _ (conj _ (conj Hksp (conj HF0 (conj Hsub0
              (conj _ (conj Hvalid0 (conj _ _))))))))))))).
    - rewrite Hentry. exact (eq_sym Htt).
    - rewrite Hscr. exact Hctx.
    - exact (ri_exec_list boot_head _ _ Hregs0).
    - rewrite Hlo. exact (boot_first_pmp (width := 32) h).
    - refine (conj HCfg (conj (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))) (conj _ _))).
      + rewrite Hc0. reflexivity.
      + rewrite Hlo. lia.
  Qed.

  (** Du démarrage à autant de phases qu'on veut. *)
  Theorem boot_live (P : Params) (mb : RiscvMachine.RiscvMachine) (h : HW) curp ctxs qs R :
    Stat P -> pr_lo P = 0x4000 -> pr_entry P = ZToReg 0x100 -> ZToReg 0x840 = ctx_of (pr_cbase P) (W2N curp) ->
    @hw_okM 32 h -> DynBoot P curp ctxs qs R mb ->
    CtxCfg (pr_npn P) ctxs -> Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0)) = 0x60 ->
    (forall s, Good P s -> UT s (fun t => t.(mpmode) = Machine /\ RT t PostU)) ->
    forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
                 (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
    forall n, Live P n s0.
  Proof.
    intros HS Hlo Hentry Hctx Hok DB HCfg Hc0 Hsafe s0 Hs0 n.
    exact (live_all P HS Hsafe n s0 (boot_good P mb h curp ctxs qs R Hlo Hentry Hctx Hok DB HCfg Hc0 s0 Hs0)).
  Qed.
End Boot.
