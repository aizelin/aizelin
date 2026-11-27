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

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelPmpProc processor.KernelPmpSnip.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require compiler.SeparationLogic.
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

Section End2End.
  Local Notation word := (bits 32).
  Local Notation RiscvMachine := MetricRiscvMachine.


  Lemma ctx_load (cbase : word) (ctxs : list word) pn k R (m : mem32) :
    (36 * pn + k < length ctxs)%nat ->
    (array scalar32 (bits.of_Z 32 4) cbase ctxs * R)%sep m ->
    exists z, Memory.load_Z m (slot (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat pn))) (4 * Z.of_nat k)) 4 = Some z.
  Proof.
    intros Hi Hm.
    destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) cbase (36 * pn + k) ctxs R m Hi Hm)
      as (Rest & Hc & _).
    rewrite (ctx_addr cbase pn k (4 * Z.of_nat k) eq_refl) in Hc.
    assert (E: slot (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat pn))) (4 * Z.of_nat k)
               = (cbase + 144 * N2W pn + bits.of_Z 32 (4 * Z.of_nat k))%Zmod).
    { unfold slot, Utility.add, ZToReg. rewrite <- nextctx_eq. reflexivity. }
    rewrite E.
    eexists. exact (Scalars.load_Z_of_sep Syntax.access_size.four _ _ _ _ Hc).
  Unshelve. all: try reflexivity.
  Qed.

  (** Version avec valeur : le mot lu est celui de la liste. *)
  Lemma ctx_load_v (cbase : word) (ctxs : list word) pn k R (m : mem32) :
    (36 * pn + k < length ctxs)%nat ->
    (array scalar32 (bits.of_Z 32 4) cbase ctxs * R)%sep m ->
    Memory.load_Z m (slot (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat pn))) (4 * Z.of_nat k)) 4
    = Some (Zmod.unsigned (nth (36 * pn + k) ctxs (bits.of_Z 32 0))).
  Proof.
    intros Hi Hm.
    destruct (array_lens scalar32 (bits.of_Z 32 4) (bits.of_Z 32 0) cbase (36 * pn + k) ctxs R m Hi Hm)
      as (Rest & Hc & _).
    rewrite (ctx_addr cbase pn k (4 * Z.of_nat k) eq_refl) in Hc.
    assert (E: slot (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat pn))) (4 * Z.of_nat k)
               = (cbase + 144 * N2W pn + bits.of_Z 32 (4 * Z.of_nat k))%Zmod).
    { unfold slot, Utility.add, ZToReg. rewrite <- nextctx_eq. reflexivity. }
    rewrite E.
    refine (eq_trans (Scalars.load_Z_of_sep Syntax.access_size.four _ _ _ _ Hc) _).
    f_equal. cbv [Scalars.truncate_Z]. cbn.
    change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
    pose proof (bits.unsigned_range (nth (36 * pn + k) ctxs (bits.of_Z 32 0)) ltac:(lia)) as Hr.
    apply Z.mod_small. exact Hr.
  Unshelve. all: try reflexivity.
  Qed.

  (** Mot 0 de chaque contexte : la configuration PMP du processus (C4a). *)
  Definition CtxCfg (npn : nat) (ctxs : list word) : Prop :=
    forall p, (p < npn)%nat ->
      SnipZ (Zmod.unsigned (nth (36 * p) ctxs (bits.of_Z 32 0))).

  (** Si [P] tient sur [mH] et que la mémoire de la machine est [A * eq mH], alors [P * A] tient. *)
  Lemma sep_eq_mem (P A : mem32 -> Prop) (m mH : mem32) :
    (A * eq mH)%sep m -> P mH -> (P * A)%sep m.
  Proof.
    intros (mA & mE & Hsp & HA & ->) HP.
    exists mE, mA. split; [apply map.split_comm; exact Hsp|]. split; assumption.
  Unshelve. all: try reflexivity.
  Qed.

  Lemma no_inv_exit : forall i, In i exit_prog_a0 -> GoFlatToRiscv.not_InvalidInstruction i.
  Proof.
    intros i Hi. unfold exit_prog_a0, exit_prog, exit_head, exit_loads, exit_tail, save_list, save_regs in Hi.
    cbn [app map] in Hi.
    repeat (destruct Hi as [<-|Hi]; [exact I|]). destruct Hi.
  Unshelve. all: try reflexivity.
  Qed.

  (** C4c : le code des deux routines de réglage PMP, appelées par le stub de sortie. *)
  Definition RsnipK : mem32 -> Prop :=
    Separation.sep (compiler.SeparationLogic.program RV32IM (ZToReg 0x60 : word) (snip_prog cfgP0))
      (Separation.sep (compiler.SeparationLogic.program RV32IM (ZToReg 0x9C : word) (snip_prog cfgP1))
                      (compiler.SeparationLogic.program RV32IM (ZToReg 0x7C0 : word) (snip_prog cfgP2))).

  Lemma no_inv_snip c : forall i, In i (snip_prog c) -> GoFlatToRiscv.not_InvalidInstruction i.
  Proof.
    intros i Hi. unfold snip_prog, snip_head in Hi.
    destruct (Z.eqb c cfgP0); [|destruct (Z.eqb c cfgP2)]; cbv [snip_head0 snip_head1 snip_head2] in Hi; cbn [app] in Hi;
      repeat (destruct Hi as [<-|Hi]; [exact I|]); destruct Hi.
  Unshelve. all: try reflexivity.
  Qed.

  Lemma snips_of_sep (R : mem32 -> Prop) (m : mem32) (xa : list word) :
    (RsnipK * R)%sep m -> PropSet.subset (footpr.footpr RsnipK) (PropSet.of_list xa) -> Snips m xa.
  Proof.
    intros Hm Hs. unfold RsnipK in *.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))).
    - eapply program_CodeAt; [exact (no_inv_snip cfgP0)|]. ecancel_assumption.
    - exact (program_XAt (snip_prog cfgP0) _ _ (footpr.footpr_sep_subset_l _ _ _ Hs)).
    - eapply program_CodeAt; [exact (no_inv_snip cfgP1)|]. ecancel_assumption.
    - exact (program_XAt (snip_prog cfgP1) _ _ (footpr.footpr_sep_subset_l _ _ _ (footpr.footpr_sep_subset_r _ _ _ Hs))).
    - eapply program_CodeAt; [exact (no_inv_snip cfgP2)|]. ecancel_assumption.
    - exact (program_XAt (snip_prog cfgP2) _ _ (footpr.footpr_sep_subset_r _ _ _ (footpr.footpr_sep_subset_r _ _ _ Hs))).
  Unshelve. all: try reflexivity.
  Qed.

  (** La postcondition de [kernel_trap_compiled], nommée. *)
  Definition KPost (f : LeakageSemantics.leakage -> list LeakageEvent) p_funcs ret_addr stack_lo stack_hi Rdata Rexec
    (cur cbase qbase tdom tsrc tdst curp : word) (ctxs : list word) (qs : list (list word * list word))
    (doms srcs dsts : list word) (npn nen capn : nat) (R : mem32 -> Prop) (initial : RiscvMachine)
    (final : RiscvMachine) : Prop :=
    exists mH' kH' nextctx ctxs' qs',
      LowerPipeline.arg_regs_contain (getRegs final) [nextctx] /\
      getLog final = getLog initial /\
      final.(getTrace) = Some (f kH') /\
      map.only_differ (getRegs initial) reg_class.caller_saved (getRegs final) /\
      getPc final = ret_addr /\
      (Separation.sep (Separation.sep (Separation.sep
         (Scalars.scalar32 cur (N2W ((W2N curp + 1) mod npn)%nat))
         (Scalars.scalar32 (cur + bits.of_Z 32 4)%Zmod (N2W npn)))
         (KArrs cbase qbase tdom tsrc tdst capn ctxs' qs' doms srcs dsts)) R) mH' /\
      nextctx = Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)) /\
      ctxs_k (W2N curp) ctxs ctxs' /\ length qs' = nen /\
      (forall uf, In uf qs' -> (length (fst uf) + length (snd uf) = capn)%nat) /\
      agree_abs npn nen (absOf ctxs' qs')
             (AbsKernel.step (fun p => W2N (nth p doms (bits.of_Z 32 0)))
                   (fun e => W2N (nth e srcs (bits.of_Z 32 0)))
                   (fun e => W2N (nth e dsts (bits.of_Z 32 0))) capn
                   (absOf ctxs qs) (decode_k ctxs (W2N curp) nen)) /\
      LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs_kernel mH' Rdata Rexec final.

  Lemma getmany1 (regs : localsL32) (r : Z) (x : word) :
    map.getmany_of_list regs [r] = Some [x] -> map.get regs r = Some x.
  Proof.
    intros H. unfold map.getmany_of_list in H. cbn [List.map] in H.
    destruct (map.get regs r) as [v|] eqn:E; cbn in H; [|discriminate H].
    inversion H. reflexivity.
  Unshelve. all: try reflexivity.
  Qed.

  Lemma ctx_unsigned (cbase : word) npn pn :
    (pn < npn)%nat -> Zmod.unsigned cbase + 144 * Z.of_nat npn <= 2 ^ 32 ->
    Zmod.unsigned (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat pn))) = Zmod.unsigned cbase + 144 * Z.of_nat pn.
  Proof.
    intros Hp Hcb.
    pose proof (bits.unsigned_range cbase ltac:(lia)) as Hr.
    assert (Hpl: (Z.of_nat pn + 1 <= Z.of_nat npn)) by lia.
    first [rewrite Zmod.unsigned_add | rewrite bits.unsigned_add].
    rewrite Zmod.unsigned_of_Z. rewrite (Z.mod_small (144 * Z.of_nat pn) (2 ^ 32)) by nia.
    apply Z.mod_small. nia.
  Unshelve. all: try reflexivity.
  Qed.

  Theorem kernel_roundtrip :
    forall p_funcs stack_hi ret_addr (kL : list LeakageEvent),
    exists f : LeakageSemantics.leakage -> list LeakageEvent,
    forall (cur cbase qbase tdom tsrc tdst ne cap curp : word) (ctxs : list word)
           (qs : list (list word * list word)) (doms srcs dsts : list word) (npn nen capn : nat)
           (R : mem32 -> Prop) (mH : mem32) stack_lo Rdata (initial : RiscvMachine) (h1 : HW),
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
      getPc initial = Zmod.add p_funcs (bits.of_Z 32 f_rel_pos_kernel) ->
      initial.(getTrace) = Some kL ->
      map.get (getRegs initial) RegisterNames.ra = Some ret_addr ->
      Zmod.unsigned ret_addr mod 4 = 0 ->
      LowerPipeline.arg_regs_contain (getRegs initial) [cur; cbase; qbase; tdom; tsrc; tdst; ne; cap] ->
      LowerPipeline.machine_ok p_funcs stack_lo stack_hi instrs_kernel mH Rdata
        (Separation.sep (compiler.SeparationLogic.program RV32IM ret_addr exit_prog_a0) RsnipK) initial ->
      CtxCfg npn ctxs ->
      @hw_okM 32 h1 ->
      Zmod.unsigned cbase mod 4 = 0 -> Zmod.unsigned cbase + 144 * Z.of_nat npn <= 2 ^ 32 ->
      RT (mkMPrivMachine initial (of_hw h1) Machine) PostU ->
      RT (mkMPrivMachine initial (of_hw h1) Machine)
         (fun s => exists b', s = mkMPrivMachine b' (of_hw h1) Machine /\
            KPost f p_funcs ret_addr stack_lo stack_hi Rdata (Separation.sep (compiler.SeparationLogic.program RV32IM ret_addr exit_prog_a0) RsnipK)
              cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn nen capn R initial b' /\
            exists sf, ExitFinalA ret_addr
              (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) h1 b' sf /\
              RT sf PostU).
  Proof.
    intros p_funcs stack_hi ret_addr kL.
    destruct (kernel_trap_compiled p_funcs stack_hi ret_addr kL) as [f Hf].
    exists f. intros cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn R mH stack_lo Rdata initial h1.
    intros HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Htr Hra Hra4 Hargs Hmok HCfg Hhw Hca4 Hcb HR.
    pose proof (Hf cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn R mH stack_lo Rdata
      (Separation.sep (compiler.SeparationLogic.program RV32IM ret_addr exit_prog_a0) RsnipK) initial
      HM Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 Hpc Htr Hra Hra4 Hargs Hmok) as Hrun.
    refine (kernel_then_exit_a0 (Hw := eq_refl) ret_addr
              (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) h1 initial _ Hhw Hra4 _ _ Hrun _ HR).
    - (* alignement du contexte *)
      pose proof (ctx_unsigned cbase npn ((W2N curp + 1) mod npn) ltac:(apply Nat.mod_upper_bound; lia) Hcb) as E.
      rewrite E. Z.div_mod_to_equations. lia.
    - pose proof (ctx_unsigned cbase npn ((W2N curp + 1) mod npn) ltac:(apply Nat.mod_upper_bound; lia) Hcb) as E.
      rewrite E. pose proof (Nat.mod_upper_bound (W2N curp + 1) npn ltac:(lia)) as Hlt. lia.
    - intros b' (mH' & kH' & nextctx & ctxs' & qs' & Hargs' & Hlog & Htr' & Hod & Hpc' & Hsep & Hnx & Hck & Hlq & Hinv' & Hag & Hmok').
      destruct (ctxs_k_unch _ _ _ Hck) as (Hlc & Hunch).
      destruct Hmok' as (Hmem & Hsub & Hal4 & Hnpc & _).
      subst nextctx.
      assert (Hpn: ((W2N curp + 1) mod npn < npn)%nat) by (apply Nat.mod_upper_bound; lia).
      pose proof (sep_eq_mem _ _ _ _ Hmem Hsep) as HM2.
      assert (HM3: exists R', (array scalar32 (bits.of_Z 32 4) cbase ctxs' * R')%sep (getMem b')).
      { eexists. unfold KArrs in HM2. ecancel_assumption. }
      destruct HM3 as (R' & HM3).
      assert (Hload: forall k, (k <= 35)%nat ->
        exists z, Memory.load_Z (getMem b')
          (slot (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) (4 * Z.of_nat k)) 4 = Some z).
      { intros k Hk. apply (ctx_load cbase ctxs' ((W2N curp + 1) mod npn) k R' (getMem b')); [|exact HM3]. lia. }
      assert (Hz0: exists z, Memory.load_Z (getMem b')
          (slot (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))) 0) 4 = Some z /\ SnipZ z).
      { eexists. split.
        - exact (ctx_load_v cbase ctxs' ((W2N curp + 1) mod npn) 0 R' (getMem b') ltac:(lia) HM3).
        - assert (Hq: nth (36 * ((W2N curp + 1) mod npn) + 0) ctxs' (bits.of_Z 32 0) = nth (36 * ((W2N curp + 1) mod npn)) ctxs (bits.of_Z 32 0)).
          { rewrite Nat.add_0_r. apply Hunch; [lia | | lia].
            rewrite Nat.mul_comm, Nat.mod_mul by lia. lia. }
          rewrite Hq. exact (HCfg _ Hpn). }
      rewrite Hpc' in Hnpc.
      refine (conj Hpc' (conj Hnpc (conj _ (conj _ (conj _ (conj (Hload 32%nat ltac:(lia)) (conj (Hload 2%nat ltac:(lia)) (conj Hz0 (conj _ _))))))))).
      + unfold LowerPipeline.arg_regs_contain in Hargs'.
        assert (Hall: reg_class.all reg_class.arg = [10; 11; 12; 13; 14; 15; 16; 17]) by (vm_compute; reflexivity).
        rewrite Hall in Hargs'. cbn [Datatypes.length firstn] in Hargs'.
        unfold getReg. rewrite (getmany1 _ _ _ Hargs'). reflexivity.
      + eapply program_CodeAt; [exact no_inv_exit|]. ecancel_assumption.
      + exact (program_XAt exit_prog_a0 ret_addr _ (footpr.footpr_sep_subset_l _ _ _ (footpr.footpr_sep_subset_r _ _ _ Hsub))).
      + intros r Hr.
        assert (Hr2: 0 <= r <= 31).
        { cbv [save_regs] in Hr. cbn in Hr. repeat (destruct Hr as [<-|Hr]; [lia|]). destruct Hr. }
        replace (4 * r) with (4 * Z.of_nat (Z.to_nat r)) by lia.
        exact (Hload (Z.to_nat r) ltac:(lia)).
      + exact (snips_of_sep _ _ _ ltac:(ecancel_assumption) (footpr.footpr_sep_subset_r _ _ _ (footpr.footpr_sep_subset_r _ _ _ Hsub))).
  Unshelve. all: try reflexivity.
  Qed.

  (** La postcondition du noyau compilé est un pas [CTrap] du modèle d'isolation ([KIso]). *)
  Lemma KPost_cstep f p_funcs ret_addr stack_lo stack_hi Rdata Rexec cur cbase qbase tdom tsrc tdst curp ctxs qs
    doms srcs dsts npn nen capn R initial final :
    length qs = nen ->
    KPost f p_funcs ret_addr stack_lo stack_hi Rdata Rexec cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts
      npn nen capn R initial final ->
    exists ctxs' qs',
      KIso.CStep npn nen capn doms srcs dsts (KIso.mkCS ctxs qs (W2N curp))
        (decode_k ctxs (W2N curp) nen) (KIso.mkCS ctxs' qs' ((W2N curp + 1) mod npn)).
  Proof.
    intros Hq (mH' & kH' & nextctx & ctxs' & qs' & _ & _ & _ & _ & _ & _ & _ & Hck & Hl2 & _ & Hag & _).
    pose proof (ctxs_k_len _ _ _ Hck) as Hl1.
    exists ctxs', qs'. refine (KIso.CTrap npn nen capn doms srcs dsts (mkCS ctxs qs (W2N curp)) ctxs' qs' _ _ Hag); cbn [cctxs cqs ccur]; lia.
  Qed.
End End2End.
