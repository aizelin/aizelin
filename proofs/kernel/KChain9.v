(** * A5.1 : le cycle du noyau rend, dans l'exécution, un état de nouveau bon.

    [KChain8.KSafe] dit que depuis l'état d'arrivée d'un trap réel, toute exécution du noyau revient sans faute en
    mode non-M ([RT t PostU]) ; [KChain6.Next], lui, n'affirme l'existence d'un état bon suivant que hors de
    l'exécution (quantificateurs existentiels).  [KSafeG] réunit les deux : depuis l'état d'arrivée du trap, toute
    exécution atteint un état [Good2L] (donc bon, en mode U, relié à l'état abstrait).  Preuve : la chaîne en forme
    « introduction » de [KRTEmbedQ] avec pour postcondition [Good2L], établie à la sortie par
    [KChain8.good2_after_cycle] (mêmes faits que dans [loop_step2]). *)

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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7 KTrapG.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import KUCon KUConImg.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).


Section Gen.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapSite := (@site UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).
(** Le journal des entrées-sorties d'un état. *)
Definition logOf (s : MPrivMachine) : list LogItem := RiscvMachine.getLog (getMachine (mpbase s)).

(** Depuis l'état d'arrivée d'un trap réel pris depuis un bon état, toute exécution du noyau atteint un bon état
    suivant, sans changer le journal des entrées-sorties (C6). *)
Definition KSafeG (P : Params) : Prop :=
  forall curp ctxs qs R m0 mc0 h0 sl lg t,
    Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAll (pr_npn P) ctxs ->
    PC (Kset_of P curp ctxs qs) (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
    TrapState h0 sl t -> TrapAny lg h0 t -> RT t (fun s => Good2L P (cs_of curp ctxs qs) s /\ logOf s = lg).

(** C6 : le bon état [s] atteint après le noyau depuis la trap [t], avec ses témoins (processus courant, contextes, files,
    machine) et leur lien exact avec l'état [(curp, ctxs, qs)] d'avant la trap : processus suivant, pas abstrait du noyau
    sur les contextes d'entrée, contextes de sortie, pc et registres repris du contexte du processus suivant. *)
Definition NextW (P : Params) (curp : word) (ctxs : list word) (qs : list (list word * list word)) (t s : MPrivMachine) : Prop :=
  exists b_in h' curp' ctxs' qs' R' m mc h2,
    t = mkMPrivMachine b_in (of_hw h') Machine /\
    (s = mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User /\ Dyn P curp' ctxs' qs' R' m mc h2 /\
     PmpAny h2 /\ UHi (RiscvMachine.getMem m) /\
     RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) /\
     USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8) /\
     CtxAll (pr_npn P) ctxs' /\ PmpPc (RiscvMachine.getPc m) h2 /\ AbsRun P (cs_of curp ctxs qs) (cs_of curp' ctxs' qs')) /\
    W2N curp' = ((W2N curp + 1) mod pr_npn P)%nat /\
    (length qs' = pr_nen P /\
     agree_abs (pr_npn P) (pr_nen P) (absOf ctxs' qs')
       (AbsKernel.step (fun p => W2N (nth p (pr_doms P) (bits.of_Z 32 0))) (fun e => W2N (nth e (pr_srcs P) (bits.of_Z 32 0)))
          (fun e => W2N (nth e (pr_dsts P) (bits.of_Z 32 0))) (pr_capn P)
          (absOf (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) qs)
          (decode_k (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) (W2N curp) (pr_nen P)))) /\
    ctxs_k (W2N curp) (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) ctxs' /\
    RiscvMachine.getPc m = ZToReg (Z.land (Zmod.unsigned (nth (36 * W2N curp' + 32) ctxs' (bits.of_Z 32 0))) (-4)) /\
    (forall r, In r save_regs -> getReg (RiscvMachine.getRegs m) r = nth (36 * W2N curp' + Z.to_nat r) ctxs' (bits.of_Z 32 0)).

Definition KSafeGW (P : Params) : Prop :=
  forall curp ctxs qs R m0 mc0 h0 sl lg t,
    Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAll (pr_npn P) ctxs ->
    PC (Kset_of P curp ctxs qs) (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
    TrapState h0 sl t -> TrapAny lg h0 t -> RT t (fun s => logOf s = lg /\ NextW P curp ctxs qs t s).
Definition NextWA (P : Params) (curp : word) (ctxs : list word) (qs : list (list word * list word)) (t s : MPrivMachine) : Prop :=
  exists b_in h' curp' ctxs' qs' R' m mc h2,
    t = mkMPrivMachine b_in (of_hw h') Machine /\
    (s = mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User /\ Dyn P curp' ctxs' qs' R' m mc h2 /\
     PmpAny h2 /\ UHi (RiscvMachine.getMem m) /\
     RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) /\
     USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8) /\
     CtxAll (pr_npn P) ctxs' /\ PmpPc (RiscvMachine.getPc m) h2 /\ AbsRun P (cs_of curp ctxs qs) (cs_of curp' ctxs' qs')) /\
    W2N curp' = ((W2N curp + 1) mod pr_npn P)%nat /\
    (length qs' = pr_nen P /\
     agree_abs (pr_npn P) (pr_nen P) (absOf ctxs' qs')
       (AbsKernel.step (fun p => W2N (nth p (pr_doms P) (bits.of_Z 32 0))) (fun e => W2N (nth e (pr_srcs P) (bits.of_Z 32 0)))
          (fun e => W2N (nth e (pr_dsts P) (bits.of_Z 32 0))) (pr_capn P)
          (absOf (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) qs)
          (decode_k (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) (W2N curp) (pr_nen P)))) /\
    ctxs_k (W2N curp) (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) ctxs' /\
    RiscvMachine.getPc m = ZToReg (Z.land (Zmod.unsigned (nth (36 * W2N curp' + 32) ctxs' (bits.of_Z 32 0))) (-4)) /\
    (forall r, In r save_regs -> getReg (RiscvMachine.getRegs m) r = nth (36 * W2N curp' + Z.to_nat r) ctxs' (bits.of_Z 32 0)) /\
    CRun (pr_npn P) (pr_nen P) (pr_capn P) (pr_doms P) (pr_srcs P) (pr_dsts P) (cs_of curp ctxs qs)
      (phase_acts (W2N curp) (getRegs b_in) h' ctxs (pr_nen P)) (cs_of curp' ctxs' qs').

Definition KSafeGWA (P : Params) : Prop :=
  forall curp ctxs qs R m0 mc0 h0 sl lg t,
    Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAll (pr_npn P) ctxs ->
    PC (Kset_of P curp ctxs qs) (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
    TrapState h0 sl t -> TrapAny lg h0 t -> RT t (fun s => logOf s = lg /\ NextWA P curp ctxs qs t s).

Lemma nextwa_w P curp ctxs qs t s : NextWA P curp ctxs qs t s -> NextW P curp ctxs qs t s.
Proof.
  intros (b_in & h' & curp' & ctxs' & qs' & R' & m & mc & h2 & Ht & HG & e1 & e2 & e3 & e4 & e5 & _).
  exists b_in, h', curp', ctxs', qs', R', m, mc, h2. exact (conj Ht (conj HG (conj e1 (conj e2 (conj e3 (conj e4 e5)))))).
Qed.

Section KSafeG.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.

  Lemma ksafeG_of_dom (P : Params) : Stat2 P ->
    (forall curp ctxs qs, length ctxs = (36 * pr_npn P)%nat -> length qs = pr_nen P ->
       (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) ->
       Dom S_img (Fk (pr_pf P) (pr_slo P) (pr_shi P)
                    (args8 (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P) (pr_tdst P) (pr_ne P) (pr_cap P))
                    (pr_entry P) (pr_ie P) (pr_it P) (pr_R00 P) (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P)
                    (pr_tdst P) curp ctxs qs (pr_doms P) (pr_srcs P) (pr_dsts P) (pr_npn P) (pr_capn P))) ->
    KSafeG P.
  Proof.
    intros HS2 Hdomf curp ctxs qs R m0 mc0 h0 sl lg t HD Hpmp Hctx HPC HTS HTA.
    pose proof HS2 as HS2c. pose proof HD as HD0.
    destruct HS2 as (HS & Hlo & HR00).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_npn pr_nen pr_capn pr_pf pr_slo pr_shi pr_cur pr_cbase pr_qbase pr_tdom pr_tsrc
      pr_tdst pr_ne pr_cap pr_doms pr_srcs pr_dsts pr_R00 pr_entry pr_ie pr_it] in Hdomf.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
    pose proof HPC as HPC0.
    cbv [Kset_of] in HPC.
    refine (leaf_safe_Q pf shi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
             R slo R00 m0 mc0 h0 entry ie it sl t _ Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 (proj1 HPD)
             Hok0 Hent Hmscr (Hksp _ Hcur) Hea Her (Hdisj _ Hcur) Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4
             (Hcodefar _ Hcur) Hca Hcb HF0 Hsub0 Hregs0 Hvalid0 HPC (TrapState_G _ _ _ HTS) Hpmp
             (fun ctxs' Hl' m Hm k Hk => Hdomf curp ctxs' qs (eq_trans Hl' Hl1) Hl2 Hinv m Hm k Hk) _).
    intros b_in h' mQ Ht HQ1 HQ2 b' sf HK HLk HE.
    (* les CSR de l'arrivée du trap : ceux de [h0] après l'entrée de trap *)
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht' & _).
    pose proof (f_equal mpcsrs (eq_trans (eq_sym Ht) Ht')) as Hcs.
    assert (Hp0 : h_pmpcfg0 h' = h_pmpcfg0 h0) by exact (f_equal r_pmpcfg0 Hcs).
    assert (Hp1 : h_pmpaddr0 h' = h_pmpaddr0 h0) by exact (f_equal r_pmpaddr0 Hcs).
    assert (Hp2 : h_pmpaddr1 h' = h_pmpaddr1 h0) by exact (f_equal r_pmpaddr1 Hcs).
    assert (Hp3 : h_pmpaddr2 h' = h_pmpaddr2 h0) by exact (f_equal r_pmpaddr2 Hcs).
    assert (Hp4 : h_pmpaddr3 h' = h_pmpaddr3 h0) by exact (f_equal r_pmpaddr3 Hcs).
    assert (Hbase : Z.shiftl (h_mtvec h') (-2) = Z.shiftl (h_mtvec h0) (-2)) by exact (f_equal r_mtvb Hcs).
    assert (Hmpp : h_mpp h' = 0) by exact (f_equal r_mpp Hcs).
    (* les informations du point d'arrêt *)
    destruct HTA as (m & mc & HTS2 & pcE & Hpcm & Hsite & Hsc & HUE & Hlg0).
    destruct HTS2 as (cause2 & info2 & mach2 & mc2 & _ & _ & _ & Hc2 & _ & Ht2 & _ & _ & Hr2 & Hm2 & Hx2 & Hlg2).
    cbn [mpbase getMachine] in Hr2, Hm2, Hx2, Ht2, Hlg2.
    pose proof (eq_trans (eq_sym Ht) Ht2) as Hbt.
    assert (Hbin : b_in = mkMetricRiscvMachine mach2 mc2) by exact (f_equal mpbase Hbt).
    pose proof (f_equal mpcsrs Hbt) as Hcs2.
    assert (Hmepc : h_mepc h' = pcE).
    { pose proof (f_equal r_mepc Hcs2) as E. cbn in E. rewrite E. cbv [trap_hw_i]. cbn [h_mepc].
      rewrite Hpcm. unfold pcZ.
      pose proof (site_range _ _ Hsite) as (Hs1 & Hs2 & Hs3); rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia); exact Hs3. }
    destruct HUE as (_ & _ & _ & _ & _ & Hram & _ & _ & Hled0 & _ & _).
    split; cycle 1.
    { destruct HE as (rr & hh & z1 & z2 & z3 & (_ & ms & mcs & -> & _ & _ & _ & _ & _ & HlS) & _).
      unfold logOf. cbn [mpbase getMachine]. rewrite HlS, HLk, Hbin. cbn [getMachine]. rewrite Hlg2. exact Hlg0. }
    refine (good2_after_cycle _ curp ctxs qs R m0 mc0 h0 h' b_in b' mQ sf pcE HS2c HD0 Hpmp Hctx Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE
              Hsc Hmepc _ _ _ HQ1 _).
    - rewrite Hbin. change (TrapSite pcE (RiscvMachine.getRegs mach2)). rewrite Hr2. exact Hsite.
    - rewrite Hbin. change (UHi (RiscvMachine.getMem mach2)). rewrite Hm2. exact (conj Hram Hled0).
    - exact (mci_of_trap _ _ _ _ _ _ Hcs2 Hc2).
    - intros x Hx Hn.
      apply (HQ2 x); [|exact Hn].
      intro Hov. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x (or_introl Hov)). change (lo <= Zmod.unsigned x) in Hx. lia.
  Qed.

  Lemma ksafeGWA_of_dom (P : Params) : Stat2 P ->
    (forall curp ctxs qs, length ctxs = (36 * pr_npn P)%nat -> length qs = pr_nen P ->
       (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) ->
       Dom S_img (Fk (pr_pf P) (pr_slo P) (pr_shi P)
                    (args8 (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P) (pr_tdst P) (pr_ne P) (pr_cap P))
                    (pr_entry P) (pr_ie P) (pr_it P) (pr_R00 P) (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P)
                    (pr_tdst P) curp ctxs qs (pr_doms P) (pr_srcs P) (pr_dsts P) (pr_npn P) (pr_capn P))) ->
    KSafeGWA P.
  Proof.
    intros HS2 Hdomf curp ctxs qs R m0 mc0 h0 sl lg t HD Hpmp Hctx HPC HTS HTA.
    pose proof HS2 as HS2c. pose proof HD as HD0.
    destruct HS2 as (HS & Hlo & HR00).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_npn pr_nen pr_capn pr_pf pr_slo pr_shi pr_cur pr_cbase pr_qbase pr_tdom pr_tsrc
      pr_tdst pr_ne pr_cap pr_doms pr_srcs pr_dsts pr_R00 pr_entry pr_ie pr_it] in Hdomf.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
    pose proof HPC as HPC0.
    cbv [Kset_of] in HPC.
    refine (leaf_safe_Q pf shi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
             R slo R00 m0 mc0 h0 entry ie it sl t _ Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 (proj1 HPD)
             Hok0 Hent Hmscr (Hksp _ Hcur) Hea Her (Hdisj _ Hcur) Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4
             (Hcodefar _ Hcur) Hca Hcb HF0 Hsub0 Hregs0 Hvalid0 HPC (TrapState_G _ _ _ HTS) Hpmp
             (fun ctxs' Hl' m Hm k Hk => Hdomf curp ctxs' qs (eq_trans Hl' Hl1) Hl2 Hinv m Hm k Hk) _).
    intros b_in h' mQ Ht HQ1 HQ2 b' sf HK HLk HE.
    (* les CSR de l'arrivée du trap : ceux de [h0] après l'entrée de trap *)
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht' & _).
    pose proof (f_equal mpcsrs (eq_trans (eq_sym Ht) Ht')) as Hcs.
    assert (Hp0 : h_pmpcfg0 h' = h_pmpcfg0 h0) by exact (f_equal r_pmpcfg0 Hcs).
    assert (Hp1 : h_pmpaddr0 h' = h_pmpaddr0 h0) by exact (f_equal r_pmpaddr0 Hcs).
    assert (Hp2 : h_pmpaddr1 h' = h_pmpaddr1 h0) by exact (f_equal r_pmpaddr1 Hcs).
    assert (Hp3 : h_pmpaddr2 h' = h_pmpaddr2 h0) by exact (f_equal r_pmpaddr2 Hcs).
    assert (Hp4 : h_pmpaddr3 h' = h_pmpaddr3 h0) by exact (f_equal r_pmpaddr3 Hcs).
    assert (Hbase : Z.shiftl (h_mtvec h') (-2) = Z.shiftl (h_mtvec h0) (-2)) by exact (f_equal r_mtvb Hcs).
    assert (Hmpp : h_mpp h' = 0) by exact (f_equal r_mpp Hcs).
    (* les informations du point d'arrêt *)
    destruct HTA as (m & mc & HTS2 & pcE & Hpcm & Hsite & Hsc & HUE & Hlg0).
    destruct HTS2 as (cause2 & info2 & mach2 & mc2 & _ & _ & _ & Hc2 & _ & Ht2 & _ & _ & Hr2 & Hm2 & Hx2 & Hlg2).
    cbn [mpbase getMachine] in Hr2, Hm2, Hx2, Ht2, Hlg2.
    pose proof (eq_trans (eq_sym Ht) Ht2) as Hbt.
    assert (Hbin : b_in = mkMetricRiscvMachine mach2 mc2) by exact (f_equal mpbase Hbt).
    pose proof (f_equal mpcsrs Hbt) as Hcs2.
    assert (Hmepc : h_mepc h' = pcE).
    { pose proof (f_equal r_mepc Hcs2) as E. cbn in E. rewrite E. cbv [trap_hw_i]. cbn [h_mepc].
      rewrite Hpcm. unfold pcZ.
      pose proof (site_range _ _ Hsite) as (Hs1 & Hs2 & Hs3); rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia); exact Hs3. }
    destruct HUE as (_ & _ & _ & _ & _ & Hram & _ & _ & Hled0 & _ & _).
    split.
    { destruct HE as (rr & hh & z1 & z2 & z3 & (_ & ms & mcs & -> & _ & _ & _ & _ & _ & HlS) & _).
      unfold logOf. cbn [mpbase getMachine]. rewrite HlS, HLk, Hbin. cbn [getMachine]. rewrite Hlg2. exact Hlg0. }
    assert (G1 : TrapSite pcE (getRegs b_in)).
    { rewrite Hbin. change (TrapSite pcE (RiscvMachine.getRegs mach2)). rewrite Hr2. exact Hsite. }
    assert (G2 : UHi (getMem b_in)).
    { rewrite Hbin. change (UHi (RiscvMachine.getMem mach2)). rewrite Hm2. exact (conj Hram Hled0). }
    assert (G3 : forall x : word, lo <= Zmod.unsigned x -> map.get (getMem b_in) x <> None -> map.get mQ x <> None).
    { intros x Hx Hn.
      apply (HQ2 x); [|exact Hn].
      intro Hov. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x (or_introl Hov)). change (lo <= Zmod.unsigned x) in Hx. lia. }
    destruct (good2_after_cycle_w _ curp ctxs qs R m0 mc0 h0 h' b_in b' mQ sf pcE HS2c HD0 Hpmp Hctx Hmpp Hbase
                Hp0 Hp1 Hp2 Hp3 Hp4 HK HE Hsc Hmepc G1 G2 (mci_of_trap _ _ _ _ _ _ Hcs2 Hc2) HQ1 G3)
      as (curp' & ctxs' & qs' & R' & mn & mcn & h2 & HG & Hrest).
    exists b_in, h', curp', ctxs', qs', R', mn, mcn, h2. exact (conj Ht (conj HG Hrest)).
  Qed.
End KSafeG.


(** ** Une phase complète, reliée à l'exécution

    [good2_step] : depuis un bon état, toute exécution de la phase utilisateur atteint une trap, et depuis cette
    trap toute exécution du noyau atteint un bon état.  La phase utilisateur vient de [KernelUSysR.user_UTR] (l'état
    d'avant la trap est relié à l'état de départ : seule la RAM utilisateur a changé, [RamOnly]) et de [UT_RM] (les
    registres définis le restent) ; le noyau vient de [KSafeG]. *)
Section Connected.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem good2_step (P : Params) : Stat2 P -> KSafeG P ->
    forall s, Good2 P s -> UT s (fun t => t.(mpmode) = Machine /\ RT t (Good2 P)).
  Proof.
    intros HS2 HKS s Hg.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hu & Hctx & Hpcc).
    subst s.
    pose proof (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof HD as HD0. pose proof HS2 as HS2c.
    destruct HS2 as (HS & Hlo & HR00).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_lo] in Hlo.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & _).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\ TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t)).
    { refine (user_ut Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hu s0 _).
      refine (conj (proj1 Hok0) (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    pose proof (UT_RM s0 _ HUT) as HUT'.
    unfold UT in HUT' |- *. eapply runsToNonDet.runsTo_weaken; [exact HUT'|].
    intros t ((HTA & (m & mc & HTS & HR)) & HRM).
    split; [exact (TrapAny_mode _ _ _ HTA)|].
    pose proof HTS as HTS0.
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht & _ & _ & Hregs' & _ & _).
    assert (Hlow : forall x, Kset pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                     cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn x -> Low x).
    { intros x Hk. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x Hk). unfold Low. lia. }
    assert (HPC : PC (Kset_of (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                    curp ctxs qs) s0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User)).
    { refine (conj _ (conj eq_refl eq_refl)).
      destruct HR as (R1 & R2 & R3 & R4 & _).
      cbv [Kset_of]. cbn [mpbase getMachine].
      refine (conj R1 (conj _ (conj R3 (conj _ _)))).
      - intros x Hk. exact (R2 x (Hlow x Hk)).
      - intros x Hk Hin. exact (R4 x (Hlow x Hk) Hin).
      - intros r Hr. pose proof (HRM r Hr) as Hd. rewrite Ht in Hd. cbn [mpbase getMachine] in Hd, Hregs'.
        rewrite Hregs' in Hd. exact Hd. }
    eapply runsToNonDet.runsTo_weaken; [exact (HKS curp ctxs qs R m0 mc0 h0 _ _ t HD0 Hpmp Hctx HPC HTS0 HTA)|].
    intros s' Hs'. exact (Good2L_Good2 _ _ s' (proj1 Hs')).
  Qed.

  (** [LiveC P n s] : [s] est bon et, si [n > 0], toute exécution depuis [s] fait une phase utilisateur jusqu'à une
      trap puis un cycle du noyau qui atteint un état où [LiveC P (n - 1)] — les [n] phases sont celles de
      l'exécution. *)
  Fixpoint LiveC (P : Params) (n : nat) (s : MPrivMachine) : Prop :=
    match n with
    | O => Good2 P s
    | S n' => Good2 P s /\ UT s (fun t => t.(mpmode) = Machine /\ RT t (LiveC P n'))
    end.

  Theorem liveC_all (P : Params) : Stat2 P -> KSafeG P -> forall n s, Good2 P s -> LiveC P n s.
  Proof.
    intros HS2 HKS n. induction n as [|n IH]; intros s Hg; [exact Hg|].
    split; [exact Hg|].
    unfold UT. eapply runsToNonDet.runsTo_weaken; [exact (good2_step P HS2 HKS s Hg)|].
    intros t (Hm & Hrt). split; [exact Hm|].
    unfold RT in *. eapply runsToNonDet.runsTo_weaken; [exact Hrt|]. exact IH.
  Qed.
End Connected.

End Gen.

Theorem ksafeG_img : KSafeG imgP.
Proof.
  refine (ksafeG_of_dom imgP (stat2_img E_pcode_ex) _).
  intros curp ctxs qs Hl Hlq Hq.
  exact (Fk_dom_img curp ctxs qs Hl Hlq Hq).
Qed.

Theorem ksafeGWA_img : KSafeGWA imgP.
Proof.
  refine (ksafeGWA_of_dom imgP (stat2_img E_pcode_ex) _).
  intros curp ctxs qs Hl Hlq Hq.
  exact (Fk_dom_img curp ctxs qs Hl Hlq Hq).
Qed.

Theorem ksafeGW_img : KSafeGW imgP.
Proof.
  intros curp ctxs qs R m0 mc0 h0 sl lg t HD Hpmp Hctx HPC HTS HTA.
  eapply runsToNonDet.runsTo_weaken; [exact (ksafeGWA_img curp ctxs qs R m0 mc0 h0 sl lg t HD Hpmp Hctx HPC HTS HTA)|].
  intros s (Hl & HN). exact (conj Hl (nextwa_w _ _ _ _ _ _ HN)).
Qed.
