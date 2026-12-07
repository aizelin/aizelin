(** * C4 : isolation mémoire des processus, dans l'exécution.

    [KernelUSys.user_store_confined] ne parlait que d'un rangement isolé.  Ici, pour toute phase complète de
    l'exécution (une phase utilisateur jusqu'à sa trap, puis le cycle du noyau jusqu'au bon état suivant) :
    - [ksafeH_of_dom], [ksafeH_img] : comme [KChain9.KSafeG], et de plus le cycle du noyau ne change aucun octet
      au-dessus de [pr_lo P] ([HighSame]) — le noyau compilé ne touche que son empreinte [Fk], sous [pr_lo P], le
      reste de la mémoire est le cadre [mQ] de [compiler_correct_wp] ([high_of_dyn]) ;
    - [good2L_iso_step] : comme [KChain10.good2L_step], et de plus le bon état suivant [s'] ne diffère de l'état de
      départ [s] au-dessus de [pr_lo P] que dans la pile du processus courant ([PhaseIso] ; la phase utilisateur
      par [KernelUSysR.RamOnly], le noyau par [HighSame]).  Pour l'image, la pile de l'autre processus
      ([0x4000, 0x6000) ou [0x6000, 0x8000)) et le reste de la RAM utilisateur sont donc inchangés pendant toute
      la phase. *)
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
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KOwnHi KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR.

Open Scope Z_scope.

Require Import KChain9 KChain10.
Require Import KUCon KUConImg.

Section Gen.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapSite := (@site UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

(** Au-dessus de [pr_lo P], la mémoire de [s] est celle de [t]. *)
Definition HighSame (P : Params) (t s : MPrivMachine) : Prop :=
  forall x : word, pr_lo P <= Zmod.unsigned x ->
    map.get (RiscvMachine.getMem (getMachine (mpbase s))) x = map.get (RiscvMachine.getMem (getMachine (mpbase t))) x.

(** [KSafeG], et le cycle du noyau ne change rien au-dessus de [pr_lo P]. *)
Definition KSafeH (P : Params) : Prop :=
  forall curp ctxs qs R m0 mc0 h0 sl lg t,
    Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAll (pr_npn P) ctxs ->
    PC (Kset_of P curp ctxs qs) (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
    TrapState h0 sl t -> TrapAny lg h0 t -> RT t (fun s => Good2L P (cs_of curp ctxs qs) s /\ HighSame P t s).

(** Un état [Dyn] de reste [eq mQ] : au-dessus de [pr_lo P], sa mémoire est [mQ] (l'empreinte du noyau est
    au-dessous). *)
Lemma high_of_dyn (P : Params) curp ctxs qs mQ m mc h :
  Stat P -> Dyn P curp ctxs qs (eq mQ) m mc h ->
  forall x : word, pr_lo P <= Zmod.unsigned x -> map.get (RiscvMachine.getMem m) x = map.get mQ x.
Proof.
  intros HS HD x Hx.
  destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_lo] in Hx.
  destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                  & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
  destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & _).
  destruct HF0 as (m1 & m2 & (Hm & Hd) & H1 & H2). subst m2.
  rewrite Hm, map.get_putmany_dec.
  destruct (map.get mQ x) as [v|] eqn:E; [reflexivity|].
  destruct (map.get m1 x) as [v|] eqn:E1; [|reflexivity].
  exfalso. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x (or_introl (ex_intro _ m1 (ex_intro _ v (conj H1 E1))))). lia.
Qed.

Section KSafeH.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.

  Lemma ksafeH_of_dom (P : Params) : Stat2 P ->
    (forall curp ctxs qs, length ctxs = (36 * pr_npn P)%nat -> length qs = pr_nen P ->
       (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) ->
       Dom S_img (Fk (pr_pf P) (pr_slo P) (pr_shi P)
                    (args8 (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P) (pr_tdst P) (pr_ne P) (pr_cap P))
                    (pr_entry P) (pr_ie P) (pr_it P) (pr_R00 P) (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P)
                    (pr_tdst P) curp ctxs qs (pr_doms P) (pr_srcs P) (pr_dsts P) (pr_npn P) (pr_capn P))) ->
    KSafeH P.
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
    destruct HTS2 as (cause2 & info2 & mach2 & mc2 & _ & _ & _ & Hc2 & _ & Ht2 & _ & _ & Hr2 & Hm2 & Hx2 & _).
    cbn [mpbase getMachine] in Hr2, Hm2, Hx2, Ht2.
    pose proof (eq_trans (eq_sym Ht) Ht2) as Hbt.
    assert (Hbin : b_in = mkMetricRiscvMachine mach2 mc2) by exact (f_equal mpbase Hbt).
    pose proof (f_equal mpcsrs Hbt) as Hcs2.
    assert (Hmepc : h_mepc h' = pcE).
    { pose proof (f_equal r_mepc Hcs2) as E. cbn in E. rewrite E. cbv [trap_hw_i]. cbn [h_mepc].
      rewrite Hpcm. unfold pcZ.
      pose proof (site_range _ _ Hsite) as (Hs1 & Hs2 & Hs3); rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia); exact Hs3. }
    destruct HUE as (_ & _ & _ & _ & _ & Hram & _ & _ & Hled0 & _ & _).
    split.
    2: {
      intros x Hx.
      destruct (good_after_cycle_x _ curp ctxs qs R m0 mc0 h0 h' (getRegs b_in) (eq mQ) b' sf (proj1 HS2c) HD0 Hmpp Hbase
                  Hp0 Hp1 Hp2 Hp3 Hp4 HK HE) as (curp' & ctxs' & qs' & mf & mcf & h2 & Hsf & HDf & _).
      rewrite Hsf, Ht. cbn [mpbase getMachine].
      rewrite (high_of_dyn _ curp' ctxs' qs' mQ mf mcf h2 (proj1 HS2c) HDf x Hx).
      assert (Hc : map.get mQ x <> None \/ map.get mQ x = None)
        by (destruct (map.get mQ x); [left; discriminate | right; reflexivity]).
      destruct Hc as [Hc | Hc]; [exact (HQ1 x Hc) |].
      rewrite Hc. symmetry.
      destruct (map.get (RiscvMachine.getMem (getMachine b_in)) x) eqn:E2; [|reflexivity].
      exfalso. refine (HQ2 x _ _ Hc).
      - intro Hov. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x (or_introl Hov)). change (lo <= Zmod.unsigned x) in Hx. lia.
      - rewrite E2. discriminate. }
    refine (good2_after_cycle _ curp ctxs qs R m0 mc0 h0 h' b_in b' mQ sf pcE HS2c HD0 Hpmp Hctx Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE
              Hsc Hmepc _ _ _ HQ1 _).
    - rewrite Hbin. change (TrapSite pcE (RiscvMachine.getRegs mach2)). rewrite Hr2. exact Hsite.
    - rewrite Hbin. change (UHi (RiscvMachine.getMem mach2)). rewrite Hm2. exact (conj Hram Hled0).
    - exact (mci_of_trap _ _ _ _ _ _ Hcs2 Hc2).
    - intros x Hx Hn.
      apply (HQ2 x); [|exact Hn].
      intro Hov. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x (or_introl Hov)). change (lo <= Zmod.unsigned x) in Hx. lia.
  Qed.
End KSafeH.

(** [s'] ne diffère de [s] au-dessus de [pr_lo P] que dans la pile du processus dont la configuration PMP est
    celle de [s], et dans la RAM haute [0x8000, 0x10000) ([OwnStH], [KOwnHi]). *)
Definition PhaseIso (P : Params) (s s' : MPrivMachine) : Prop :=
  forall x : word, pr_lo P <= Zmod.unsigned x -> ~ OwnStH (r_pmpcfg0 (mpcsrs s)) x ->
    map.get (RiscvMachine.getMem (getMachine (mpbase s'))) x = map.get (RiscvMachine.getMem (getMachine (mpbase s))) x.

Section IsoStep.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem good2L_iso_step (P : Params) : Stat2 P -> KSafeH P ->
    forall cs s, Good2L P cs s ->
      UT s (fun t => t.(mpmode) = Machine /\ RT t (fun s' => Good2L P cs s' /\ PhaseIso P s s')).
  Proof.
    intros HS2 HKS cs s Hg.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hu & Hctx & Hpcc & Habs).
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
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht & _ & _ & Hregs' & Hmem' & _).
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
    intros s' ((c1 & c2 & c3 & c4 & c5 & c6 & c7 & c8 & c9 & c10 & c11 & c12 & c13 & c14 & c15 & Hab') & Hhi').
    split.
    2: {
      intros x Hx Hown. rewrite (Hhi' x Hx), Ht. cbn [mpbase getMachine]. rewrite Hmem'. cbn [mpbase getMachine].
      exact (proj2 (proj2 (proj2 (proj2 HR))) x (notOwnStH _ _ Hown)). }
    exists c1, c2, c3, c4, c5, c6, c7. refine (conj c8 (conj c9 (conj c10 (conj c11 (conj c12 (conj c13 (conj c14 (conj c15 _)))))))).
    exact (AbsRun_trans _ _ _ _ Habs Hab').
  Qed.
End IsoStep.

End Gen.

Theorem ksafeH_img : KSafeH imgP.
Proof.
  refine (ksafeH_of_dom imgP (stat2_img E_pcode_ex) _).
  intros curp ctxs qs Hl Hlq Hq.
  exact (Fk_dom_img curp ctxs qs Hl Hlq Hq).
Qed.

