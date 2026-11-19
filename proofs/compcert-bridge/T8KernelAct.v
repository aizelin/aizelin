(** * T8 : [ecall_exec_act] : [ecall_exec_t] avec, en plus, les deux phases abstraites exportees

    Copie de [T8KernelSpU.ecall_exec_t] (qui reste inchange) dont la conclusion remplace [NextRound] par [NextRoundA] :
    memes temoins, plus [MsgExtra] : pour chacune des deux phases du tour, la relation [agree_abs] entre l'etat
    abstrait apres la phase et le pas abstrait [decode (entry_ctxs p regs h ctxs)] applique a l'etat avant la phase.
    Pour la phase du processus courant, [regs] est exactement le jeu de registres de la machine [m] du site de
    l'[ecall] (celui que [EcallLink] identifie a l'etat reduit de CompCert). *)
Require Import Coq.Lists.List.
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
Require Import KSend KRecv KArr Kernel KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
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
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR.
Require Import KChain9 KChain10 KIsoMem.
Require Import coqutil.Word.LittleEndianList.
Require Import KHwInv KImageHex2 t8.T8Kernel processor.KernelPmpProc processor.KernelPmpSnip.
Require KOut KImageHex.
Require compcert.common.Memory compcert.common.Values compcert.common.AST compcert.lib.Integers.
Require Import t8.T8Sim t8.T8Mem t8.T8Ext t8.T8Validate t8.T8Real.
Require Import t8.T8KernelSp.
Local Open Scope Z_scope.
Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).

Definition PhaseAg (P : Params) (p : nat) (regs : regsT) (h : HW) (ctxs : list word) (qs : list (list word * list word))
  (ctxs' : list word) (qs' : list (list word * list word)) : Prop :=
  agree_abs (pr_npn P) (pr_nen P) (absOf ctxs' qs')
    (AbsKernel.step (fun p => W2N (nth p (pr_doms P) (bits.of_Z 32 0))) (fun e => W2N (nth e (pr_srcs P) (bits.of_Z 32 0)))
       (fun e => W2N (nth e (pr_dsts P) (bits.of_Z 32 0))) (pr_capn P)
       (absOf (entry_ctxs p regs h ctxs) qs)
       (decode (entry_ctxs p regs h ctxs) p (pr_nen P))).

Definition MsgExtra (P : Params) (curp : word) (ctxs : list word) (qs : list (list word * list word)) (regs : regsT)
  (ctxs2 : list word) (qs2 : list (list word * list word)) : Prop :=
  exists (h1 : HW) (ctxs1 : list word) (qs1 : list (list word * list word)) (curp1 : word) (regsC : regsT) (h2 : HW),
    (W2N curp1 = (W2N curp + 1) mod pr_npn P)%nat /\
    PhaseAg P (W2N curp) regs h1 ctxs qs ctxs1 qs1 /\
    PhaseAg P (W2N curp1) regsC h2 ctxs1 qs1 ctxs2 qs2.

(** [NextRound] avec les memes temoins, plus les phases abstraites ; [regs] : registres du site de l'[ecall]. *)
Definition NextRoundA (P : Params) (cs : CS) (curp : word) (ctxs : list word) (qs : list (list word * list word)) (regs : regsT) (s2 : MPrivMachine) : Prop :=
  exists curp2 ctxs2 qs2 R2 m2 mc2 h22,
    s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
    Dyn P curp2 ctxs2 qs2 R2 m2 mc2 h22 /\ PmpAny h22 /\ UHi (RiscvMachine.getMem m2) /\
    RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4) /\
    USt3 (RiscvMachine.getPc m2) (getReg (RiscvMachine.getRegs m2) 1) (getReg (RiscvMachine.getRegs m2) 8) /\
    CtxAll (pr_npn P) ctxs2 /\ PmpPc (RiscvMachine.getPc m2) h22 /\ AbsRun P cs (cs_of curp2 ctxs2 qs2) /\
    W2N curp2 = W2N curp /\ (DiffInv ctxs -> DiffInv ctxs2) /\
    MsgExtra P curp ctxs qs regs ctxs2 qs2.

Lemma NextRoundA_NextRound P cs curp ctxs qs regs s2 : NextRoundA P cs curp ctxs qs regs s2 -> NextRound P cs curp ctxs s2.
Proof.
  intros (curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h22 & Es & HD2 & Hpa2 & Huh2 & Hnpc2 & Hus2 & Hca2 & Hpp2 & Hab2 & Hw2 & HDI2 & _).
  exists curp2, ctxs2, qs2, R2, m2, mc2, h22.
  exact (conj Es (conj HD2 (conj Hpa2 (conj Huh2 (conj Hnpc2 (conj Hus2 (conj Hca2 (conj Hpp2 (conj Hab2 (conj Hw2 HDI2)))))))))).
Qed.

Section ChainST.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem ecall_exec_act (P : Params) (HS2 : Stat2 P) (HK : KSafeGWS P) (HnP : pr_npn P = 2%nat)
    cs curp ctxs qs R m0 mc0 h0
    (HD : Dyn P curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
    (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
    (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
    (Hctx : CtxAll (pr_npn P) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun P cs (cs_of curp ctxs qs))
    (Hdiff : cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0))) <> cfg_of_snip (Zmod.unsigned (nth (36 * ((W2N curp + 1) mod pr_npn P)) ctxs (bits.of_Z 32 0)))) :
    UT (G0 m0 mc0 h0)
      (fun t => mpmode t = Machine /\
         exists m mc pcE,
           TrapState h0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User) t /\
           RiscvMachine.getPc m = pcZ pcE /\ TrapSite pcE (RiscvMachine.getRegs m) /\
           Zmod.unsigned (RiscvMachine.getPc m) mod 4 = 0 /\
           runsToNonDet.runsTo XS t
             (fun s2 => (exists c1, ExecOut P (h_pmpcfg0 h0) (W2N curp) qs m s2 c1) /\
                        NextRoundA P cs curp ctxs qs (RiscvMachine.getRegs m) s2)).
  Proof.
    pose proof (dyn_len P curp ctxs qs R m0 mc0 h0 HD) as (Hlen & Hcurlt).
    pose proof (phaseS Hled P HS2 HK cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs) as U1.
    unfold UT. eapply runsToNonDet.runsTo_weaken; [exact U1|].
    intros t1 (Hmode1 & (lg & HTA1) & (m1x & mc1x & HTS1x & HRam1) & HRT1).
    refine (conj Hmode1 _).
    destruct HTA1 as (m & mc & HTS1 & pcE & Hpcm & Hsite & _).
    assert (Hal : Zmod.unsigned (RiscvMachine.getPc m) mod 4 = 0 /\ Zmod.unsigned (RiscvMachine.getPc m) + 4 < 4294967296).
    { rewrite Hpcm. unfold pcZ.
      destruct Hsite as [ (E & _) | [ (E & _) | [ (E & _) | (E & _) ] ] ]; subst pcE;
        rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia); split; reflexivity || lia. }
    exists m, mc, pcE. refine (conj HTS1 (conj Hpcm (conj Hsite (conj (proj1 Hal) _)))).
    refine (RT_XS _ _ _ HRT1 _).
    intros s1 (HG1 & HNW1 & HSP1 & HHI1 & HISO1).
    pose proof HNW1 as HNW1c.
    destruct HNW1c as (b_in1 & h1' & curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & Ht1 & (Hs1 & HD1 & Hpa1 & Huh1 & Hnn1 & Hus1 & Hca1 & Hpp1 & Hab1) & Hcur1 & (Hlq1 & Hag1) & Htrap1 & _).
    pose proof (phaseS Hled P HS2 HK cs curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1 Hpa1 Huh1 Hnn1 Hus1 Hca1 Hpp1 (AbsRun_trans _ _ _ _ Habs Hab1)) as U2.
    rewrite Hs1.
    refine (UT_XS _ _ _ U2 _).
    intros t2 (_ & _ & _ & HRT2).
    refine (RT_XS _ _ _ HRT2 _).
    intros s2 (_ & HNW2 & HSP2 & HHI2 & HISO2).
    apply runsToNonDet.runsToDone.
    destruct HNW2 as (b_in2 & h2' & curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h22 & Ht2 & (Hs2 & HD2 & Hpa2 & Huh2 & Hnn2 & Hus2 & Hca2 & Hpp2 & Hab2) & Hcur2 & (Hlq2 & Hag2) & Htrap2 & Hpc2 & Hregs2).
    refine (conj _ _).
    2: { (* l'état du tour suivant *)
      assert (Hbr : getRegs b_in1 = RiscvMachine.getRegs m).
      { pose proof HTS1 as HTS1b.
        destruct HTS1b as (cause0 & info0 & mach0 & mc0' & _ & _ & _ & _ & _ & Ht0 & _ & _ & Hregs0 & _).
        cbn [mpbase getMachine] in Hregs0.
        rewrite Ht0 in Ht1.
        pose proof (f_equal mpbase Ht1) as Hb0. cbn in Hb0. rewrite <- Hb0. cbn. exact Hregs0. }
      pose proof Hcur1 as Hcur1o.
      pose proof (dyn_len P curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1) as (Hlen1 & Hc1lt).
      rewrite HnP in Hlen, Hlen1, Hcurlt, Hc1lt, Hcur1, Hcur2. cbn in Hlen, Hlen1.
      assert (Hp2 : W2N curp2 = W2N curp).
      { assert (Hp01 : W2N curp = 0%nat \/ W2N curp = 1%nat) by lia.
        destruct Hp01 as [E|E]; rewrite E in Hcur1; cbn in Hcur1; rewrite Hcur1 in Hcur2; cbn in Hcur2; lia. }
      exists curp2, ctxs2, qs2, R2, m2, mc2, h22.
      refine (conj Hs2 (conj HD2 (conj Hpa2 (conj Huh2 (conj Hnn2 (conj Hus2 (conj Hca2 (conj Hpp2 (conj _ (conj Hp2 (conj _ _))))))))))).
      - exact (AbsRun_trans _ _ _ _ (AbsRun_trans _ _ _ _ Habs Hab1) Hab2).
      - intro D. refine (diff_step (W2N curp1) _ _ ctxs1 ctxs2 Hc1lt Hlen1 Htrap2 _).
        exact (diff_step (W2N curp) _ _ ctxs ctxs1 Hcurlt Hlen Htrap1 D).
      - exists h1', ctxs1, qs1, curp1, (getRegs b_in2), h2'.
        refine (conj Hcur1o (conj _ _)).
        + unfold PhaseAg. rewrite <- Hbr. exact Hag1.
        + unfold PhaseAg. exact Hag2. }
    exists (h_pmpcfg0 h21).
    exists m2, mc2, h22. refine (conj Hs2 _).
    (* le trap du premier cycle *)
    pose proof HTS1 as HTS1c.
    destruct HTS1c as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht & _ & _ & Hregs' & Hmem' & _).
    cbn [mpbase getMachine] in Hregs', Hmem'.
    rewrite Ht in Ht1.
    pose proof (f_equal mpbase Ht1) as Hb. pose proof (f_equal mpcsrs Ht1) as Hcs.
    cbn in Hb, Hcs. subst b_in1.
    assert (Hmepc : h_mepc h1' = Zmod.unsigned (RiscvMachine.getPc m)).
    { pose proof (f_equal r_mepc Hcs) as E. cbn in E. cbv [trap_hw_i] in E. cbn [h_mepc] in E.
      unfold regToZ_unsigned in E. rewrite <- E. apply t8.T8Kernel.land_m4. exact (proj1 Hal). }
    rewrite HnP in Hcur1, Hcur2, Hcurlt.
    assert (Hall : (W2N curp1 < 2)%nat /\ W2N curp <> W2N curp1 /\ W2N curp2 = W2N curp).
    { assert (Hp01 : W2N curp = 0%nat \/ W2N curp = 1%nat) by lia.
      destruct Hp01 as [E|E]; rewrite E in Hcur1; cbn in Hcur1; rewrite Hcur1 in Hcur2; cbn in Hcur2; rewrite E, Hcur1, Hcur2; lia. }
    destruct Hall as (Hq & Hpq & Hp2).
    rewrite HnP in Hlen. cbn in Hlen.
    pose proof (ctxs_roundtrip (W2N curp) (W2N curp1) 2 (RiscvMachine.getRegs mach') h1' ctxs ctxs1 (getRegs b_in2) h2' ctxs2
                  Hpq Hcurlt Hq Hlen Htrap1 Htrap2) as (RR & RP).
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
    - intros r Hr N11. rewrite (Hregs2 r Hr), Hp2.
      exact (eq_trans (RR r Hr N11) (f_equal (fun rr => MinimalMMIO.getReg rr r) Hregs')).
    - rewrite Hs2 in HSP2. unfold SpResume in HSP2. cbn [mpbase getMachine] in HSP2.
      rewrite HnP, <- Hcur2, Hp2 in HSP2. rewrite HSP2.
      destruct Htrap1 as (Htl & Htu & Htp).
      assert (Hbound : (36 * W2N curp + 35 <= Datatypes.length ctxs)%nat) by (apply (Nat.le_trans _ 72); [lia | exact (Nat.eq_le_incl _ _ (eq_sym Hlen))]).
      assert (Hle : length (entry_ctxs (W2N curp) (RiscvMachine.getRegs mach') h1' ctxs) = length ctxs) by (apply length_entry_ctxs; exact Hbound).
      rewrite (Htu (36 * W2N curp + 2)%nat).
      + rewrite (nth_entry_2 (W2N curp) _ h1' ctxs Hbound).
        exact (f_equal (fun rr => MinimalMMIO.getReg rr 2) Hregs').
      + refine (Nat.lt_le_trans _ (Datatypes.length ctxs) _ _ (Nat.eq_le_incl _ _ (eq_sym Hle))); lia.
      + rewrite mod36 by lia. discriminate.
      + lia.
    - refine (eq_trans Hpc2 _). rewrite Hp2, RP, Hmepc. exact (pc_plus4 _ (proj1 Hal) (proj2 Hal)).
    - intros x Hx Hown.
      pose proof (HISO2 x Hx Hown) as H2. rewrite Hs2 in H2. cbn [mpbase getMachine] in H2. rewrite H2.
      pose proof (HHI1 x Hx) as H1. rewrite Hs1, Ht in H1. cbn [mpbase getMachine] in H1.
      exact (eq_trans H1 (f_equal (fun mm => map.get mm x) Hmem')).
    - intros x Hx.
      pose proof (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as E0.
      pose proof (UEnv_of_Dyn P curp2 ctxs2 qs2 R2 m2 mc2 h22 HS2 HD2 Huh2) as E2.
      pose proof (UEnv_code_same _ _ _ _ _ _ _ _ E2 E0 x Hx) as Hc.
      assert (HmemEq : RiscvMachine.getMem m = RiscvMachine.getMem m1x).
      { destruct HTS1x as (c2' & i2 & mb & mcb & _ & _ & _ & _ & _ & Htb & _ & _ & _ & Hmb & _).
        cbn [mpbase getMachine] in Hmb.
        pose proof (f_equal (fun y => RiscvMachine.getMem (getMachine (mpbase y))) (eq_trans (eq_sym Ht) Htb)) as E.
        cbn in E. rewrite Hmem' in E. rewrite E. exact Hmb. }
      rewrite Hc, HmemEq.
      exact (eq_sym (proj1 (proj2 HRam1) x (CodeReg_low x Hx))).
    - (* les piles des deux processus sont disjointes *)
      rewrite HnP in Hdiff.
      destruct Htrap1 as (Htl & Htu & Htp).
      assert (Hbound : (36 * W2N curp + 35 <= Datatypes.length ctxs)%nat) by (apply (Nat.le_trans _ 72); [lia | exact (Nat.eq_le_incl _ _ (eq_sym Hlen))]).
      assert (Hle : length (entry_ctxs (W2N curp) (RiscvMachine.getRegs mach') h1' ctxs) = length ctxs) by (apply length_entry_ctxs; exact Hbound).
      assert (Hq0 : nth (36 * W2N curp1 + 0) ctxs1 (bits.of_Z 32 0) = nth (36 * W2N curp1 + 0) ctxs (bits.of_Z 32 0)).
      { rewrite (Htu (36 * W2N curp1 + 0)%nat).
        - rewrite (nth_entry_other (W2N curp) (W2N curp1) 0 _ h1' ctxs); try reflexivity; lia.
        - assert (Hb2 : (72 <= Datatypes.length ctxs)%nat) by exact (Nat.eq_le_incl _ _ (eq_sym Hlen)).
          refine (Nat.lt_le_trans _ (Datatypes.length ctxs) _ _ (Nat.eq_le_incl _ _ (eq_sym Hle))); lia.
        - rewrite mod36 by lia. discriminate.
        - lia. }
      pose proof (dyn_cfg P curp ctxs qs R m0 mc0 h0 HD) as C0.
      pose proof (dyn_cfg P curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1) as C1.
      apply (own_disjoint (h_pmpcfg0 h0) (h_pmpcfg0 h21) (pmpany_cfg h0 Hpmp) (pmpany_cfg h21 Hpa1)).
      rewrite C0, C1. rewrite Nat.add_0_r in Hq0. rewrite Hq0.
      rewrite Hcur1. exact Hdiff.
    - (* domaine : RAM utilisateur, code et rodata sont en mémoire dans [m] et [m2] *)
      intros x Hx.
      pose proof (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as E0.
      pose proof (UEnv_of_Dyn P curp2 ctxs2 qs2 R2 m2 mc2 h22 HS2 HD2 Huh2) as E2.
      assert (HmemEq : RiscvMachine.getMem m = RiscvMachine.getMem m1x).
      { destruct HTS1x as (c2' & i2 & mb & mcb & _ & _ & _ & _ & _ & Htb & _ & _ & _ & Hmb & _).
        cbn [mpbase getMachine] in Hmb.
        pose proof (f_equal (fun y => RiscvMachine.getMem (getMachine (mpbase y))) (eq_trans (eq_sym Ht) Htb)) as E.
        cbn in E. rewrite Hmem' in E. rewrite E. exact Hmb. }
      destruct Hx as [Hram | Hcode].
      + split.
        * rewrite HmemEq.
          destruct E0 as (_ & _ & _ & _ & _ & Ram0 & _).
          pose proof (Ram0 x Hram) as N0.
          destruct (map.get (RiscvMachine.getMem m0) x) as [v|] eqn:Ev; [|exfalso; apply N0; reflexivity].
          destruct ((proj1 (proj1 HRam1)) x v Ev) as (v2 & H2). rewrite H2. discriminate.
        * destruct E2 as (_ & _ & _ & _ & _ & Ram2 & _). exact (Ram2 x Hram).
      + split.
        * rewrite HmemEq.
          rewrite (proj1 (proj2 HRam1) x (CodeReg_low x Hcode)).
          exact (UEnv_code_mapped _ _ _ _ E0 x Hcode).
        * exact (UEnv_code_mapped _ _ _ _ E2 x Hcode).
    - (* la valeur reprise dans a1 : tête de la file de l'endpoint pour une réception *)
      assert (Hnpn : (W2N curp < pr_npn P)%nat) by (rewrite HnP; exact Hcurlt).
      assert (Hbound : (36 * W2N curp + 35 <= Datatypes.length ctxs)%nat) by (apply (Nat.le_trans _ 72); [lia | exact (Nat.eq_le_incl _ _ (eq_sym Hlen))]).
      destruct (dyn_len P curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1) as (Hlen1 & _).
      rewrite HnP in Hlen1.
      assert (Hbound1 : (36 * W2N curp1 + 35 <= Datatypes.length ctxs1)%nat) by (apply (Nat.le_trans _ 72); [lia | exact (Nat.eq_le_incl _ _ (eq_sym Hlen1))]).
      assert (In11 : In 11 save_regs) by exact (in_save_regs 11 ltac:(lia) ltac:(discriminate)).
      assert (In17 : In 17 save_regs) by exact (in_save_regs 17 ltac:(lia) ltac:(discriminate)).
      assert (In10 : In 10 save_regs) by exact (in_save_regs 10 ltac:(lia) ltac:(discriminate)).
      pose proof (proj1 Hag2 (W2N curp) Hnpn) as A2.
      pose proof (proj1 Hag1 (W2N curp) Hnpn) as A1.
      rewrite (Hregs2 11 In11), Hp2. change (Z.to_nat 11) with 11%nat.
      transitivity (AbsKernel.locals (absOf ctxs1 qs1) (W2N curp)).
      + change (nth (36 * W2N curp + 11) ctxs2 (bits.of_Z 32 0)) with (AbsKernel.locals (absOf ctxs2 qs2) (W2N curp)).
        rewrite A2.
        rewrite (step_other_locals _ _ _ _ _ _ _ (ltac:(rewrite decode_actor; intro E; apply Hpq; symmetry; exact E))).
        cbn [absOf AbsKernel.locals].
        exact (nth_entry_other (W2N curp1) (W2N curp) 11 (getRegs b_in2) h2' ctxs1 Hbound1 (not_eq_sym Hpq) ltac:(lia)).
      + rewrite A1, abs_local_wspec.
        rewrite (nth_entry_saved (W2N curp) _ h1' ctxs 11 Hbound In11), (nth_entry_saved (W2N curp) _ h1' ctxs 17 Hbound In17),
                (nth_entry_saved (W2N curp) _ h1' ctxs 10 Hbound In10).
        cbn [RiscvMachine.getRegs MetricRiscvMachine.getMachine].
        rewrite Hregs'. reflexivity.
  Qed.
End ChainST.

Theorem ecall_exec_act_img : forall cs curp ctxs qs R m0 mc0 h0, Dyn imgP curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) ->
  RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) ->
  USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) ->
  CtxAll (pr_npn imgP) ctxs -> PmpPc (RiscvMachine.getPc m0) h0 -> AbsRun imgP cs (cs_of curp ctxs qs) ->
  cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0))) <> cfg_of_snip (Zmod.unsigned (nth (36 * ((W2N curp + 1) mod pr_npn imgP)) ctxs (bits.of_Z 32 0))) ->
  UT (G0 m0 mc0 h0)
    (fun t => mpmode t = Machine /\
       exists m mc pcE,
         TrapState h0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User) t /\
         RiscvMachine.getPc m = pcZ pcE /\ TrapSite pcE (RiscvMachine.getRegs m) /\
         Zmod.unsigned (RiscvMachine.getPc m) mod 4 = 0 /\
         runsToNonDet.runsTo XS t
           (fun s2 => (exists c1, ExecOut imgP (h_pmpcfg0 h0) (W2N curp) qs m s2 c1) /\
                      NextRoundA imgP cs curp ctxs qs (RiscvMachine.getRegs m) s2)).
Proof.
  intros. refine (ecall_exec_act Hled_img imgP (stat2_img E_pcode_ex) ksafeGWS_img _ cs curp ctxs qs R m0 mc0 h0 H H0 H1 H2 H3 H4 H5 H6 H7).
  vm_compute. reflexivity.
Qed.

Print Assumptions ecall_exec_act_img.
