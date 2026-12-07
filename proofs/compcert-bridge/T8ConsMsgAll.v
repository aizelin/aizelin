(** * T8 : côté machine, chaque réception du consommateur écrit son octet sur le port (sans lien CompCert)

    Énoncé sur la machine de spécification seule (aucun lien avec CompCert : le [sw] vers 0x1001200c n'a pas de sémantique
    CompCert, [T8Cons.sw_vint_stuck], donc les réceptions [n >= 1] ne se relient pas à l'[Asm]).  Il généralise à tout rang [k]
    le résultat de [T8ConsMsgFinalL.consumer_msg_final_log] (rang 0) :

    - [goodO_reach_D] : depuis [GoodO k], toute exécution atteint un état [GoodO k] au pc 0x3068 (reprise du consommateur après
      [sys_recv]), car seule cette reprise écrit sur le port ([KOut.phase_log]) : un pas de phase hors 0x3068 conserve le journal ;
    - [cons_recv_write] : depuis un tel état, l'octet reçu (a1) est [msgw (k mod 20)] (clause D de [KOut.Auto] : le noyau a livré
      au consommateur le [k]-ième octet du producteur, tête de la file 0), le journal est [outlog k], et toute exécution atteint le
      trap de l'[ecall] de [sys_yield] (0x3074) avec le journal [outlog (k+1)] : un [sw] de [msgw (k mod 20) << 16] sur le port,
      une seule écriture de plus ;
    - [system_cons_write_all] : depuis le reset, pour tout [k], toute exécution atteint un tel état, sous l'hypothèse nommée
      [H_output_live] (vivacité de la sortie : depuis le reset, toute exécution atteint [GoodO n]). Cette vivacité n'est PAS
      démontrée sur la famille Q (celle de la famille IrqOff, [KLive.system_output_live], est abandonnée) : elle est passée en argument.

    Ne dit rien de l'exécution au-delà du trap, ni du temps ; la machine est celle de la spécification ([XS]). *)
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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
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
Require Import t8.T8RoundSim t8.T8RoundSimC.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8LinkSegProd2 t8.T8LinkSegProd3 t8.T8LinkStart3 t8.T8LinkSegCons.
Require Import t8.T8EcallFirstProdFinal t8.T8ExtConf t8.T8End t8.T8RunsToDet t8.T8EndT t8.T8EcallProd t8.T8LinkSegModes t8.T8LinkSegModesC
  t8.T8KernelSpU t8.T8LinkCrt0 t8.T8LinkConsB t8.T8LinkConsC3 t8.T8LinkConsLoop t8.T8RoundGen t8.T8EcallFirstRegs t8.T8LinkPriv8
  t8.T8Rz t8.T8LinkSegRz t8.T8TrapEntry t8.T8EcallStep t8.T8Link.
Require Import t8.T8EcallFirstProdBootEnv t8.T8EcallFirstProd t8.T8LinkPriv10 t8.T8LinkPriv11 t8.T8LinkSegMain5 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain9 t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallLinkFinal t8.T8LinkLoop1 t8.T8LinkLoop2 t8.T8ExecOutCongr t8.T8EcallLinkAsm.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).
Local Notation word := (bits 32).
Require Import riscv.Utility.runsToNonDet.
Require Import KHwInv KHwMem KChain10 KOut KHwOutCore KReset KFinalC.
Require Import t8.T8ConsMsgOut.
Require KImageHex.
Import ListNotations.

Local Notation pcm s := (RiscvMachine.getPc (getMachine (mpbase s))).

(** [goodO_step_m] (KOut) avec le journal de l'état suivant : [logOf s' = phase_log ...]. *)
Lemma goodO_step_log k s : GoodO k s ->
  UT s (fun t => t.(mpmode) = Machine /\
    RT t (fun s' => ((GoodO k s' /\ (muS k s' < muS k s)%nat) \/ GoodO (S k) s') /\
                    logOf s' = phase_log (pcm s) (RiscvMachine.getRegs (getMachine (mpbase s))) (outlog k))).
Proof.
  intros Hg. destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & -> & HD & Hpmp & Hhi & Hnpc & Hu & Hctx & Hpcc & Hlog & HA).
  unfold UT. eapply runsToNonDet.runsTo_weaken;
    [exact (good2_stepW Hled_img imgP (stat2_img E_pcode_ex) ksafeGWA_img curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc)|].
  intros t (Hm & HTV & HRT). split; [exact Hm|].
  unfold RT in *. eapply runsToNonDet.runsTo_weaken; [exact HRT|].
  intros s' (Hl & HN). rewrite Hlog in Hl.
  split; [|exact Hl].
  exact (auto_next k curp ctxs qs R m0 mc0 h0 t s' HD HA HTV Hl (nextwa_w _ _ _ _ _ _ HN)).
Qed.

Lemma outlog_ne k : outlog (S k) <> outlog k.
Proof.
  intros H. apply (f_equal (@List.length _)) in H. cbn [outlog] in H. unfold cons_out in H.
  rewrite (KHwOutCore.msgw_not_m1 (Z.of_nat (k mod 20))) in H by (pose proof (Nat.mod_upper_bound k 20 ltac:(lia)); lia).
  cbn [List.length] in H. lia.
Qed.

Lemma phase_log_nw (pc : word) regs lg :
  (Utility.reg_eqb pc (pcZ 0x3068) = false \/ Utility.reg_eqb (getReg regs 11) (ZToReg (-1)) = true) -> phase_log pc regs lg = lg.
Proof.
  intros [H|H]; unfold phase_log.
  - rewrite H. reflexivity.
  - destruct (Utility.reg_eqb pc (pcZ 0x3068)); [|reflexivity]. unfold cons_out. rewrite H. reflexivity.
Qed.

(** On s'arrête au pc 0x3068 avec un caractère reçu (état S5) : la sentinelle (état T5, a1 = -1) est franchie. *)
Theorem goodO_reach_D k d : forall s, GoodO k s -> (muS k s <= d)%nat ->
  runsTo XS s (fun s' => GoodO k s' /\ pcm s' = pcZ 0x3068 /\ getReg (RiscvMachine.getRegs (getMachine (mpbase s'))) 11 <> ZToReg (-1)).
Proof.
  induction d as [|d IH]; intros s Hg Hm.
  - exfalso. pose proof (mu_bounds k (RiscvMachine.getRegs (getMachine (mpbase s))) (pcm s)) as Hb. unfold muS in Hm. lia.
  - assert (Hstep : phase_log (pcm s) (RiscvMachine.getRegs (getMachine (mpbase s))) (outlog k) = outlog k ->
      runsTo XS s (fun s' => GoodO k s' /\ pcm s' = pcZ 0x3068 /\ getReg (RiscvMachine.getRegs (getMachine (mpbase s'))) 11 <> ZToReg (-1))).
    { intros Hp. refine (UT_XS s _ _ (goodO_step_log k s Hg) _). intros t (_ & Hrt).
      refine (RT_XS t _ _ Hrt _). intros u [ [ (Hu & Hlt) | Hu ] Hlu ].
      - exact (IH u Hu ltac:(lia)).
      - exfalso. rewrite Hp in Hlu.
        destruct Hu as (_ & _ & _ & _ & m0 & mc0 & h0 & -> & _ & _ & _ & _ & _ & _ & _ & Hl & _).
        unfold logOf in Hlu. cbn [mpbase getMachine] in Hlu. rewrite Hl in Hlu.
        exact (outlog_ne k Hlu). }
    destruct (Utility.reg_eqb (pcm s) (pcZ 0x3068)) eqn:E.
    + destruct (Utility.reg_eqb (getReg (RiscvMachine.getRegs (getMachine (mpbase s))) 11) (ZToReg (-1))) eqn:Ea.
      * apply Hstep. apply phase_log_nw. right. exact Ea.
      * apply runsToDone. refine (conj Hg (conj _ _)).
        -- change (Utility.reg_eqb _ _) with (Zmod.eqb (pcm s) (pcZ 0x3068)) in E. apply Zmod.eqb_eq in E. exact E.
        -- intros H. rewrite H in Ea. rewrite reg_eqb_refl32 in Ea. discriminate Ea.
    + apply Hstep. apply phase_log_nw. left. exact E.
Qed.

Theorem cons_recv_write k s : GoodO k s -> pcm s = pcZ 0x3068 -> getReg (RiscvMachine.getRegs (getMachine (mpbase s))) 11 <> ZToReg (-1) ->
  exists m2 mc2 h22, s = sP m2 mc2 (of_hw h22) User /\
    RiscvMachine.getLog m2 = outlog k /\
    getReg (RiscvMachine.getRegs m2) 11 = msgw (Z.of_nat (k mod 20)) /\
    UT s (TrapAt 0x3074 (fun r => CYieldRp r /\ getReg r 11 = ZToReg 268509196) (fun m x => UEnv cfgP1 m x h22)
            (outlog (S k)) h22).
Proof.
  intros Hg Hpc Hne.
  destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Es & HD & Hpmp & Hhi & Hnpc & Hu & Hctx & Hpcc & Hlog & HA).
  subst s. cbn [mpbase getMachine] in Hpc, Hne.
  assert (HD1 : getReg (RiscvMachine.getRegs m0) 11 = msgw (Z.of_nat (k mod 20)) /\ W2N curp = 1%nat).
  { destruct HA as [A|[A|[A|[A|[A|[A|[A|[A|[A|[A|A] ] ] ] ] ] ] ] ] ];
      first [ (exfalso; destruct A as (_ & Hp' & _); rewrite Hpc in Hp';
               apply (f_equal Zmod.unsigned) in Hp'; vm_compute in Hp'; discriminate Hp')
            | (exfalso; destruct A as (_ & _ & _ & Ha & _); exact (Hne Ha))
            | (destruct A as (Hc & _ & Hr & _); split; assumption) ]. }
  destruct HD1 as (Hr11 & _).
  assert (Hr1 : getReg (RiscvMachine.getRegs m0) 1 = pcZ 0x3030).
  { unfold USt3 in Hu. rewrite Hpc in Hu.
    destruct Hu as [Hu|[Hu|[Hu|[Hu|[Hu|[Hu|[Hu|[Hu|Hu] ] ] ] ] ] ] ];
      first [ exact (proj2 Hu)
            | (exfalso; apply (f_equal Zmod.unsigned) in Hu; vm_compute in Hu; discriminate Hu)
            | (exfalso; destruct Hu as (Hu & _); apply (f_equal Zmod.unsigned) in Hu; vm_compute in Hu; discriminate Hu) ]. }
  exists m0, mc0, h0. refine (conj eq_refl (conj Hlog (conj Hr11 _))).
  assert (Hok2 : @hw_ok 32 h0) by exact (dyn_hw_ok _ _ _ _ _ _ _ _ HD).
  assert (HE : UEnv (h_pmpcfg0 h0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) h0)
    by exact (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 (stat2_img E_pcode_ex) HD Hhi).
  assert (Hcfg : h_pmpcfg0 h0 = cfgP1).
  { destruct Hpcc as (_ & _ & H3). apply H3. rewrite Hpc. vm_compute. intro E. discriminate E. }
  rewrite Hcfg in HE.
  assert (Hv' : Utility.reg_eqb (msgw (Z.of_nat (k mod 20))) (ZToReg (-1)) = false).
  { pose proof (Nat.mod_upper_bound k 20 ltac:(lia)) as Hb. revert Hb. generalize (k mod 20)%nat as j. intros j Hj.
    do 20 (destruct j as [|j]; [vm_compute; reflexivity|]). exfalso; lia. }
  assert (Hr1' : getr (reduce m0) 1 = ZToReg 0x3030) by exact Hr1.
  assert (Hr11' : getr (reduce m0) 11 = msgw (Z.of_nat (k mod 20))) by exact Hr11.
  pose proof (cons_msg_out_b m0 h0 mc0 (msgw (Z.of_nat (k mod 20))) Hok2 HE Hpc Hnpc Hr1' Hr11' Hv') as Hout.
  rewrite Hlog in Hout.
  change (outlog (S k)) with (cons_out (msgw (Z.of_nat (k mod 20))) (outlog k)).
  unfold cons_out. rewrite Hv'. exact Hout.
Qed.

(** Depuis le reset : pour tout [k], toute exécution atteint la reprise du consommateur recevant [msgw (k mod 20)], avec le journal
    [outlog k], puis le trap de [sys_yield] avec [outlog (k+1)]. *)
Definition H_output_live : Prop :=
  forall (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32),
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall n s, St (Wd 0) regs KImageHex.img_mem xs_img2 nil h s -> runsTo XS s (GoodO n).

Theorem system_cons_write_all (HL : H_output_live) (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall k s, St (Wd 0) regs KImageHex.img_mem xs_img2 nil h s ->
  runsTo XS s (fun s' => exists m2 mc2 h22, s' = sP m2 mc2 (of_hw h22) User /\
    RiscvMachine.getPc m2 = pcZ 0x3068 /\
    RiscvMachine.getLog m2 = outlog k /\
    getReg (RiscvMachine.getRegs m2) 11 = msgw (Z.of_nat (k mod 20)) /\
    UT s' (TrapAt 0x3074 (fun r => CYieldRp r /\ getReg r 11 = ZToReg 268509196) (fun m x => UEnv cfgP1 m x h22)
             (outlog (S k)) h22)).
Proof.
  intros Hok Hregs k s Hs.
  eapply runsTo_trans; [exact (HL h regs Hok Hregs k s Hs)|].
  intros t Ht.
  pose proof (mu_bounds k (RiscvMachine.getRegs (getMachine (mpbase t))) (pcm t)) as Hb.
  eapply runsTo_weaken; [exact (goodO_reach_D k 12 t Ht ltac:(unfold muS; lia))|].
  intros u (Hu & Hpc & Hne).
  destruct (cons_recv_write k u Hu Hpc Hne) as (m2 & mc2 & h22 & Eu & Hl & Hr & HT).
  subst u. cbn [mpbase getMachine] in Hpc. exists m2, mc2, h22.
  exact (conj eq_refl (conj Hpc (conj Hl (conj Hr HT)))).
Qed.

Print Assumptions goodO_reach_D.
Print Assumptions cons_recv_write.
Print Assumptions system_cons_write_all.
