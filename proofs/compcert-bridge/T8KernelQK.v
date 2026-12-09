(** * T8 (relais) : le premier passage du producteur au consommateur, avec l'automate [KOut.Auto] et le journal vide

    [kernel_switch_first_user_qk] : [T8KernelQ.kernel_switch_first_user_q] avec, en plus, [GoodOW 0] sur les témoins du premier
    état utilisateur du consommateur (journal [outlog 0], [Auto 0] : disjonction B de l'automate) et [q1of = []].
    Preuve copiée de [kernel_switch_first_user_q] (le noyau est inchangé) avec [phaseSV] (qui exporte [TrapVal]) à la place de
    [good2_stepC] et [T8KernelActV.auto_next_k] à la frontière de la tranche (la tranche du producteur n'écrit rien : [k = 0]).
    Lemmes de lecture de l'automate sur les reprises du consommateur : [auto_B] (pc 0x3000), [auto_q1_3078] (pc 0x3078 : la file 1
    porte [msgw (k mod 20)]), [phase_log_nm] (a1 = -1 : [phase_log] neutre). *)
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
Require Import t8.T8KernelSp.
Require Import KTwoRun.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Require Import t8.T8KernelAct t8.T8KernelSpV t8.T8AutoNextW t8.T8KernelActV.

Lemma AbsRun_refl P cs : AbsRun P cs cs.
Proof. exists []. apply CRnil. Qed.

Lemma pcZ_inj a b : pcZ a = pcZ b -> 0 <= a < 2 ^ 32 -> 0 <= b < 2 ^ 32 -> a = b.
Proof.
  intros E Ha Hb. apply (f_equal Zmod.unsigned) in E. unfold pcZ in E.
  rewrite !unsigned_ZToReg32 in E by lia. exact E.
Qed.

(** Le consommateur à son démarrage (pc 0x3000) : [k = 0] et la file 1 est vide. *)
Lemma auto_B k curp ctxs qs m : KOut.Auto k curp ctxs qs m -> W2N curp = 1%nat -> RiscvMachine.getPc m = pcZ 0x3000 ->
  k = 0%nat /\ KOut.q1of qs = [].
Proof.
  intros HA Hw Hpc. unfold KOut.Auto in HA. cbv zeta in HA.
  destruct HA as [ H | [ H | [ H | [ H | [ H | [ H | [ H | [ H | [ H | [ H | H ] ] ] ] ] ] ] ] ] ];
    destruct H as (Hw' & Hpc' & H');
    first [ (exfalso; rewrite Hw in Hw'; discriminate Hw')
          | (exfalso; rewrite Hpc in Hpc'; pose proof (pcZ_inj _ _ Hpc' ltac:(lia) ltac:(lia)) as E; lia)
          | (destruct H' as (Hk & _ & Hq1 & _); exact (conj Hk Hq1)) ].
Qed.

(** Le consommateur reprend après [sys_yield] (pc 0x3078) : la file 1 porte [msgw (k mod 20)]. *)
Lemma auto_q1_3078 k curp ctxs qs m : KOut.Auto k curp ctxs qs m -> W2N curp = 1%nat -> RiscvMachine.getPc m = pcZ 0x3078 ->
  KOut.q1of qs = [msgw (Z.of_nat (k mod 20))].
Proof.
  intros HA Hw Hpc. unfold KOut.Auto in HA. cbv zeta in HA.
  destruct HA as [ H | [ H | [ H | [ H | [ H | [ H | [ H | [ H | [ H | [ H | H ] ] ] ] ] ] ] ] ] ];
    destruct H as (Hw' & Hpc' & H');
    first [ (exfalso; rewrite Hw in Hw'; discriminate Hw')
          | (exfalso; rewrite Hpc in Hpc'; pose proof (pcZ_inj _ _ Hpc' ltac:(lia) ltac:(lia)) as E; lia)
          | (destruct H' as (_ & Hq1 & _); exact Hq1) ].
Qed.

(** Avec a1 = -1 (reprise sans message), [phase_log] ne change pas le journal. *)
Lemma phase_log_nm pc regs lg : getReg regs 11 = ZToReg (-1) -> phase_log pc regs lg = lg.
Proof.
  intros H. unfold phase_log. destruct (Utility.reg_eqb pc (pcZ 0x3068)); [|reflexivity].
  unfold cons_out. rewrite H. rewrite reg_eqb_refl32. reflexivity.
Qed.

Theorem kernel_switch_first_user_qk (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  RiscvMachine.getLog mb = [] ->
  forall s0, StRet (boot_regs (RiscvMachine.getRegs mb) h) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    runsToNonDet.runsTo XS s0
      (fun s1 => exists curp1 ctxs1 qs1 R1 m1 mc1 h21,
         s1 = mkMPrivMachine (mkMetricRiscvMachine m1 mc1) (of_hw h21) User /\
         Dyn imgP curp1 ctxs1 qs1 R1 m1 mc1 h21 /\ PmpAny h21 /\ UHi (RiscvMachine.getMem m1) /\
         RiscvMachine.getNextPc m1 = Zmod.add (RiscvMachine.getPc m1) (bits.of_Z 32 4) /\
         USt3 (RiscvMachine.getPc m1) (getReg (RiscvMachine.getRegs m1) 1) (getReg (RiscvMachine.getRegs m1) 8) /\
         CtxAll (pr_npn imgP) ctxs1 /\ PmpPc (RiscvMachine.getPc m1) h21 /\
         AbsRun imgP (cs_of (Wd 0) ctxs_img qs_img) (cs_of curp1 ctxs1 qs1) /\
         W2N curp1 = 1%nat /\ RiscvMachine.getPc m1 = ZToReg 0x3000 /\ h_pmpcfg0 h21 = cfgP1 /\ DiffInv ctxs1 /\
         KOut.q1of qs1 = [] /\ GoodOW 0 curp1 ctxs1 qs1 m1).
Proof.
  intros Hok DB Hhi Hl s0 Hs0.
  assert (Hc : ZToReg 0x840 = ctx_of (pr_cbase imgP) (W2N (Wd 0))) by (vm_compute; reflexivity).
  destruct (KOut.boot_good2_w imgP mb h (Wd 0) ctxs_img qs_img KImageHex.R_img eq_refl eq_refl Hc Hok DB Hhi ctxs_img_all ctxs_img_cfg0 s0 Hs0)
    as (m & mc & h2 & Hs & HD & Hpa & Hhi2 & Hnpc & Hu & Hca & Hpp & Hpc & Hlg).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  rewrite Hs.
  pose proof (dyn_len imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 HD) as (Hlen & Hcurlt).
  assert (HA0 : KOut.Auto 0 (Wd 0) ctxs_img qs_img m).
  { left. refine (conj _ (conj Hpc (conj eq_refl (conj _ (conj _ (conj _ _)))))); vm_compute; reflexivity. }
  assert (Hlog0 : RiscvMachine.getLog m = KOut.outlog 0) by (rewrite Hlg, Hl; reflexivity).
  pose proof (phaseSV Hled_img imgP (stat2_img E_pcode_ex) ksafeGWS_img (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img qs_img
                KImageHex.R_img m mc h2 HD Hpa Hhi2 Hnpc Hu Hca Hpp (AbsRun_refl _ _)) as U1.
  refine (UT_XS _ _ _ U1 _).
  intros t1 (_ & HTV1 & _ & (m1x & mc1x & HTS1x & _) & HRT1).
  refine (RT_XS _ _ _ HRT1 _).
  intros s1 (HLG1 & _ & HNW1 & _ & _ & _).
  apply runsToNonDet.runsToDone.
  destruct HNW1 as (b_in1 & h1' & curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & HB1).
  pose proof HB1 as HB1c.
  destruct HB1c as (Ht1 & (Hs1 & HD1 & Hpa1 & Huh1 & Hnn1 & Hus1 & Hca1 & Hpp1 & Hab1) & Hcur1 & (Hlq1 & Hag1) & Htrap1 & Hpc1 & Hregs1).
  destruct (auto_next_k 0%nat (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 t1 s1 b_in1 h1' curp1 ctxs1 qs1 R1 m1 mc1 h21
              HD HA0 Hlog0 HTV1 HLG1 HB1) as (k1 & (Hlog1 & HA1) & Hk1).
  assert (Hk1e : k1 = 0%nat).
  { apply Hk1. apply KOut.phase_log_not.
    exact (auto_nowrite_pc _ _ _ _ _ HA0 ltac:(intro E; vm_compute in E; discriminate E)). }
  subst k1.
  assert (HL : (36 * W2N (Wd 0) + 35 <= Datatypes.length ctxs_img)%nat) by (rewrite Hlen; vm_compute; lia).
  exists curp1, ctxs1, qs1, R1, m1, mc1, h21.
  rewrite KOut.img_npn in Hlen, Hcurlt, Hcur1. cbn in Hlen.
  assert (Hlen72 : (Datatypes.length ctxs_img = 108)%nat) by exact Hlen.
  apply (ctxs_k_trap_of (W2N (Wd 0)) (getRegs b_in1) h1' ctxs_img ctxs1 (lenok _ 3 _ _ Hlen72 eq_refl Hcurlt) (trapstate_nomci _ _ _ HTS1x b_in1 h1' Ht1)) in Htrap1.
  assert (Hw0 : W2N (Wd 0) = 0%nat) by (vm_compute; reflexivity).
  assert (E1 : W2N curp1 = 1%nat) by (rewrite Hcur1, Hw0; reflexivity).
  assert (Hpq : W2N (Wd 0) <> W2N curp1 /\ (W2N curp1 < 2)%nat) by (rewrite Hw0, E1; split; lia).
  assert (Hle : forall regs hh, Datatypes.length (entry_ctxs (W2N (Wd 0)) regs hh ctxs_img) = Datatypes.length ctxs_img)
    by (intros; apply length_entry_ctxs; exact HL).
  assert (HDI : DiffInv ctxs1) by exact (diff_step (W2N (Wd 0)) _ _ ctxs_img ctxs1 Hcurlt Hlen Htrap1 diff_inv_img).
  destruct Htrap1 as (Htl & Htu & Htp).
  assert (Hn : nth (36 * W2N curp1 + 32) ctxs1 (bits.of_Z 32 0) = nth (36 * W2N curp1 + 32) ctxs_img (bits.of_Z 32 0)).
  { rewrite (Htu (36 * W2N curp1 + 32)%nat ltac:(rewrite Hle; lia) ltac:(rewrite mod36 by lia; discriminate) ltac:(lia)).
    exact (nth_entry_other (W2N (Wd 0)) (W2N curp1) 32 _ _ ctxs_img HL (proj1 Hpq) ltac:(lia)). }
  assert (Hm : ((36 * W2N curp1) mod 36 = 0)%nat) by (rewrite Nat.mul_comm; apply Nat.mod_mul; lia).
  assert (Hoth : forall regs hh, nth (36 * W2N curp1 + 0) (entry_ctxs (W2N (Wd 0)) regs hh ctxs_img) (bits.of_Z 32 0) = nth (36 * W2N curp1 + 0) ctxs_img (bits.of_Z 32 0))
    by (intros regs hh; exact (nth_entry_other (W2N (Wd 0)) (W2N curp1) 0 regs hh ctxs_img HL (proj1 Hpq) ltac:(lia))).
  rewrite Nat.add_0_r in Hoth.
  assert (Hn0 : nth (36 * W2N curp1) ctxs1 (bits.of_Z 32 0) = nth (36 * W2N curp1) ctxs_img (bits.of_Z 32 0)).
  { rewrite (Htu (36 * W2N curp1)%nat ltac:(rewrite Hle; lia) ltac:(rewrite Hm; discriminate) ltac:(lia)). exact (Hoth _ _). }
  assert (Hpc1' : RiscvMachine.getPc m1 = ZToReg 0x3000) by (rewrite Hpc1, Hn, E1; vm_compute; reflexivity).
  assert (Hcfg1 : h_pmpcfg0 h21 = cfgP1)
    by (rewrite (dyn_pmpcfg imgP curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1), Hn0, E1; vm_compute; reflexivity).
  destruct (auto_B 0%nat curp1 ctxs1 qs1 m1 HA1 E1 Hpc1') as (_ & Hq1).
  refine (conj Hs1 (conj HD1 (conj Hpa1 (conj Huh1 (conj Hnn1 (conj Hus1 (conj Hca1 (conj Hpp1 (conj Hab1 (conj E1 (conj Hpc1' (conj Hcfg1 (conj HDI (conj Hq1 (conj Hlog1 HA1))))))))))))))).
Qed.

Print Assumptions auto_B.
Print Assumptions auto_q1_3078.
Print Assumptions phase_log_nm.
Print Assumptions kernel_switch_first_user_qk.
