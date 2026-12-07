(** * T8 : le premier état utilisateur du consommateur a le premier octet du producteur dans la file 0 et la file 1 vide (relais N=3) *)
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
Local Open Scope Z_scope.
Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Require Import KTwoRun.
Require Import t8.T8KernelSp.

(** Deux etats [HW] de meme [of_hw] ont meme bit d interruption dans [mcause]. *)

Lemma bitSlice_bit (a s e k : Z) : 0 <= s -> 0 <= k -> s <= e -> Z.testbit (bitSlice a s e) k = andb (k <? e - s) (Z.testbit a (s + k)).
Proof.
  intros. unfold bitSlice. rewrite Z.land_spec, Z.shiftr_spec, Z.lnot_spec, Z.shiftl_spec by lia.
  rewrite (Z.add_comm k s).
  destruct (Z.ltb_spec k (e - s)) as [Hk | Hk].
  - assert (Hf : Z.testbit (-1) (k - (e - s)) = false) by (apply Z.testbit_neg_r; lia). rewrite Hf. cbn. rewrite Bool.andb_true_r. reflexivity.
  - assert (Ht : Z.testbit (-1) (k - (e - s)) = true) by (apply Z.bits_m1; lia). rewrite Ht. cbn. rewrite Bool.andb_false_r. reflexivity.
Qed.

Lemma is_irq_of_hw (h h' : HW) : of_hw h = of_hw h' -> is_irq (ZToReg (h_mcause h)) = is_irq (ZToReg (h_mcause h')).
Proof.
  intros E. pose proof (f_equal r_mci E) as E1. pose proof (f_equal r_mcc E) as E2. cbn [of_hw r_mci r_mcc] in E1, E2.
  assert (Hm : h_mcause h mod 2 ^ 32 = h_mcause h' mod 2 ^ 32).
  { set (a := h_mcause h) in *. set (b := h_mcause h') in *. clearbody a b.
    apply Z.bits_inj'. intros n Hn. destruct (Z.ltb_spec n 32) as [Hl | Hl]; [rewrite !Z.mod_pow2_bits_low by lia | rewrite !Z.mod_pow2_bits_high by lia; reflexivity].
    destruct (Z.eq_dec n 31) as [-> | Hne].
    - pose proof (f_equal (fun z => Z.testbit z 0) E1) as T. cbn beta in T.
      rewrite !bitSlice_bit in T by lia. cbn in T. exact T.
    - pose proof (f_equal (fun z => Z.testbit z n) E2) as T. cbn beta in T.
      rewrite !bitSlice_bit in T by lia.
      cbn in T. assert (Hlt : (n <? 31) = true) by (apply Z.ltb_lt; lia). rewrite Hlt in T. cbn in T. exact T. }
  unfold is_irq. change (ZToReg (h_mcause h)) with (@Zmod.of_Z (2 ^ 32) (h_mcause h)). change (ZToReg (h_mcause h')) with (@Zmod.of_Z (2 ^ 32) (h_mcause h')). rewrite !Zmod.unsigned_of_Z, Hm. reflexivity.
Qed.

(** Les actions canoniques de la phase du producteur au pc 0x2000 : le sauvegarde de a1, puis l envoi sur l endpoint 0. *)
Lemma canon0 r8 r11 :
  canon_acts 0%nat (pcZ 0x2000) r8 r11 2%nat =
  [AbsKernel.Act 0%nat (AbsKernel.Compute (fun _ => msgw 0)); AbsKernel.Act 0%nat (AbsKernel.Send 0%nat)].
Proof. vm_compute. reflexivity. Qed.

(** [kernel_switch_first_user] avec, en plus, le contenu de la file 0 au premier état utilisateur du consommateur : [[msgw 0]]
    (le premier [sys_send] du producteur y a enfilé l octet [msg[0]]). *)
Theorem kernel_switch_first_user_q (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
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
         KOut.q0of qs1 = [msgw 0] /\ KOut.q1of qs1 = []).
Proof.
  intros Hok DB Hhi s0 Hs0.
  assert (Hc : ZToReg 0x840 = ctx_of (pr_cbase imgP) (W2N (Wd 0))) by (vm_compute; reflexivity).
  destruct (KOut.boot_good2_w imgP mb h (Wd 0) ctxs_img qs_img KImageHex.R_img eq_refl eq_refl Hc Hok DB Hhi ctxs_img_all ctxs_img_cfg0 s0 Hs0)
    as (m & mc & h2 & Hs & HD & Hpa & Hhi2 & Hnpc & Hu & Hca & Hpp & Hpc & _).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  rewrite Hs.
  pose proof (dyn_len imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 HD) as (Hlen & Hcurlt).
  pose proof (good2_stepC Hled_img imgP (stat2_img E_pcode_ex) ksafeGWA_img (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2
                HD Hpa Hhi2 Hnpc Hu Hca Hpp (or_introl Hpc)) as U1.
  refine (UT_XS _ _ _ U1 _).
  intros t1 (_ & HRT1).
  refine (RT_XS _ _ _ HRT1 _).
  intros s1 (_ & HNW1 & b_in & h' & Ht & Hacts).
  apply runsToNonDet.runsToDone.
  destruct HNW1 as (b_in1 & h1' & curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & Ht1 & (Hs1 & HD1 & Hpa1 & Huh1 & Hnn1 & Hus1 & Hca1 & Hpp1 & Hab1)
                    & Hcur1 & (Hlq1 & Hag1) & Htrap1 & Hpc1 & Hsv & Hcr).
  assert (Hb : b_in = b_in1) by exact (f_equal mpbase (eq_trans (eq_sym Ht) Ht1)).
  subst b_in1.
  assert (HL : (36 * W2N (Wd 0) + 35 <= Datatypes.length ctxs_img)%nat) by (rewrite Hlen; vm_compute; lia).
  assert (Hacts0 : phase_acts (W2N (Wd 0)) (getRegs b_in) h' ctxs_img (pr_nen imgP) =
                   [AbsKernel.Act 0%nat (AbsKernel.Compute (fun _ => msgw 0)); AbsKernel.Act 0%nat (AbsKernel.Send 0%nat)])
    by (rewrite Hacts, Hpc; exact (canon0 _ _)).
  assert (Hirq' : irq_of (entry_ctxs (W2N (Wd 0)) (getRegs b_in) h' ctxs_img) (W2N (Wd 0)) = false).
  { unfold phase_acts in Hacts0. injection Hacts0 as _ Hd.
    destruct (irq_of (entry_ctxs (W2N (Wd 0)) (getRegs b_in) h' ctxs_img) (W2N (Wd 0))) eqn:Ei; [ | reflexivity ].
    unfold decode_k in Hd. rewrite Ei in Hd. discriminate Hd. }
  assert (Hni : is_irq (ZToReg (h_mcause h')) = false)
    by (rewrite <- (irq_of_entry_val (W2N (Wd 0)) (getRegs b_in) h' ctxs_img HL); exact Hirq').
  assert (Hhw : of_hw h1' = of_hw h') by exact (f_equal mpcsrs (eq_trans (eq_sym Ht1) Ht)).
  assert (Hni1 : is_irq (ZToReg (h_mcause h1')) = false) by (rewrite (is_irq_of_hw h1' h' Hhw); exact Hni).
  assert (Hirq1 : irq_of (entry_ctxs (W2N (Wd 0)) (getRegs b_in) h1' ctxs_img) (W2N (Wd 0)) = false)
    by (rewrite (irq_of_entry_val (W2N (Wd 0)) (getRegs b_in) h1' ctxs_img HL); exact Hni1).
  apply (ctxs_k_sync _ _ _ Hirq1) in Htrap1.
  pose proof (phase_acts_C (W2N (Wd 0)) (getRegs b_in) h1' ctxs_img (pr_nen imgP) HL Hni1) as C1.
  pose proof (phase_acts_C (W2N (Wd 0)) (getRegs b_in) h' ctxs_img (pr_nen imgP) HL Hni) as C2.
  assert (Hp1 : phase_acts (W2N (Wd 0)) (getRegs b_in) h1' ctxs_img (pr_nen imgP) =
                [AbsKernel.Act 0%nat (AbsKernel.Compute (fun _ => msgw 0)); AbsKernel.Act 0%nat (AbsKernel.Send 0%nat)]).
  { rewrite C1, <- C2, Hacts, Hpc. exact (canon0 _ _). }
  unfold phase_acts in Hp1.
  injection Hp1 as Ha Hb2.
  pose proof (f_equal (fun f => f (bits.of_Z 32 0)) Ha) as Hg11. cbv beta in Hg11.
  pose proof (nth_entry_saved (W2N (Wd 0)) (getRegs b_in) h1' ctxs_img 11 HL In_save_regs_11) as Hnth.
  assert (Hn11 : nth 11 (entry_ctxs (W2N (Wd 0)) (getRegs b_in) h1' ctxs_img) (bits.of_Z 32 0) = msgw 0) by exact (eq_trans Hnth Hg11).
  assert (Hb3 : decode_k (entry_ctxs (W2N (Wd 0)) (getRegs b_in) h1' ctxs_img) (W2N (Wd 0)) (pr_nen imgP) = AbsKernel.Act 0%nat (AbsKernel.Send 0%nat)) by exact Hb2.
  rewrite Hb3 in Hag1.
  pose proof (KOut.agree_send ctxs1 (entry_ctxs (W2N (Wd 0)) (getRegs b_in) h1' ctxs_img) qs1 qs_img Hag1
                ltac:(vm_compute; reflexivity)) as (Hq0 & Hq1 & _).
  assert (Hq1' : KOut.q1of qs1 = []) by (rewrite Hq1; vm_compute; reflexivity).
  assert (Hq0' : KOut.q0of qs1 = [msgw 0]) by (rewrite Hq0; f_equal; exact Hn11).
  exists curp1, ctxs1, qs1, R1, m1, mc1, h21.
  rewrite KOut.img_npn in Hlen, Hcurlt, Hcur1. cbn in Hlen.
  assert (Hlen72 : (Datatypes.length ctxs_img = 108)%nat) by exact Hlen.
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
  refine (conj Hs1 (conj HD1 (conj Hpa1 (conj Huh1 (conj Hnn1 (conj Hus1 (conj Hca1 (conj Hpp1 (conj Hab1 (conj E1 (conj _ (conj _ (conj HDI (conj Hq0' Hq1')))))))))))))).
  - rewrite Hpc1, Hn, E1. vm_compute. reflexivity.
  - rewrite (dyn_pmpcfg imgP curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1), Hn0, E1. vm_compute. reflexivity.
Qed.

Print Assumptions kernel_switch_first_user_q.
