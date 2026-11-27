(** * T8 : le premier [ecall] de [sys_send] du producteur, côté file du noyau

    [first_regs] : à l'[ecall] du premier [sys_send] (état [fold_left redS prod16 (reduce m)]), [a7 = 1], [a0 = 0] et
    [a1 = wk 0], le premier octet de [msg] lu dans la mémoire du démarrage ([start_msg]).  [ecall_first_resume_log] :
    [ecall_first_resume_regs] avec [ecall_exec_act_img] : à la reprise qui suit, le journal des octets entrés dans la file 0 du
    noyau est [[wk 0]] ([PRSL]) ; le premier [sys_send] ajoute une entrée. *)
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
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8LinkSegProd2 t8.T8LinkSegProd3 t8.T8LinkStart3 t8.T8LinkSegCons.
Require Import t8.T8StepsRed.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.


Require Import t8.T8LinkCrt0 t8.T8LinkSegMain5 t8.T8LinkSegModes t8.T8LinkSegModesC t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8LinkPriv6 t8.T8LinkPriv10 t8.T8LinkPriv11 t8.T8TrapEntry t8.T8EcallStep t8.T8KernelSpT t8.T8TrapUniq t8.T8ExecOutCongr t8.T8EcallFirstProd t8.T8EcallFirstProdBootEnv t8.T8EcallFirstProdFinal t8.T8ExtConf t8.T8End t8.T8RunsToDet t8.T8EndT t8.T8ResumeFacts t8.T8EcallFirstContract.


Require Import t8.T8ProdQueue t8.T8RoundConB t8.T8RoundConA t8.T8MsgQueue t8.T8KernelAct t8.T8EcallFirstRegs t8.T8StepsRed
  t8.T8LinkLoop1 t8.T8RoundSim t8.T8LinkLoopEq t8.T8LinkSegMain9 t8.T8LinkSegMain10 t8.T8LinkStart3 t8.T8LinkSegMain6 t8.T8Link t8.T8Prod t8.T8Producer.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memory.
Local Notation word := (bits 32).
Set Default Timeout 300.
Local Open Scope Z_scope.

Lemma fredS_fredR (l : list InstructionI) (s : st) :
  Forall (fun i => match i with Jalr _ _ _ | Beq _ _ _ => False | _ => True end) l ->
  fold_left (fun s i => redS i s) l s = fredR l s.
Proof.
  revert s. induction l as [|i l IH]; intros s H; [reflexivity|].
  inversion H as [|? ? Hi Hl]; subst. cbn [fold_left fredR]. unfold fredR in IH.
  rewrite (redR_redS i s Hi). exact (IH _ Hl).
Qed.

Lemma sw_rdb (s : st) (ra rb imm : Z) (w : W) :
  (forall j, 0 <= j < 4 -> Zmod.unsigned w <> (Zmod.unsigned (Utility.add (getr s ra) (ZToReg imm)) + j) mod 4294967296) ->
  rdb (swst s ra rb imm) w = rdb s w.
Proof. intros H. unfold swst. rewrite rdb_adv. exact (rdb_storew_out _ _ _ _ H). Qed.

Lemma stack_out (w : W) (imm j : Z) : 8352 <= Zmod.unsigned w < 8373 -> 0 <= imm <= 8 -> 0 <= j < 4 ->
  Zmod.unsigned w <> (Zmod.unsigned (Utility.add (ZToReg 0x5ff0 : W) (ZToReg imm)) + j) mod 4294967296.
Proof.
  intros Hw Himm Hj. rewrite zadd_zreg, unsigned_zreg.
  assert (E1 : (0x5ff0 + imm) mod 4294967296 = 0x5ff0 + imm) by (apply Z.mod_small; lia).
  rewrite E1.
  assert (E2 : (0x5ff0 + imm + j) mod 4294967296 = 0x5ff0 + imm + j) by (apply Z.mod_small; lia).
  rewrite E2. lia.
Qed.

Lemma first5 (u : st) : pc u = ZToReg 0x2000 ->
  let s5 := fredR [Auipc 2 16384; Addi 2 2 0; Jal 1 16; Addi 30 2 0; Addi 2 2 (-16)] u in
  getr s5 2 = ZToReg 0x5ff0 /\ pc s5 = ZToReg 0x2020 /\ forall a, rdb s5 a = rdb u a.
Proof.
  intros Hpc. cbn zeta. refine (conj _ (conj _ _)).
  - cbn [fredR fold_left redR redS red jalst].
    cbn [getr setr adv pc regs Z.eqb Pos.eqb].
    unfold jalst. cbn [getr setr adv pc regs Z.eqb Pos.eqb].
    rewrite Hpc. repeat rewrite zadd_zreg. f_equal.
  - cbn [fredR fold_left redR redS red jalst].
    cbn [getr setr adv pc regs Z.eqb Pos.eqb].
    unfold jalst. cbn [getr setr adv pc regs Z.eqb Pos.eqb].
    rewrite Hpc. repeat rewrite zadd_zreg. f_equal.
  - intros a. cbn [fredR fold_left redR redS red]. unfold jalst.
    repeat first [ rewrite rdb_adv | rewrite rdb_mkst | rewrite rdb_setr by lia ].
    reflexivity.
Qed.

Lemma first8 (u : st) : pc u = ZToReg 0x2000 ->
  let s8 := fredR [Auipc 2 16384; Addi 2 2 0; Jal 1 16; Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4; Sw 2 8 8] u in
  pc s8 = ZToReg 0x202c /\ forall w, 8352 <= Zmod.unsigned w < 8373 -> rdb s8 w = rdb u w.
Proof.
  intros Hpc. cbn zeta.
  destruct (first5 u Hpc) as (H2 & Hp5 & Hr5).
  set (s5 := fredR [Auipc 2 16384; Addi 2 2 0; Jal 1 16; Addi 30 2 0; Addi 2 2 (-16)] u) in *.
  replace [Auipc 2 16384; Addi 2 2 0; Jal 1 16; Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4; Sw 2 8 8]
    with (([Auipc 2 16384; Addi 2 2 0; Jal 1 16; Addi 30 2 0; Addi 2 2 (-16)] ++ [Sw 2 30 0; Sw 2 1 4; Sw 2 8 8])%list) by reflexivity.
  rewrite fredR_app. fold s5.
  cbn [fredR fold_left].
  assert (Rsw : forall ra rb imm s, redR (Sw ra rb imm) s = swst s ra rb imm) by reflexivity.
  rewrite !Rsw.
  set (s6 := swst s5 2 30 0).
  set (s7 := swst s6 2 1 4).
  assert (G6 : getr s6 2 = ZToReg 0x5ff0) by (unfold s6; rewrite swst_getr by lia; exact H2).
  assert (G7 : getr s7 2 = ZToReg 0x5ff0) by (unfold s7; rewrite swst_getr by lia; exact G6).
  assert (Pc : forall t ra rb imm, pc (swst t ra rb imm) = Utility.add (pc t) (ZToReg 4)) by (intros; unfold swst; rewrite pc_adv, pc_storew; reflexivity).
  refine (conj _ _).
  - rewrite !Pc. unfold s7, s6. rewrite !Pc. rewrite Hp5. repeat rewrite zadd_zreg. f_equal.
  - intros w Hw.
    rewrite sw_rdb.
    + unfold s7, s6. rewrite sw_rdb.
      * rewrite sw_rdb.
        { exact (Hr5 w). }
        { intros j Hj. rewrite H2. exact (stack_out w 0 j Hw ltac:(lia) Hj). }
      * intros j Hj. unfold s6. rewrite swst_getr by lia. rewrite H2. exact (stack_out w 4 j Hw ltac:(lia) Hj).
    + intros j Hj. rewrite G7. exact (stack_out w 8 j Hw ltac:(lia) Hj).
Qed.

Lemma second8 (x : st) (b0 : Z) : pc x = ZToReg 0x202c -> rdb x (ZToReg 8352) = b0 -> 0 <= b0 < 256 ->
  let r := fredR [Addi 8 0 0; Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Decode.Add 13 11 8; Lbu 11 13 0; Jal 1 44; Addi 17 0 1] x in
  getr r 17 = ZToReg 1 /\ getr r 10 = ZToReg 0 /\ getr r 11 = ZToReg b0.
Proof.
  intros Hpc Hb Hr. cbn zeta.
  replace [Addi 8 0 0; Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Decode.Add 13 11 8; Lbu 11 13 0; Jal 1 44; Addi 17 0 1]
    with (([Addi 8 0 0; Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Decode.Add 13 11 8] ++ [Lbu 11 13 0] ++ [Jal 1 44] ++ [Addi 17 0 1])%list) by reflexivity.
  rewrite !fredR_app.
  assert (F1 : forall i y, fredR [i] y = redR i y) by reflexivity.
  rewrite !F1.
  set (s5 := fredR [Addi 8 0 0; Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Decode.Add 13 11 8] x).
  assert (H13 : getr s5 13 = ZToReg 8352).
  { subst s5. cbn [fredR fold_left redR redS red].
    cbn [getr setr adv pc regs Z.eqb Pos.eqb].
    rewrite Hpc. repeat rewrite zadd_zreg. f_equal. }
  assert (Hrd : forall a, rdb s5 a = rdb x a).
  { intros a. subst s5. cbn [fredR fold_left redR redS red].
    repeat first [ rewrite rdb_adv | rewrite rdb_mkst | rewrite rdb_setr by lia ]. reflexivity. }
  assert (H10 : getr s5 10 = ZToReg 0).
  { subst s5. cbn [fredR fold_left redR redS red]. cbn [getr setr adv pc regs Z.eqb Pos.eqb]. try rewrite getr_zero. repeat rewrite zadd_zreg. reflexivity. }
  assert (L11 : getr (redR (Lbu 11 13 0) s5) 11 = ZToReg b0).
  { cbn [redR redS red]. unfold lbst.
    rewrite (gs_same _ 11 _ ltac:(lia)).
    rewrite H13, Hrd. rewrite add_zero_r. rewrite Hb.
    exact (u8_zreg _ Hr). }
  assert (L10 : getr (redR (Lbu 11 13 0) s5) 10 = ZToReg 0).
  { rewrite (getr_redR_frame (Lbu 11 13 0) _ 10 ltac:(lia) ltac:(cbn; lia)). exact H10. }
  refine (conj _ (conj _ _)).
  - cbn [redR redS red]. rewrite (gs_same _ 17 _ ltac:(lia)). try rewrite getr_zero. repeat rewrite zadd_zreg. reflexivity.
  - rewrite (getr_redR_frame (Addi 17 0 1) _ 10 ltac:(lia) ltac:(cbn; lia)).
    rewrite (getr_redR_frame (Jal 1 44) _ 10 ltac:(lia) ltac:(cbn; lia)). exact L10.
  - rewrite (getr_redR_frame (Addi 17 0 1) _ 11 ltac:(lia) ltac:(cbn; lia)).
    rewrite (getr_redR_frame (Jal 1 44) _ 11 ltac:(lia) ltac:(cbn; lia)). exact L11.
Qed.

Lemma first_regs (u : st) :
  pc u = ZToReg 0x2000 ->
  (forall o, 0 <= o < 21 -> rdb u (ZToReg (8352 + o)) = nth (Z.to_nat o) T8Producer.bytes_msg 0) ->
  getr (fold_left (fun s i => redS i s) prod16 u) 17 = ZToReg 1 /\
  getr (fold_left (fun s i => redS i s) prod16 u) 10 = ZToReg 0 /\
  getr (fold_left (fun s i => redS i s) prod16 u) 11 = wk 0.
Proof.
  intros Hpc Hb.
  replace prod16 with (([Auipc 2 16384; Addi 2 2 0; Jal 1 16; Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4; Sw 2 8 8] ++
     [Addi 8 0 0; Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Decode.Add 13 11 8; Lbu 11 13 0; Jal 1 44; Addi 17 0 1])%list) by reflexivity.
  rewrite !fredS_fredR by (repeat constructor). rewrite !fredR_app.
  destruct (first8 u Hpc) as (Hp8 & Hr8). cbn zeta in Hp8, Hr8.
  set (s8 := fredR [Auipc 2 16384; Addi 2 2 0; Jal 1 16; Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0; Sw 2 1 4; Sw 2 8 8] u) in *.
  assert (Hb0 : rdb s8 (ZToReg 8352) = nth 0 T8Producer.bytes_msg 0).
  { rewrite Hr8.
    - exact (Hb 0 ltac:(lia)).
    - rewrite unsigned_zreg. rewrite Z.mod_small by lia. lia. }
  assert (Hlt : 0 <= nth 0 T8Producer.bytes_msg 0 < 256) by (vm_compute; split; congruence).
  destruct (second8 s8 _ Hp8 Hb0 Hlt) as (A & B & C).
  refine (conj A (conj B _)). rewrite C. unfold wk.
  assert (Ek : Int.unsigned (T8Prod.kb 0) = nth 0 T8Producer.bytes_msg 0) by (vm_compute; reflexivity).
  rewrite Ek. reflexivity.
Qed.

Theorem ecall_first_resume_log (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    exists s' mu mcu t,
      DetSteps XS 16 (G0 m mc h2) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) /\
      TrapState h2 (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) t /\
      EcallLink s' mu /\ RiscvMachine.getPc mu = ZToReg 0x2074 /\
      getr s' 8 = ZToReg 0 /\ getr s' 1 = ZToReg 0x2048 /\
      s' = fold_left (fun s i => redS i s) prod16 (reduce m) /\
      UEnv (h_pmpcfg0 h2) (RiscvMachine.getMem m) (RiscvMachine.getXAddrs m) h2 /\ RiscvMachine.getPc m = pcZ 0x2000 /\ h_pmpcfg0 h2 = cfgP0 /\
      runsToNonDet.runsTo XS t
        (fun s2 => (exists curp2 ctxs2 qs2 R2 m2 mc2 h22,
             s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
             Dyn imgP curp2 ctxs2 qs2 R2 m2 mc2 h22 /\
             RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4) /\
             UEnv (h_pmpcfg0 h22) (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) h22 /\
             (forall x, DomU x -> map.get (RiscvMachine.getMem m2) x <> None) /\
             EcallLink (reduce m2) m2 /\
             pc (reduce m2) = ZToReg 0x2078 /\ getr (reduce m2) 8 = ZToReg 0 /\ getr (reduce m2) 1 = ZToReg 0x2048 /\
             PmpAny h22 /\ UHi (RiscvMachine.getMem m2) /\
             USt3 (RiscvMachine.getPc m2) (getReg (RiscvMachine.getRegs m2) 1) (getReg (RiscvMachine.getRegs m2) 8) /\
             CtxAll (pr_npn imgP) ctxs2 /\ PmpPc (RiscvMachine.getPc m2) h22 /\
             AbsRun imgP (cs_of (Wd 0) ctxs_img qs_img) (cs_of curp2 ctxs2 qs2) /\ W2N curp2 = 0%nat /\ DiffInv ctxs2 /\
             forall (addr : compcert.common.Values.block -> Z -> Z) (mm : compcert.common.Memory.Mem.mem),
               Confined (fun a => OwnSt (h_pmpcfg0 h2) a \/ CodeReg a) addr mm ->
               ecall_contract_at addr mm s' (getReg (RiscvMachine.getRegs m2) 11) (reduce m2)) /\
             exists q0, PRSL (cs_of (Wd 0) ctxs_img qs_img) [wk 0] 0 q0 s2).
Proof.
  intros Hok DB Hhi s0 Hs0.
  assert (Hc : ZToReg 0x840 = ctx_of (pr_cbase imgP) (W2N (Wd 0))) by (vm_compute; reflexivity).
  destruct (KOut.boot_good2_w imgP mb h (Wd 0) ctxs_img qs_img KImageHex.R_img eq_refl eq_refl Hc Hok DB Hhi ctxs_img_all ctxs_img_cfg0 s0 Hs0)
    as (m & mc & h2 & Hs & HD & Hpa & Hhi2 & Hnpc & Hu & Hca & Hpp & Hpc & _).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  pose proof (dyn_len imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 HD) as (_ & Hlt).
  assert (HUT := ecall_exec_act_img
                   (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 HD Hpa Hhi2 Hnpc Hu Hca Hpp
                   ltac:(exists []; apply CRnil)
                   (diff_inv_hdiff _ (Wd 0) ctxs_img eq_refl ltac:(first [lia | (vm_compute; lia)]) diff_inv_img)).
  assert (Hcfg : h_pmpcfg0 h2 = cfgP0).
  { apply (proj1 (proj2 Hpp)). rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
  pose proof (UEnv_of_Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 (stat2_img E_pcode_ex) HD Hhi2) as HE.
  destruct (ecall1_link_core_regs m (h_pmpcfg0 h2) h2 mc _ (dyn_hw_ok _ _ _ _ _ _ _ _ HD) HE Hcfg Hpc Hnpc HUT (fun v H => proj1 H))
    as (s' & mu & mcu & t & DS & Qt & TS & Rmu & Hz & Hpcmu & Hps & H8s & H1s & Eqs).
  destruct Qt as (_ & me & mce & pcE & TSe & Hpe & Hsite & Hal0 & Hrun).
  destruct (trapstate_same h2 _ _ t TS TSe) as (Er & Em & Ex & El & Epc).
  cbn in Er, Em, Ex, El, Epc.
  assert (Hale : Zmod.unsigned (RiscvMachine.getPc me) mod 4 = 0).
  { rewrite Hpe. unfold pcZ.
    destruct Hsite as [ (E & _) | [ (E & _) | [ (E & _) | [ (E & _) | ([E | E] & _) ] ] ] ]; subst pcE;
      rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia); reflexivity. }
  assert (Halu : Zmod.unsigned (RiscvMachine.getPc mu) mod 4 = 0).
  { rewrite Hpcmu. unfold pcZ. rewrite unsigned_ZToReg32 by lia. reflexivity. }
  assert (Hpeq : RiscvMachine.getPc mu = RiscvMachine.getPc me).
  { apply Zmod.unsigned_inj. exact (eq_trans (eq_sym (land_m4 _ Halu)) (eq_trans Epc (land_m4 _ Hale))). }
  exists s', mu, mcu, t.
  assert (Hl : EcallLink s' mu) by (split; [exists (Utility.add (pc s') (ZToReg 4)); exact Rmu | exact Hz]).
  refine (conj DS (conj TS (conj Hl (conj Hpcmu (conj H8s (conj H1s (conj Eqs (conj HE (conj Hpc (conj Hcfg _)))))))))).
  assert (Hrun' : runsToNonDet.runsTo XS t
        (fun s2 => (exists c1, ExecOut imgP (h_pmpcfg0 h2) (W2N (Wd 0)) qs_img mu s2 c1) /\
                   NextRoundA imgP (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img qs_img (RiscvMachine.getRegs me) s2)).
  { eapply runsToNonDet.runsTo_weaken; [exact Hrun|].
    intros s2 ((c1 & Hex) & HNR). refine (conj _ HNR). exists c1.
    exact (ExecOut_congr imgP (h_pmpcfg0 h2) (W2N (Wd 0)) qs_img me mu s2 c1 (eq_sym Er) (eq_sym Em) (eq_sym Hpeq) Hex). }
  eapply runsToNonDet.runsTo_weaken; [exact Hrun'|].
  intros s2 (Hex & HN).
  destruct HN as (curp2 & ctxs2 & qs2 & R2 & m2r & mc2r & h22r & Es & HD2 & Hpa2 & Huh2 & Hnpc2 & Hus2 & Hca2 & Hpp2 & Hab2 & Hw2 & HDI2 & Hmsg).
  destruct Hex as (c1 & m2 & mc2 & h22 & Hs2 & Hr & Hsp & Hpc2 & Hmem & Hcode & Hdisj & Hdom & Hw).
  assert (Em2 : m2 = m2r) by (rewrite Hs2 in Es; exact (f_equal (fun x => getMachine (mpbase x)) Es)).
  subst m2r.
  assert (Hdom2r : forall x, DomU x -> map.get (RiscvMachine.getMem m2) x <> None) by (intros x Hx; exact (proj2 (Hdom x Hx))).
  assert (HE2 : UEnv (h_pmpcfg0 h22r) (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) h22r)
    by exact (UEnv_of_Dyn imgP curp2 ctxs2 qs2 R2 m2 mc2r h22r (stat2_img E_pcode_ex) HD2 Huh2).
  assert (Hdom2 : forall a, DomU a -> exists y, map.get (RiscvMachine.getMem m2) a = Some y).
  { intros a Ha. destruct (map.get (RiscvMachine.getMem m2) a) as [y|] eqn:E; [exists y; reflexivity|].
    exfalso. exact (Hdom2r a Ha E). }
  destruct (reduce_Rm (MP := KCompile.mem32) (Regs := KCompile.localsL32) DomU m2 Hdom2) as (R2' & Z2).
  assert (Hl2 : EcallLink (reduce m2) m2) by (split; [exists (RiscvMachine.getNextPc m2); exact R2' | exact Z2]).
  assert (Hcon : forall (addr : compcert.common.Values.block -> Z -> Z) (mm : compcert.common.Memory.Mem.mem),
            Confined (fun a => OwnSt (h_pmpcfg0 h2) a \/ CodeReg a) addr mm ->
            ecall_contract_at addr mm s' (getReg (RiscvMachine.getRegs m2) 11) (reduce m2)).
  { intros addr mm Cf.
    refine (ecall_contract_at_of_conf _ addr mm s' _ (reduce m2) Cf _).
    destruct Hl as ((n & L1) & L2). destruct Hl2 as ((n' & L3) & L4).
    apply (ecall_contract_conf_nxt _ _ s' n _ (reduce m2) n').
    exact (ecall_contract_conf_exec imgP (proj1 (proj2 (stat2_img E_pcode_ex))) (ltac:(vm_compute; discriminate) : 0x4000 <= pr_lo imgP)
             mu m2 (h_pmpcfg0 h2) c1 Hr Hsp Hpc2 Hmem Hcode Hdisj addr _ _ L1 L3 (Rz_nxt _ n L2) (Rz_nxt _ n' L4)). }
  assert (Hce : Confined (fun a => OwnSt (h_pmpcfg0 h2) a \/ CodeReg a) (fun _ _ => 0) compcert.common.Memory.Mem.empty).
  { intros blk o n Hld. exfalso. apply compcert.common.Memory.Mem.load_valid_access in Hld.
    destruct Hld as (Hp & _). specialize (Hp o ltac:(cbn; lia)).
    exact (compcert.common.Memory.Mem.perm_empty blk o compcert.common.Memtype.Cur _ Hp). }
  destruct (Hcon _ _ Hce) as (Hr0 & _ & Hp0 & _).
  assert (HPRSL : exists q0, PRSL (cs_of (Wd 0) ctxs_img qs_img) [wk 0] 0 q0 s2).
  { assert (Hw0 : W2N (Wd 0) = 0%nat) by (vm_compute; reflexivity).
    assert (Hl36 : (36 * 0 + 35 <= Datatypes.length ctxs_img)%nat) by (apply Nat.leb_le; vm_compute; reflexivity).
    assert (Hpcred : pc (reduce m) = ZToReg 0x2000) by exact Hpc.
    pose proof (start_msg m (h_pmpcfg0 h2) (RiscvMachine.getXAddrs m) h2 HE) as Hbytes.
    destruct (first_regs (reduce m) Hpcred Hbytes) as (F17 & F10 & F11).
    rewrite <- Eqs in F17, F10, F11.
    destruct Hl as ((n0 & L1) & L2).
    assert (R17 : getReg (RiscvMachine.getRegs me) 17 = ZToReg 1).
    { exact (eq_trans (ltac:(f_equal; exact (eq_sym Er)) : getReg (RiscvMachine.getRegs me) 17 = getReg (RiscvMachine.getRegs mu) 17) (eq_trans (eq_sym (proj1 L1 17 ltac:(lia))) F17)). }
    assert (R10 : getReg (RiscvMachine.getRegs me) 10 = ZToReg 0).
    { exact (eq_trans (ltac:(f_equal; exact (eq_sym Er)) : getReg (RiscvMachine.getRegs me) 10 = getReg (RiscvMachine.getRegs mu) 10) (eq_trans (eq_sym (proj1 L1 10 ltac:(lia))) F10)). }
    assert (R11 : getReg (RiscvMachine.getRegs me) 11 = wk 0).
    { exact (eq_trans (ltac:(f_equal; exact (eq_sym Er)) : getReg (RiscvMachine.getRegs me) 11 = getReg (RiscvMachine.getRegs mu) 11) (eq_trans (eq_sym (proj1 L1 11 ltac:(lia))) F11)). }
    pose proof (msg_round (Wd 0) ctxs_img qs_img (RiscvMachine.getRegs me) ctxs2 qs2 Hw0 Hl36 Hmsg) as MR.
    cbn zeta in MR. rewrite R17, R10, R11 in MR.
    match type of MR with
    | _ = ?Q \/ _ => assert (Eq1 : Q = [wk 0]) by (vm_compute; reflexivity); rewrite Eq1 in MR
    end.
    exists (fst (nth 0 qs2 ([], []))).
    refine (conj _ (conj _ _)).
    - exists curp2, ctxs2, qs2, R2, m2, mc2r, h22r.
      refine (conj Es (conj HD2 (conj Hpa2 (conj Huh2 (conj Hnpc2 (conj Hus2 (conj Hca2 (conj Hpp2 (conj Hab2 (conj _ (conj _ (conj HE2 (conj Hdom2r (conj _ (conj _ (conj _ eq_refl)))))))))))))))).
      + rewrite Hw2. exact Hw0.
      + exact (HDI2 diff_inv_img).
      + rewrite Hp0, Hps. rewrite zadd_zreg. reflexivity.
      + unfold getr. rewrite (Hr0 8 ltac:(unfold MB; lia) ltac:(lia)). exact H8s.
      + unfold getr. rewrite (Hr0 1 ltac:(unfold MB; lia) ltac:(lia)). exact H1s.
    - destruct MR as [E | (m1 & r1 & E1 & E2)].
      + exists []. rewrite E. reflexivity.
      + exists [m1]. rewrite E2. exact E1.
    - exists [s']. refine (conj _ _).
      + exact (f_equal (fun x => [x]) (eq_sym F11)).
      + constructor; [ right; exists (reduce m); exact Eqs | constructor ]. }
  refine (conj _ HPRSL).
  exists curp2, ctxs2, qs2, R2, m2, mc2r, h22r.
  refine (conj Es (conj HD2 (conj Hnpc2 (conj HE2 (conj Hdom2r (conj Hl2 (conj _ (conj _ (conj _
            (conj Hpa2 (conj Huh2 (conj Hus2 (conj Hca2 (conj Hpp2 (conj Hab2 (conj _ (conj _ Hcon))))))))))))))))).
  - rewrite Hp0, Hps. rewrite zadd_zreg. reflexivity.
  - unfold getr. rewrite (Hr0 8 ltac:(unfold MB; lia) ltac:(lia)). exact H8s.
  - unfold getr. rewrite (Hr0 1 ltac:(unfold MB; lia) ltac:(lia)). exact H1s.
  - rewrite Hw2. vm_compute. reflexivity.
  - exact (HDI2 diff_inv_img).
Qed.

Print Assumptions ecall_first_resume_log.
