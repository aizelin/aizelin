(** * T8 : la file du noyau après chaque [sys_send] du producteur, hypothèses déchargées

    Suite de [T8ProdQueue] : [round_joint] (une ronde réelle vue ensemble côté noyau et côté CompCert, [SIMS] et journal) et
    l'octet [a1] du site d'envoi ([byte_site], [sim_ext]) sont démontrés ; le journal reste [sentb n] tant que la file n'est pas
    pleine, ce que le texte du noyau ne garantit que pour [n <= 3] ([loop_queue2]). *)
Require Import Coq.Lists.List.
Require Import t8.T8Sem.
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
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).


Require Import t8.T8EcallFirstProdFinal t8.T8ExtConf t8.T8End t8.T8RunsToDet t8.T8EndT t8.T8EcallProd t8.T8EcallFirstProd t8.T8EcallFirstProdBootEnv t8.T8LinkPriv6 t8.T8LinkPriv10 t8.T8LinkPriv11 t8.T8TrapEntry t8.T8EcallStep t8.T8LinkSegMain5
  t8.T8LinkSegModes t8.T8LinkSegModesC t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallLinkFinal t8.T8KernelSpU t8.T8LinkCrt0 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain8 t8.T8LinkSegMain9 t8.T8LinkSegMain10 t8.T8LinkLoop1 t8.T8LinkLoop2 t8.T8LinkLoop3 t8.T8ExecOutCongr t8.T8EcallLinkAsm t8.T8EcallProd t8.T8RoundGen t8.T8EcallFirstRegs t8.T8LinkPriv t8.T8LinkPriv4 t8.T8LinkPriv7 t8.T8LinkPriv8 t8.T8LinkDet t8.T8LinkSegMain t8.T8LinkSegMain2 t8.T8LinkSegMain3 t8.T8LinkSegMain6 t8.T8LinkSegMain9 t8.T8Rz t8.T8LinkSegRz.
Require Import t8.T8RoundSim t8.T8StepsRed t8.T8LoopRound t8.T8Link t8.T8ConfRun t8.T8Prod t8.T8Producer t8.T8Conf.

Require Import compcert.common.Globalenvs compcert.riscV.Asm.
Require Import t8.T8FirstSeg t8.T8EcallFirstSim t8.T8RoundOk t8.T8RoundSeg t8.T8RoundSegB t8.T8RoundSegC t8.T8EcallFirstRegs t8.T8ProdSimRounds t8.T8Prod t8.T8Producer.


Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Events compcert.common.Memory.

Require Import t8.T8ProdSimEnd t8.T8RoundConA t8.T8RoundConB t8.T8KernelAct t8.T8MsgQueue.
Local Notation word := (bits 32).

Require Import t8.T8ProdQueue t8.T8RoundCon t8.T8RoundSegB t8.T8RoundSim t8.T8RoundSegC t8.T8LinkLoopEq t8.T8LinkLoop1 t8.T8ProdSimRounds t8.T8ProdQueueS.
Local Open Scope Z_scope.

Section Q2.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0.
Variable Hinst : external_functions_sem = T8Sem.sys_sem.
Local Notation addrf := (laddr bmain 8216 (T8Producer.code_main Hp) symaddr).
Local Notation RX n S := (T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr
  T8Prod.stubv T8Prod.stubr T8Prod.rs0 m0 (6 + n * 15)%nat S (T8Prod.mD m0)).
Local Notation mach s := (getMachine (mpbase s)).

Lemma site5 (s : st) (k : Z) :
  pc s = ZToReg 0x206c -> getr s 8 = ZToReg k ->
  let s5 := fredR [Jal 0 (-60); Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Decode.Add 13 11 8] s in
  getr s5 13 = ZToReg (8352 + k) /\ forall a, rdb s5 a = rdb s a.
Proof.
  intros Hpc H8. cbn zeta. split.
  - cbn [fredR fold_left redR redS red jalst].
    cbn [getr setr adv pc regs Z.eqb Pos.eqb].
    unfold jalst. cbn [getr setr adv pc regs Z.eqb Pos.eqb].
    unfold getr in H8. cbn [Z.eqb] in H8. rewrite H8. rewrite Hpc.
    repeat rewrite zadd_zreg. f_equal.
  - intros a. cbn [fredR fold_left redR redS red jalst].
    unfold jalst.
    repeat first [ rewrite rdb_adv | rewrite rdb_mkst | rewrite rdb_setr by lia ].
    reflexivity.
Qed.

Lemma kb_lt (k : Z) : 0 <= k <= 19 -> Int.unsigned (T8Prod.kb k) < 256.
Proof.
  intros Hk. unfold T8Prod.kb.
  pose proof (Int.zero_ext_range 8 (Int.repr (nth (Z.to_nat k) T8Producer.bytes_msg 0)) ltac:(compute; split; congruence)) as H.
  destruct H as [H0 H1].
  match type of H1 with _ < ?t => assert (Et : t = 256) by reflexivity; rewrite Et in H1 end. lia.
Qed.

Lemma byte_site (s : st) (k : Z) : 0 <= k <= 19 ->
  pc s = ZToReg 0x206c -> getr s 8 = ZToReg k -> mrel addrf (mD m0) s ->
  getr (fredR [Jal 0 (-60); Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Decode.Add 13 11 8; Lbu 11 13 0; Jal 1 44] s) 11 = wk k.
Proof.
  intros Hk Hpc H8 M.
  replace [Jal 0 (-60); Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Decode.Add 13 11 8; Lbu 11 13 0; Jal 1 44]
    with (([Jal 0 (-60); Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Decode.Add 13 11 8] ++ [Lbu 11 13 0] ++ [Jal 1 44])%list) by reflexivity.
  rewrite !fredR_app.
  assert (F1 : forall i x, fredR [i] x = redR i x) by reflexivity.
  rewrite !F1.
  destruct (site5 s k Hpc H8) as (H13 & Hr).
  set (s5 := fredR [Jal 0 (-60); Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Decode.Add 13 11 8] s) in *.
  rewrite (getr_redR_frame (Jal 1 44) _ 11 ltac:(lia) ltac:(cbn; lia)).
  cbn [redR redS red lbst].
  unfold lbst.
  rewrite (gs_same _ 11 _ ltac:(lia)).
  rewrite H13, Hr.
  rewrite add_zero_r.
  assert (Ea : addrf T8Prod.bmsg k = 8352 + k).
  { rewrite (T8Prod.laddr_other Hp T8Prod.bmsg k ltac:(discriminate)). reflexivity. }
  pose proof (M T8Prod.bmsg k (T8Prod.kb k) (T8Prod.load_msgi Hp m0 Hm0 k ltac:(lia))) as Hm.
  rewrite Ea in Hm.
  replace (rdb s (ZToReg (8352 + k))) with (Int.unsigned (T8Prod.kb k)) by exact (eq_sym Hm).
  unfold wk.
  pose proof (kb_lt k Hk) as Hlt. pose proof (Int.unsigned_range (T8Prod.kb k)) as Hr0.
  exact (u8_zreg _ (conj (proj1 Hr0) Hlt)).
Qed.

Lemma sim_ext (S : regset) (i : Z) (Hi : 0 <= i <= 19) cs s2 s4 mid :
  PRS cs 0x2078 0x2048 i s2 -> SIMS Hp m0 S i s2 ->
  PRS cs 0x2078 0x2048 (T8LoopRound.nxt i) s4 ->
  ECON 0x2094 (T8LoopRound.nxt i) 0x206c (fredR (Lsr (Z.eqb i 19)) (reduce (getMachine (mpbase s2)))) mid ->
  PRS cs 0x2098 0x206c (T8LoopRound.nxt i) mid ->
  ECON 0x2074 (T8LoopRound.nxt i) 0x2048 (fredR Lyr (reduce (getMachine (mpbase mid)))) s4 ->
  SIMS Hp m0 (Snext Hp S i) (T8LoopRound.nxt i) s4 /\ getr (fredR Lyr (reduce (getMachine (mpbase mid)))) 11 = wk (T8LoopRound.nxt i).
Proof.
  intros HP (HI & S6 & M6 & Z6) H4 Ey Pm Es.
  destruct (prs_regs _ _ _ _ _ HP) as (Hpc2 & H82 & H12).
  destruct (prs_regs _ _ _ _ _ Pm) as (Hpcm & H8m & H1m).
  destruct (prs_regs _ _ _ _ _ H4) as (Hpc4 & H84 & H14).
  set (u := reduce (mach s2)) in *.
  set (u' := reduce (mach mid)) in *.
  set (u'' := reduce (mach s4)) in *.
  assert (Hpcs : pc (redR (Jalr 0 1 0) u) = ZToReg 0x2048) by exact (pc_jalr_redR u 0x2048 (or_introl eq_refl) H12).
  destruct (econ_mD Hp m0 Hm0 _ _ _ _ _ Ey) as (m2y & mc2y & h2y & mey & Emid & _ & _ & _ & _ & Cy).
  destruct (econ_mD Hp m0 Hm0 _ _ _ _ _ Es) as (m2s & mc2s & h2s & mes & E4 & _ & _ & _ & _ & Cs).
  assert (Emach : mach mid = m2y) by (rewrite Emid; reflexivity).
  assert (Emach4 : mach s4 = m2s) by (rewrite E4; reflexivity).
  (* l'ecall de sys_yield *)
  assert (Hyield : exists R, T8Sim.step (Jalr 0 1 0) u' (PostB Hp m0 R) /\
                    (R = N12 (T9 Hp S i) /\ i <= 18 /\ Inv (i + 1) (Y3 Hp R) /\ R PC = Vptr bmain (Ptrofs.repr 20) /\ T8LoopRound.nxt i = i + 1
                     \/ R = W12 (T9 Hp S i) /\ i = 19 /\ Inv 0 (Y3 Hp R) /\ R PC = Vptr bmain (Ptrofs.repr 20) /\ T8LoopRound.nxt i = 0)).
  { destruct (Z.eq_dec i 19) as [E19 | N19].
    - destruct (loop_yield_ecall_sim_w Hp m0 Hm0 S i HI Hi E19 (getReg (RiscvMachine.getRegs m2y) 11) (redR (Jalr 0 1 0) u) Z6 S6 M6 Hpcs) as (_ & Hs).
      exists (W12 (T9 Hp S i)). refine (conj _ (or_intror (conj eq_refl (conj E19 (conj (inv_next_w Hp S i HI E19) (conj (WPC12 Hp _) _)))))).
      + apply Hs. rewrite E19 in *. pose proof (Cy) as Cy'. unfold u' in *. rewrite Emach.
        replace (fredR (Lsr (Z.eqb i 19)) u) with (redR (Addi 17 0 0) (fredR (concat LIBw) (redR (Jalr 0 1 0) u))) in Cy.
        * exact Cy.
        * rewrite E19. exact (fredR_Lsr_true u).
      + rewrite E19. reflexivity.
    - destruct (loop_yield_ecall_sim_n Hp m0 Hm0 S i HI Hi ltac:(lia) (getReg (RiscvMachine.getRegs m2y) 11) (redR (Jalr 0 1 0) u) Z6 S6 M6 Hpcs) as (_ & Hs).
      assert (H18 : i <= 18) by lia.
      exists (N12 (T9 Hp S i)). refine (conj _ (or_introl (conj eq_refl (conj H18 (conj (inv_next_n Hp S i HI H18) (conj (NPC12 (T9 Hp S i)) _)))))).
      + apply Hs. unfold u'. rewrite Emach.
        replace (fredR (Lsr (Z.eqb i 19)) u) with (redR (Addi 17 0 0) (fredR (concat LIBn) (redR (Jalr 0 1 0) u))) in Cy.
        * exact Cy.
        * rewrite (proj2 (Z.eqb_neq i 19) N19). exact (fredR_Lsr_false u).
      + unfold T8LoopRound.nxt. rewrite (proj2 (Z.eqb_neq i 19) N19). reflexivity. }
  destruct Hyield as (R & Hstep & Hcase).
  rewrite (step_jalr_redR u' 0x206c (or_intror eq_refl) H1m) in Hstep.
  assert (Hpcu : pc (redR (Jalr 0 1 0) u') = ZToReg 0x206c) by exact (pc_jalr_redR u' 0x206c (or_intror eq_refl) H1m).
  destruct Hstep as (S2 & M2 & Z2).
  assert (Hbyte : getr (fredR Lyr u') 11 = wk (T8LoopRound.nxt i)).
  { rewrite fredR_Lyr.
    rewrite (getr_redR_frame (Addi 17 0 1) _ 11 ltac:(lia) ltac:(cbn; lia)).
    exact (byte_site (redR (Jalr 0 1 0) u') (T8LoopRound.nxt i) (nxt_range i Hi) Hpcu
             (eq_trans (getr_redR_frame (Jalr 0 1 0) u' 8 ltac:(lia) I) H8m) M2). }
  refine (conj _ Hbyte).
  destruct Hcase as [(ER & Hi18 & HIn & HRPC & Hn) | (ER & Hi19 & HIw & HRPC & Hn)].
  - destruct (loop_resume_send_sim Hp m0 Hm0 R (i + 1) HRPC HIn ltac:(lia) (getReg (RiscvMachine.getRegs m2s) 11) (redR (Jalr 0 1 0) u') Z2 S2 M2 Hpcu) as (_ & Hs).
    assert (ES : Snext Hp S i = Y3 Hp R) by (subst R; unfold Snext; destruct (Z.eq_dec i 19) as [E | N]; [exfalso; lia | reflexivity]).
    rewrite ES. unfold SIMS. rewrite Hn. refine (conj HIn _).
    pose proof (Hs) as Hs'.
    assert (Hc : ecall_contract_at (laddr bmain 8216 (T8Producer.code_main Hp) symaddr) (mD m0)
                   (redR (Addi 17 0 1) (fredR (concat LIR) (redR (Jalr 0 1 0) u'))) (getReg (RiscvMachine.getRegs m2s) 11) u'').
    { unfold u''. rewrite Emach4. replace (fredR Lyr (reduce (mach mid))) with (redR (Addi 17 0 1) (fredR (concat LIR) (redR (Jalr 0 1 0) (reduce (mach mid))))) in Cs.
      - exact Cs.
      - exact (fredR_Lyr _). }
    pose proof (Hs u'' Hc) as Hf. rewrite (step_jalr_redR u'' 0x2048 (or_introl eq_refl) H14) in Hf. exact Hf.
  - destruct (loop_resume_send_sim Hp m0 Hm0 R 0 HRPC HIw ltac:(lia) (getReg (RiscvMachine.getRegs m2s) 11) (redR (Jalr 0 1 0) u') Z2 S2 M2 Hpcu) as (_ & Hs).
    assert (ES : Snext Hp S i = Y3 Hp R) by (subst R; unfold Snext; destruct (Z.eq_dec i 19) as [E | N]; [rewrite E; reflexivity | exfalso; exact (N Hi19)]).
    rewrite ES. unfold SIMS. rewrite Hn. refine (conj HIw _).
    assert (Hc : ecall_contract_at (laddr bmain 8216 (T8Producer.code_main Hp) symaddr) (mD m0)
                   (redR (Addi 17 0 1) (fredR (concat LIR) (redR (Jalr 0 1 0) u'))) (getReg (RiscvMachine.getRegs m2s) 11) u'').
    { unfold u''. rewrite Emach4. replace (fredR Lyr (reduce (mach mid))) with (redR (Addi 17 0 1) (fredR (concat LIR) (redR (Jalr 0 1 0) (reduce (mach mid))))) in Cs.
      - exact Cs.
      - exact (fredR_Lyr _). }
    pose proof (Hs u'' Hc) as Hf. rewrite (step_jalr_redR u'' 0x2048 (or_introl eq_refl) H14) in Hf. exact Hf.
Qed.


Theorem round_joint cs k (Hk : 0 <= k <= 19) S lg q s :
  PRSL cs lg k q s -> SIMS Hp m0 S k s -> (Datatypes.length lg < 4)%nat ->
  runsToNonDet.runsTo XS s (fun s4 =>
    SIMS Hp m0 (Snext Hp S k) (T8LoopRound.nxt k) s4 /\
    exists q', PRSL cs (lg ++ [wk (T8LoopRound.nxt k)])%list (T8LoopRound.nxt k) q' s4).
Proof.
  intros HL HS Hroom.
  eapply runsToNonDet.runsTo_weaken; [exact (round_full_conA cs k Hk lg q s HL)|].
  intros s4 (lg' & q' & H4 & mid & qm & sE & Ey & Pm & EsE & Es & Qy & Qs & Elg).
  subst sE.
  destruct (sim_ext S k Hk cs s s4 mid (PRSq_PRS _ _ _ _ _ _ (proj1 HL)) HS (PRSq_PRS _ _ _ _ _ _ (proj1 H4)) Ey
              (PRSq_PRS _ _ _ _ _ _ Pm) Es) as (HS' & Hb).
  refine (conj HS' _). exists q'.
  assert (Hlt : Nat.ltb (Datatypes.length qm) 4 = true).
  { destruct HL as (_ & (del & Edel) & _).
    assert (Hlq : (Datatypes.length q <= Datatypes.length lg)%nat) by (rewrite Edel, List.app_length; lia).
    assert (Hqm : (Datatypes.length qm <= Datatypes.length q)%nat) by (destruct Qy as [-> | (m & r & -> & ->)]; cbn; lia).
    apply Nat.ltb_lt. lia. }
  rewrite Hlt in Elg. rewrite Elg in H4. rewrite Hb in H4. exact H4.
Qed.

Lemma sentb_len n : Datatypes.length (sentb n) = Datatypes.S n.
Proof. unfold sentb. rewrite List.map_length, List.seq_length. reflexivity. Qed.

(** [n0 + n <= 3] : les [4] premiers envois ne trouvent jamais la file pleine (capacité 4), quelle que soit la consommation. *)
Lemma loop_queue2 (cs : CS) (n : nat) : forall (n0 : nat) (Rg : regset) lg q s2,
  (n0 + n <= 3)%nat ->
  RX n0 Rg -> PRSL cs lg (nxtn n0 0) q s2 -> SIMS Hp m0 Rg (nxtn n0 0) s2 -> lg = sentb n0 ->
  runsToNonDet.runsTo XS s2 (fun s => exists lg' q', PRSL cs lg' (nxtn (n0 + n) 0) q' s /\ lg' = sentb (n0 + n) /\
    exists S', RX (n0 + n) S' /\ SIMS Hp m0 S' (nxtn (n0 + n) 0) s).
Proof.
  induction n as [|n IH]; intros n0 Rg lg q s2 Hn HR HP HS El.
  - rewrite Nat.add_0_r. apply runsToNonDet.runsToDone. cbv beta.
    exists lg, q. exact (conj HP (conj El (ex_intro _ Rg (conj HR HS)))).
  - pose proof (proj1 HS) as HI.
    assert (Hk : 0 <= nxtn n0 0 <= 19) by (apply nxtn_range; lia).
    assert (Hroom : (Datatypes.length lg < 4)%nat) by (rewrite El, sentb_len; lia).
    eapply runsToNonDet.runsTo_trans; [exact (round_joint cs _ Hk Rg lg q s2 HP HS Hroom)|].
    intros mid (HS' & q' & Hm).
    rewrite (nxtn_snoc n0 0) in Hm, HS'.
    assert (HR' := rx_step Hp m0 Hm0 Hinst n0 Rg (nxtn n0 0) HI Hk HR).
    assert (El' : (lg ++ [wk (T8LoopRound.nxt (nxtn n0 0))])%list = sentb (Datatypes.S n0)).
    { rewrite sentb_S, El. rewrite (nxtn_snoc n0 0). reflexivity. }
    rewrite (nxtn_snoc n0 0) in El'.
    pose proof (IH (Datatypes.S n0) (Snext Hp Rg (nxtn n0 0)) _ q' mid ltac:(lia) HR' Hm HS' El') as R.
    replace (n0 + Datatypes.S n)%nat with (Datatypes.S n0 + n)%nat by lia. exact R.
Qed.

End Q2.

(** Théorème : le journal des octets entrés dans la file 0 du noyau après [n <= 3] tours de l'exécution de
    [producer_end_to_end] est [sentb n] (les [n + 1] octets envoyés [wk 0], [wk (nxtn 1 0)], ..., un par [sys_send], dans l'ordre),
    la file en est la fin, et [SIMS] tient.  Aucune hypothèse nommée : le premier [ecall] vient de [ecall_first_resume_log], les
    rondes de [round_joint].  [n <= 3] : jusqu'à quatre envois la file (capacité 4) n'est jamais pleine, quelle que soit la
    consommation ; au delà, le noyau peut refuser un envoi si le récepteur n'a pas retiré assez d'octets, ce que ce texte ne
    démontre pas. *)
Theorem producer_queue2 (Hp : Archi.ptr64 = false) (m0 : Memory.Mem.mem) (Hm0 : Genv.init_mem (T8Prod.prog Hp) = Some m0)
  (Hinst : external_functions_sem = T8Sem.sys_sem)
  (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    exists s' mu mcu t,
      DetSteps XS 16 (G0 m mc h2) (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) /\
      TrapState h2 (mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h2) User) t /\
      EcallLink s' mu /\ RiscvMachine.getPc mu = ZToReg 0x2074 /\
      forall n, (n <= 3)%nat -> runsToNonDet.runsTo XS t
        (fun s => exists lg q, PRSL (cs_of (Wd 0) ctxs_img qs_img) lg (nxtn n 0) q s /\ lg = sentb n /\
                  exists S', T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr
                               T8Prod.stubv T8Prod.stubr T8Prod.rs0 m0 (6 + n * 15)%nat S' (T8Prod.mD m0) /\
                             SIMS Hp m0 S' (nxtn n 0) s).
Proof.
  intros Hok DB Hhi s0 Hs0.
  destruct (ecall_first_resume_log mb h Hok DB Hhi s0 Hs0)
    as (m & mc & h2 & Hs & HD & s' & mu & mcu & t & DS & TS & Hl & Hpc & H8s & H1s & EqS & HU0 & Hpc0 & Hcfg0 & Hrun).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  exists s', mu, mcu, t. refine (conj DS (conj TS (conj Hl (conj Hpc _)))).
  intros n Hn.
  eapply runsToNonDet.runsTo_trans; [exact Hrun|].
  intros s2 ((curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h22 & Es & HD2 & Hnpc2 & HE2 & Hdom & Hl2 & Hpc2s & H8r & H1r
             & Hpa2 & Huh2 & Hus2 & Hca2 & Hpp2 & Hab2 & Hw2 & HDI2 & Hcon) & (q0 & HL0)).
  subst s2.
  assert (Hc : ecall_contract_at (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) (T8Prod.mD m0)
                 (fold_left (fun s i => redS i s) prod16 (reduce m)) (getReg (RiscvMachine.getRegs m2) 11) (reduce m2)).
  { rewrite <- EqS. apply Hcon. rewrite Hcfg0. exact (confined_mD Hp m0 Hm0). }
  destruct (prod_ecall_sim_real Hp m0 Hm0 m (h_pmpcfg0 h2) (RiscvMachine.getXAddrs m) h2 HU0 Hpc0
              (getReg (RiscvMachine.getRegs m2) 11)) as (_ & Hs1).
  pose proof (Hs1 (reduce m2) Hc) as Hf.
  rewrite (step_jalr_redR (reduce m2) 0x2048 (or_introl eq_refl) H1r) in Hf.
  first [rewrite (PostF_PostA Hp m0 Hm0) in Hf | rewrite (PostF_PostA Hp m0) in Hf | rewrite PostF_PostA in Hf].
  assert (HQ : Inv 0 Q6) by first [exact (Inv_Q6 Hp m0 Hm0) | exact (Inv_Q6 Hp m0) | exact (Inv_Q6 Hp) | exact Inv_Q6].
  assert (HR0 : T8Run2.runx_ok (T8Prod.ge Hp) (T8Prod.fmain Hp) T8Prod.bmain 8216 T8Producer.symtab T8Prod.symaddr
                  T8Prod.stubv T8Prod.stubr T8Prod.rs0 m0 (6 + 0 * 15)%nat Q6 (T8Prod.mD m0)).
  { exact (T8Prod.prelude Hp m0 Hm0 0%nat Q6 (T8Prod.mD m0) ltac:(apply T8Run2.XO0)). }
  eapply runsToNonDet.runsTo_weaken.
  - exact (loop_queue2 Hp m0 Hm0 Hinst (cs_of (Wd 0) ctxs_img qs_img) n 0%nat Q6 [wk 0] q0 _ ltac:(lia) HR0 HL0 (conj HQ Hf) (eq_sym sentb_0)).
  - intros s H. exact H.
Qed.

Print Assumptions producer_queue2.

Print Assumptions round_joint.
Print Assumptions loop_queue2.
