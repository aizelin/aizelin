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
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).


Require Import t8.T8EcallFirstProdFinal t8.T8ExtConf t8.T8End t8.T8RunsToDet t8.T8EndT t8.T8EcallProd t8.T8EcallFirstProd t8.T8EcallFirstProdBootEnv t8.T8LinkPriv6 t8.T8LinkPriv10 t8.T8LinkPriv11 t8.T8TrapEntry t8.T8EcallStep t8.T8LinkSegMain5
  t8.T8LinkSegModes t8.T8LinkSegModesC t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallLinkFinal t8.T8KernelSpU t8.T8LinkCrt0 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain8 t8.T8LinkSegMain9 t8.T8LinkSegMain10 t8.T8LinkLoop1 t8.T8LinkLoop2 t8.T8LinkLoop3 t8.T8ExecOutCongr t8.T8EcallLinkAsm t8.T8EcallProd t8.T8RoundGen t8.T8EcallFirstRegs t8.T8LinkPriv t8.T8LinkPriv4 t8.T8LinkPriv7 t8.T8LinkPriv8 t8.T8LinkDet t8.T8LinkSegMain t8.T8LinkSegMain2 t8.T8LinkSegMain3 t8.T8LinkSegMain6 t8.T8LinkSegMain9 t8.T8Rz t8.T8LinkSegRz.
Require Import t8.T8RoundSim t8.T8StepsRed t8.T8LoopRound t8.T8Link t8.T8ConfRun t8.T8Prod t8.T8Producer t8.T8Conf.

Require Import t8.T8RoundGen t8.T8RoundCon t8.T8RoundConA t8.T8MsgQueue t8.T8LinkLoopEq t8.T8LinkLoop1 t8.T8LinkSegMain10.
Local Notation word := (bits 32).


Lemma getr_redR_frame (i : InstructionI) (s : st) (r : Z) : r <> 0 ->
  (match i with Addi rd _ _ | Decode.Add rd _ _ | Auipc rd _ | Lbu rd _ _ | Jal rd _ => rd <> r | Jalr _ _ _ => True | _ => False end) ->
  getr (redR i s) r = getr s r.
Proof.
  intros Hr Hi. destruct i; try contradiction; cbn [redR redS red]; unfold lbst, jalst.
  all: try (exact (getr_mkst s _ _ r)).
  all: (destruct (Z.eq_dec rd 0) as [E | N];
    [ subst rd; first [ (cbn [setr Z.eqb]; rewrite getr_adv; reflexivity) | exact (getr_mkst_setr0 s _ _ _ r) ]
    | first [ exact (gs_other s rd r _ N (not_eq_sym Hi)) | exact (getr_mkstset_o s rd r _ _ _ N (not_eq_sym Hi)) ] ]).
Qed.

Lemma getr_fredR_frame (l : list InstructionI) (s : st) (r : Z) : r <> 0 ->
  Forall (fun i => match i with Addi rd _ _ | Decode.Add rd _ _ | Auipc rd _ | Lbu rd _ _ | Jal rd _ => rd <> r | Jalr _ _ _ => True | _ => False end) l ->
  getr (fredR l s) r = getr s r.
Proof.
  intros Hr. revert s. induction l as [ | i l IH]; intros s Hf; [reflexivity | ].
  inversion Hf as [ | ? ? Hi Hl]; subst. cbn [fredR fold_left].
  fold (fredR l (redR i s)). rewrite (IH _ Hl). exact (getr_redR_frame i s r Hr Hi).
Qed.

Lemma getr10_Lyr (u : st) : getr (fredR Lyr u) 10 = ZToReg 0.
Proof.
  rewrite fredR_Lyr.
  assert (F1 : forall v, getr (redR (Addi 17 0 1) v) 10 = getr v 10) by (intros v; exact (getr_redR_frame (Addi 17 0 1) v 10 ltac:(lia) ltac:(cbn; lia))).
  rewrite F1.
  replace [Jal 0 (-60); Addi 10 0 0; Auipc 11 0; Addi 11 11 108; Decode.Add 13 11 8; Lbu 11 13 0; Jal 1 44]
    with (([Jal 0 (-60); Addi 10 0 0] ++ [Auipc 11 0; Addi 11 11 108; Decode.Add 13 11 8; Lbu 11 13 0; Jal 1 44])%list) by reflexivity.
  rewrite fredR_app.
  assert (HF : Forall (fun i => match i with Addi rd _ _ | Decode.Add rd _ _ | Auipc rd _ | Lbu rd _ _ | Jal rd _ => rd <> 10 | Jalr _ _ _ => True | _ => False end)
                 [Auipc 11 0; Addi 11 11 108; Decode.Add 13 11 8; Lbu 11 13 0; Jal 1 44]).
  { repeat constructor; cbn; try lia. }
  rewrite (getr_fredR_frame _ _ 10 ltac:(lia) HF).
  cbn [fredR fold_left].
  assert (G0 : forall v, getr (jalst v 0 (-60)) 0 = ZToReg 0) by (intros v; unfold getr; reflexivity).
  cbn [redR redS red].
  rewrite (gs_same _ 10 _ ltac:(lia)).
  rewrite G0. rewrite zadd_zreg. reflexivity.
Qed.


Definition enqw (q : list word) (b : word) : list word := if Nat.ltb (Datatypes.length q) 4 then (q ++ [b])%list else q.
Definition QY (q q' : list word) : Prop := q' = q \/ exists m r, q = m :: r /\ q' = r.
Definition QS (b : word) (q q' : list word) : Prop := q' = enqw q b \/ exists m r, enqw q b = m :: r /\ q' = r.

Lemma QSt_yield a7 a0 a1 q q' : Zmod.unsigned a7 = 0 -> QSt a7 a0 a1 q q' -> QY q q'.
Proof.
  intros H0 H. unfold QSt in H. rewrite H0 in H. cbn [Z.eqb andb] in H. exact H.
Qed.

Lemma QSt_send a7 a0 a1 q q' : Zmod.unsigned a7 = 1 -> W2N a0 = 0%nat -> QSt a7 a0 a1 q q' -> QS a1 q q'.
Proof.
  intros H7 H0 H. unfold QSt in H. rewrite H7, H0 in H. cbn [Z.eqb Nat.eqb andb] in H. exact H.
Qed.

Lemma log_step lg q qm q' b : (exists del, lg = (del ++ q)%list) -> QY q qm -> QS b qm q' ->
  exists del, (if Nat.ltb (Datatypes.length qm) 4 then (lg ++ [b])%list else lg) = (del ++ q')%list.
Proof.
  intros (del & Hl) Hy Hs.
  assert (H1 : exists d1, lg = (d1 ++ qm)%list).
  { destruct Hy as [Hy | (m & r & Hq & Hqm)].
    - exists del. rewrite Hl, Hy. reflexivity.
    - exists (del ++ [m])%list. rewrite Hl, Hq, Hqm, <- app_assoc. reflexivity. }
  destruct H1 as (d1 & Hd1). rewrite Hd1. unfold QS, enqw in Hs.
  destruct (Nat.ltb (Datatypes.length qm) 4) eqn:E; (try rewrite E in Hs); (try cbv iota in Hs).
  - destruct Hs as [Hs | (m & r & Hm & Hq')].
    + exists d1. rewrite Hs, <- app_assoc. reflexivity.
    + exists (d1 ++ [m])%list. rewrite Hq', <- app_assoc, <- app_assoc. cbn [app]. rewrite <- Hm. reflexivity.
  - destruct Hs as [Hs | (m & r & Hm & Hq')].
    + exists d1. rewrite Hs. reflexivity.
    + exists (d1 ++ [m])%list. rewrite Hq', <- app_assoc. cbn [app]. rewrite <- Hm. reflexivity.
Qed.

Theorem round_yield_conA cs k (Hk : 0 <= k <= 19) q s2 :
  PRSq cs 0x2078 0x2048 k q s2 -> runsToNonDet.runsTo XS s2 (fun s3 => exists q', PRSq cs 0x2098 0x206c (nxt k) q' s3 /\ ECON 0x2094 (nxt k) 0x206c (fredR (Lsr (Z.eqb k 19)) (reduce (getMachine (mpbase s2)))) s3 /\ QY q q').
Proof.
  intros (curp & ctxs & qs & R & m2 & mc2 & h22 & Es & HD & Hpa & Huh & Hnpc & Hus & Hca & Hpp & Hab & Hw0 & HDI & HE & Hdom & Hpcr & H8 & H1 & Hq).
  subst s2.
  assert (Hpc : RiscvMachine.getPc m2 = pcZ 0x2078) by (unfold reduce in Hpcr; cbn [pc] in Hpcr; exact Hpcr).
  assert (Hcfg : h_pmpcfg0 h22 = cfgP0).
  { apply (proj1 (proj2 Hpp)). rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
  assert (Hnpc' : RiscvMachine.getNextPc m2 = Utility.add (RiscvMachine.getPc m2) (ZToReg 4)) by exact Hnpc.
  assert (Hfet : forall mp0 : MPrivMachine, RiscvMachine.getPc (getMachine (mpbase mp0)) = ZToReg 0x2094 ->
            code_inv (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) mp0 ->
            ufetchable h22 (RiscvMachine.getPc (getMachine (mpbase mp0))) (RiscvMachine.getMem (getMachine (mpbase mp0)))
              (RiscvMachine.getXAddrs (getMachine (mpbase mp0))) (CSRInstruction Ecall) /\
            Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase mp0))) mod 4 = 0)
    by (intros mp0 Hp Hi; exact (ufetchable_ecall_yield m2 (h_pmpcfg0 h22) h22 mp0 HE Hcfg Hi Hp)).
  destruct (Z.eq_dec k 19) as [E19 | N19].
  - subst k.
    destruct (segment_loop_z m2 (h_pmpcfg0 h22) h22 mc2 HE Hcfg Hpc Hnpc' H1 H8 ltac:(vm_compute; reflexivity))
      as (mp' & s'' & Hd & HMC & Hinv & R' & Hpc' & H17 & H1' & H8' & Hz & HeqS).
    subst s''.
    replace (nxt 19) with 0 by (unfold nxt; reflexivity).
    eapply runsToNonDet.runsTo_weaken; [exact (round_seg_conA cs curp ctxs qs R m2 mc2 h22 HD Hpa Huh Hnpc Hus Hca Hpp Hab HDI Hw0 q Hq Hcfg 9 mp' _ 0x2094 0 0x206c Hd HMC Hinv R' Hz Hpc' H8' H1' Hfet) |
      intros s3 (q' & P3 & E3 & H3); exists q'; refine (conj P3 (conj E3 _)); eapply QSt_yield; [ | exact H3 ]; rewrite H17; rewrite unsigned_zreg; reflexivity ].
  - assert (Hk18 : 0 <= k <= 18) by lia.
    assert (Hv := bytes_nz (Z.to_nat k) ltac:(lia)).
    replace (S (Z.to_nat k)) with (Z.to_nat (k + 1)) in Hv by lia.
    destruct (segment_loop_nz m2 (h_pmpcfg0 h22) h22 mc2 k _ HE Hcfg Hk18 Hv Hpc Hnpc' H1 H8 eq_refl)
      as (mp' & s'' & Hd & HMC & Hinv & R' & Hpc' & H17 & H1' & H8' & Hz & HeqS).
    subst s''.
    rewrite (proj2 (Z.eqb_neq k 19) N19).
    replace (nxt k) with (k + 1) by (unfold nxt; apply Z.eqb_neq in N19; destruct (Z.eqb k 19) eqn:E; [congruence | reflexivity]).
    eapply runsToNonDet.runsTo_weaken; [exact (round_seg_conA cs curp ctxs qs R m2 mc2 h22 HD Hpa Huh Hnpc Hus Hca Hpp Hab HDI Hw0 q Hq Hcfg 10 mp' _ 0x2094 (k + 1) 0x206c Hd HMC Hinv R' Hz Hpc' H8' H1' Hfet) |
      intros s3 (q' & P3 & E3 & H3); exists q'; refine (conj P3 (conj E3 _)); eapply QSt_yield; [ | exact H3 ]; rewrite H17; rewrite unsigned_zreg; reflexivity ].
Qed.

Theorem round_send_conA cs k (Hk : 0 <= k <= 19) q s2 :
  PRSq cs 0x2098 0x206c k q s2 -> runsToNonDet.runsTo XS s2 (fun s3 => exists q', PRSq cs 0x2078 0x2048 k q' s3 /\ ECON 0x2074 k 0x2048 (fredR Lyr (reduce (getMachine (mpbase s2)))) s3 /\ QS (getr (fredR Lyr (reduce (getMachine (mpbase s2)))) 11) q q').
Proof.
  intros (curp & ctxs & qs & R & m2 & mc2 & h22 & Es & HD & Hpa & Huh & Hnpc & Hus & Hca & Hpp & Hab & Hw0 & HDI & HE & Hdom & Hpcr & H8 & H1 & Hq).
  subst s2.
  assert (Hpc : RiscvMachine.getPc m2 = pcZ 0x2098) by (unfold reduce in Hpcr; cbn [pc] in Hpcr; exact Hpcr).
  assert (Hcfg : h_pmpcfg0 h22 = cfgP0).
  { apply (proj1 (proj2 Hpp)). rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
  assert (Hnpc' : RiscvMachine.getNextPc m2 = Utility.add (RiscvMachine.getPc m2) (ZToReg 4)) by exact Hnpc.
  assert (Hfet : forall mp0 : MPrivMachine, RiscvMachine.getPc (getMachine (mpbase mp0)) = ZToReg 0x2074 ->
            code_inv (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) mp0 ->
            ufetchable h22 (RiscvMachine.getPc (getMachine (mpbase mp0))) (RiscvMachine.getMem (getMachine (mpbase mp0)))
              (RiscvMachine.getXAddrs (getMachine (mpbase mp0))) (CSRInstruction Ecall) /\
            Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase mp0))) mod 4 = 0)
    by (intros mp0 Hp Hi; exact (ufetchable_ecall_prod m2 (h_pmpcfg0 h22) h22 mp0 HE Hcfg Hi Hp)).
  destruct (segment_yield_back m2 (h_pmpcfg0 h22) h22 mc2 k HE Hcfg Hk Hpc Hnpc' H1 H8)
    as (mp' & s'' & Hd & HMC & Hinv & R' & Hpc' & H17 & H8' & H1' & Hz & HeqS).
  subst s''.
  eapply runsToNonDet.runsTo_weaken.
  - exact (round_seg_conA cs curp ctxs qs R m2 mc2 h22 HD Hpa Huh Hnpc Hus Hca Hpp Hab HDI Hw0 q Hq Hcfg 9 mp' _ 0x2074 k 0x2048 Hd HMC Hinv R' Hz Hpc' H8' H1' Hfet).
  - intros s3 (q' & P3 & E3 & H3). exists q'. refine (conj P3 (conj E3 _)).
    eapply QSt_send; [ | | exact H3 ].
    + rewrite H17; rewrite unsigned_zreg; reflexivity.
    + rewrite getr10_Lyr. unfold W2N. rewrite unsigned_zreg. reflexivity.
Qed.


Definition SiteS (sE : st) : Prop := (exists u, sE = fredR Lyr u) \/ (exists u, sE = fold_left (fun s i => redS i s) prod16 u).

(** [PRSL] : [PRSq] avec le journal [lg] des octets acceptes par la file 0 depuis le depart : [lg] est un prefixe de ce qui est entre dans
    la file (la file en est la fin : [lg = del ++ q]) et chaque octet est le registre a1 d'un etat reduit [fredR Lyr u] du site d'envoi. *)
Definition PRSL (cs : CS) (lg : list word) (k : Z) (q : list word) (s : MPrivMachine) : Prop :=
  PRSq cs 0x2078 0x2048 k q s /\ (exists del, lg = (del ++ q)%list) /\
  (exists sites : list st, lg = List.map (fun sE => getr sE 11) sites /\ Forall SiteS sites).

Theorem round_full_conA cs k (Hk : 0 <= k <= 19) lg q s2 :
  PRSL cs lg k q s2 -> runsToNonDet.runsTo XS s2 (fun s4 =>
    exists lg' q', PRSL cs lg' (nxt k) q' s4 /\
      exists mid qm sE, ECON 0x2094 (nxt k) 0x206c (fredR (Lsr (Z.eqb k 19)) (reduce (getMachine (mpbase s2)))) mid /\
        PRSq cs 0x2098 0x206c (nxt k) qm mid /\ sE = fredR Lyr (reduce (getMachine (mpbase mid))) /\ ECON 0x2074 (nxt k) 0x2048 sE s4 /\
        QY q qm /\ QS (getr sE 11) qm q' /\ lg' = (if Nat.ltb (Datatypes.length qm) 4 then (lg ++ [getr sE 11])%list else lg)).
Proof.
  intros (HP & Hdel & (sites & Hsites & HF)).
  eapply runsToNonDet.runsTo_trans; [exact (round_yield_conA cs k Hk q s2 HP)|].
  intros mid (qm & Hmid & Em & Hqy).
  eapply runsToNonDet.runsTo_weaken; [exact (round_send_conA cs (nxt k) (nxt_range k Hk) qm mid Hmid)|].
  intros s4 (q' & H4 & E4 & Hqs).
  set (sE := fredR Lyr (reduce (getMachine (mpbase mid)))) in *.
  exists (if Nat.ltb (Datatypes.length qm) 4 then (lg ++ [getr sE 11])%list else lg), q'.
  refine (conj _ _).
  - refine (conj H4 (conj (log_step lg q qm q' (getr sE 11) Hdel Hqy Hqs) _)).
    destruct (Nat.ltb (Datatypes.length qm) 4) eqn:E.
    + exists (sites ++ [sE])%list. refine (conj _ _).
      * rewrite Hsites. rewrite List.map_app. reflexivity.
      * apply (proj2 (Forall_app _ _ _)). refine (conj HF _). constructor; [ left; exists (reduce (getMachine (mpbase mid))); reflexivity | constructor ].
    + exists sites. exact (conj Hsites HF).
  - exists mid, qm, sE. exact (conj Em (conj Hmid (conj eq_refl (conj E4 (conj Hqy (conj Hqs eq_refl)))))).
Qed.

Theorem loop_rounds_conA cs n : forall k, 0 <= k <= 19 -> forall lg q s2,
  PRSL cs lg k q s2 -> runsToNonDet.runsTo XS s2 (fun s => exists lg' q', PRSL cs lg' (nxtn n k) q' s).
Proof.
  induction n as [|n IH]; intros k Hk lg q s2 H.
  - cbn. apply runsToNonDet.runsToDone. cbv beta. exists lg, q. exact H.
  - cbn. eapply (runsToNonDet.runsTo_trans XS (fun mid => exists lg' q', PRSL cs lg' (nxt k) q' mid)).
    + eapply runsToNonDet.runsTo_weaken; [exact (round_full_conA cs k Hk lg q s2 H)|].
      intros s4 (lg' & q' & H4 & _). cbv beta. exists lg', q'. exact H4.
    + intros mid (lg' & q' & Hmid). exact (IH (nxt k) (nxt_range k Hk) lg' q' mid Hmid).
Qed.

Print Assumptions round_yield_conA.
Print Assumptions round_send_conA.
Print Assumptions round_full_conA.
Print Assumptions loop_rounds_conA.
