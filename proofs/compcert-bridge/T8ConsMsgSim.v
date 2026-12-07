(** * T8 : chemin avec message du consommateur, cote CompCert : de la reprise 0x3068 jusqu au sw vers le port

    SIMSCm R v s2 : a la reprise s2 qui suit un ecall de sys_recv rendant v <> 0xFFFFFFFF, CompCert est dans l etat R et l etat reduit apres addi a0 a1 0 et le jalr de retour est en relation avec Cm7 R v (a0 = Vint v).
    msg_link : les cinq instructions suivantes (addi, beq non pris, lui, addi, slli) menent a un etat en relation avec Cm12 R v, celui ou CompCert est bloque sur le sw vers 0x1001200c (sw_vint_stuck, T8Cons.consumer_msg_prefix) : PostCm R v. Le sw n a pas de semantique CompCert : on s arrete juste avant. *)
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
Require Import t8.T8ConsRound t8.T8KernelSp KTwoRun t8.T8StepsRed.
Require Import t8.T8KernelQ.
Require KHwOutCore.
Local Notation word := (bits 32).

Require Import t8.T8ConsSimRounds.
Require Import t8.T8Sim t8.T8Link t8.T8Mem t8.T8RoundSim t8.T8RoundSegB t8.T8RoundOk t8.T8SegI t8.T8RzRun2 t8.T8FirstSegC t8.T8RoundSegCons t8.T8Cons t8.T8Consumer.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memory compcert.common.Globalenvs compcert.riscV.Asm.
Import ListNotations.
Local Open Scope Z_scope.

Section MsgSim.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.

Local Notation addrc := (laddr bmain 12312 (T8Consumer.code_main Hp) symaddr).

(** Les registres de CompCert aux étapes du chemin avec message, à partir du retour de [sys_recv] ([Cm7]) : calquées sur [Qv7] ... [Qv12]. *)
Definition Cm7 (R : regset) (v : Int.int) : regset :=
  (set_pair (One (IR X10)) (Vint v) (undef_caller_save_regs (C6 Hp R))) # PC <- (C6 Hp R (IR X1)).
Definition Cm8 (R : regset) (v : Int.int) : regset := nextinstr ((Cm7 R v) # (IR X31) <- (Val.add ((Cm7 R v) ## X0) (Vint (Int.repr (-1))))).
Definition Cm9 (R : regset) (v : Int.int) : regset := nextinstr (Cm8 R v).
Definition Cm10 (R : regset) (v : Int.int) : regset := nextinstr ((Cm9 R v) # (IR X11) <- (Vint (Int.shl (Int.repr 65554) (Int.repr 12)))).
Definition Cm11 (R : regset) (v : Int.int) : regset := nextinstr ((Cm10 R v) # (IR X11) <- (Val.add ((Cm10 R v) ## X11) (Vint (Int.repr 12)))).
Definition Cm12 (R : regset) (v : Int.int) : regset := nextinstr ((Cm11 R v) # (IR X12) <- (Val.shl ((Cm11 R v) ## X10) (Vint (Int.repr 16)))).

Definition PostCav (R : regset) (v : Int.int) : st -> Prop := fun s2 => srel addrc (Cm7 R v) s2 /\ mrel addrc (mC m0) s2 /\ Rz s2.
Definition PostCm (R : regset) (v : Int.int) : st -> Prop := fun s2 => srel addrc (Cm12 R v) s2 /\ mrel addrc (mC m0) s2 /\ Rz s2.

Definition SIMSCm (R : regset) (v : Int.int) (s2 : MPrivMachine) : Prop :=
  R PC = Vptr bmain (Ptrofs.repr 4) /\ PostCav R v (redR (Jalr 0 1 0) (redR (Addi 10 11 0) (reduce (getMachine (mpbase s2))))).

Ltac pcstepM H := eapply (pc_nx Hp); [ repeat (rewrite PCupd by discriminate); exact H | lia | lia ].

Section R1.
Variable R : regset.
Hypothesis HR : R PC = Vptr bmain (Ptrofs.repr 4).
Variable v : Int.int.
Hypothesis Hv : Int.eq v Int.mone = false.

Lemma CmPC7 : Cm7 R v PC = Vptr bmain (Ptrofs.repr 6). Proof. unfold Cm7. rewrite Pregmap.gss. exact (CX1_6 Hp R HR). Qed.
Lemma CmPC8 : Cm8 R v PC = Vptr bmain (Ptrofs.repr 7). Proof. unfold Cm8. pcstepM CmPC7. Qed.
Lemma CmPC9 : Cm9 R v PC = Vptr bmain (Ptrofs.repr 8). Proof. unfold Cm9. pcstepM CmPC8. Qed.
Lemma CmPC10 : Cm10 R v PC = Vptr bmain (Ptrofs.repr 9). Proof. unfold Cm10. pcstepM CmPC9. Qed.
Lemma CmPC11 : Cm11 R v PC = Vptr bmain (Ptrofs.repr 10). Proof. unfold Cm11. pcstepM CmPC10. Qed.
Lemma CmPC12 : Cm12 R v PC = Vptr bmain (Ptrofs.repr 11). Proof. unfold Cm12. pcstepM CmPC11. Qed.

Lemma CmX10_7 : Cm7 R v (IR X10) = Vint v.
Proof. unfold Cm7. rewrite Pregmap.gso by discriminate. cbn [set_pair]. rewrite Pregmap.gss. reflexivity. Qed.
Lemma CmX10_8 : Cm8 R v (IR X10) = Vint v.
Proof. unfold Cm8, nextinstr. rewrite Pregmap.gso by discriminate. rewrite Pregmap.gso by discriminate. exact CmX10_7. Qed.
Lemma CmX31_8 : Cm8 R v (IR X31) = Vint nm1. Proof. reflexivity. Qed.
Lemma CmX10_10 : Cm10 R v (IR X10) = Vint v.
Proof. unfold Cm10, nextinstr, Cm9, Cm8, nextinstr. repeat (rewrite Pregmap.gso by discriminate). exact CmX10_7. Qed.
Lemma CmX10_11 : Cm11 R v (IR X10) = Vint v.
Proof. unfold Cm11, nextinstr. repeat (rewrite Pregmap.gso by discriminate). exact CmX10_10. Qed.

Lemma csm6 : exec_instr (ge Hp) (fmain Hp) (Paddiw X31 X0 (Int.repr (-1))) (Cm7 R v) (mC m0) = Next (Cm8 R v) (mC m0). Proof. reflexivity. Qed.
Lemma chm6 : ops_ok (ge Hp) addrc symtab (Cm7 R v) (Paddiw X31 X0 (Int.repr (-1))). Proof. cbn [ops_ok]. exists Int.zero. reflexivity. Qed.
Lemma chm7 : ops_ok (ge Hp) addrc symtab (Cm8 R v) (Pbeqw (X X10) (X X31) 2%positive).
Proof. cbn [ops_ok]. split; [exists v; exact CmX10_8 | exists nm1; exact CmX31_8]. Qed.
Lemma csm7 : exec_instr (ge Hp) (fmain Hp) (Pbeqw (X X10) (X X31) 2%positive) (Cm8 R v) (mC m0) = Next (Cm9 R v) (mC m0).
Proof.
  cbn [exec_instr]. change ((Cm8 R v) ## (X X10)) with (Cm8 R v (IR X10)). change ((Cm8 R v) ## (X X31)) with (Cm8 R v (IR X31)).
  rewrite CmX10_8, CmX31_8.
  assert (E: Val.cmpu_bool (Mem.valid_pointer (mC m0)) Ceq (Vint v) (Vint nm1) = Some false).
  { cbn [Val.cmpu_bool]. f_equal. unfold Int.cmpu. rewrite nm1_mone. exact Hv. }
  rewrite E. unfold eval_branch. reflexivity.
Qed.
Lemma chm8 : ops_ok (ge Hp) addrc symtab (Cm9 R v) (Pluiw X11 (Int.repr 65554)). Proof. cbn [ops_ok]. exact I. Qed.
Lemma csm8 : exec_instr (ge Hp) (fmain Hp) (Pluiw X11 (Int.repr 65554)) (Cm9 R v) (mC m0) = Next (Cm10 R v) (mC m0). Proof. reflexivity. Qed.
Lemma chm9 : ops_ok (ge Hp) addrc symtab (Cm10 R v) (Paddiw X11 (X X11) (Int.repr 12)).
Proof. cbn [ops_ok]. exists (Int.shl (Int.repr 65554) (Int.repr 12)). reflexivity. Qed.
Lemma csm9 : exec_instr (ge Hp) (fmain Hp) (Paddiw X11 (X X11) (Int.repr 12)) (Cm10 R v) (mC m0) = Next (Cm11 R v) (mC m0). Proof. reflexivity. Qed.
Lemma chm10 : ops_ok (ge Hp) addrc symtab (Cm11 R v) (Pslliw X12 (X X10) (Int.repr 16)).
Proof. cbn [ops_ok]. split; [exists v; exact CmX10_11 | vm_compute; reflexivity]. Qed.
Lemma csm10 : exec_instr (ge Hp) (fmain Hp) (Pslliw X12 (X X10) (Int.repr 16)) (Cm11 R v) (mC m0) = Next (Cm12 R v) (mC m0).
Proof. cbn [exec_instr]. change ((Cm11 R v) ## (X X10)) with (Cm11 R v (IR X10)). rewrite CmX10_11. reflexivity. Qed.

Definition LICM : list (list InstructionI) := [ [Addi 31 0 (-1)]; [Beq 10 31 20]; [Lui 11 268509184]; [Addi 11 11 12]; [Slli 12 10 16] ].
Definition LLCM : list (Memory.Mem.mem * W * list InstructionI) :=
  [ (mC m0, ZToReg 0, [Addi 31 0 (-1)]); (mC m0, ZToReg 0, [Beq 10 31 20]); (mC m0, ZToReg 0, [Lui 11 268509184]);
    (mC m0, ZToReg 0, [Addi 11 11 12]); (mC m0, ZToReg 0, [Slli 12 10 16]) ].

Theorem msg_seg :
  forall s, Rz s -> srel addrc (Cm7 R v) s -> mrel addrc (mC m0) s -> stepsSegsCZ addrc (toSegs LLCM) s (PostCm R v).
Proof.
  destruct (T8Consumer.Consumer_main_link_hyps Hp) as (ls & L & HLay & _ & Ha0 & Hlen & Hrange).
  pose proof (sxosC Hp ls HLay Ha0 Hrange Hlen) as sx.
  intros s Hz S0 M0.
  vm_compute in HLay. injection HLay as Hls. subst ls.
  unfold LLCM, toSegs. cbn [map app fst snd].
  refine (sx 6 (Cm7 R v) (mC m0) (Paddiw X31 X0 (Int.repr (-1))) _ (Cm8 R v) (mC m0) _ (PostCm R v) CmPC7 ltac:(lia) eq_refl (or_introl chm6)
            ltac:(vm_compute; reflexivity) csm6 _ s Hz S0 M0).
  intros s1 Hz1 S1 M1.
  refine (sx 7 (Cm8 R v) (mC m0) (Pbeqw (X X10) (X X31) 2%positive) _ (Cm9 R v) (mC m0) _ (PostCm R v) CmPC8 ltac:(lia) eq_refl (or_introl chm7)
            ltac:(vm_compute; reflexivity) csm7 _ s1 Hz1 S1 M1).
  intros s2 Hz2 S2 M2.
  refine (sx 8 (Cm9 R v) (mC m0) (Pluiw X11 (Int.repr 65554)) _ (Cm10 R v) (mC m0) _ (PostCm R v) CmPC9 ltac:(lia) eq_refl (or_introl chm8)
            ltac:(vm_compute; reflexivity) csm8 _ s2 Hz2 S2 M2).
  intros s3 Hz3 S3 M3.
  refine (sx 9 (Cm10 R v) (mC m0) (Paddiw X11 (X X11) (Int.repr 12)) _ (Cm11 R v) (mC m0) _ (PostCm R v) CmPC10 ltac:(lia) eq_refl (or_introl chm9)
            ltac:(vm_compute; reflexivity) csm9 _ s3 Hz3 S3 M3).
  intros s4 Hz4 S4 M4.
  refine (sx 10 (Cm11 R v) (mC m0) (Pslliw X12 (X X10) (Int.repr 16)) _ (Cm12 R v) (mC m0) _ (PostCm R v) CmPC11 ltac:(lia) eq_refl (or_introl chm10)
            ltac:(vm_compute; reflexivity) csm10 _ s4 Hz4 S4 M4).
  intros s5 Hz5 S5 M5. exact (conj S5 (conj M5 Hz5)).
Qed.

(** L'état de riscv-coq après les cinq instructions, écrit avec les mêmes opérations que [T8Sim.step_addi], [T8Sim.step_beq] (branche non prise),
    [T8Link.step_lui], [T8Link.step_slli] : [sw_state u] est l'état où le [sw] vers le port est la prochaine instruction. *)
Definition sw_state (u : st) : st :=
  let s1 := adv (setr u 31 (Utility.add (getr u 0) (ZToReg (-1)))) in
  let s2 := adv s1 in
  let s3 := adv (setr s2 11 (ZToReg 268509184)) in
  let s4 := adv (setr s3 11 (Utility.add (getr s3 11) (ZToReg 12))) in
  adv (setr s4 12 (Utility.sll (getr s4 10) 16)).

Lemma getr_adv_setr_other (s : st) r r' w : r <> 0 -> r' <> r -> getr (adv (setr s r w)) r' = getr s r'.
Proof.
  intros H H'. unfold getr, setr, adv.
  replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact H).
  cbn [regs]. replace (r' =? r) with false by (symmetry; apply Z.eqb_neq; exact H'). reflexivity.
Qed.

Lemma getr_adv_setr_same (s : st) r w : r <> 0 -> getr (adv (setr s r w)) r = w.
Proof.
  intros H. unfold getr, setr, adv.
  replace (r =? 0) with false by (symmetry; apply Z.eqb_neq; exact H).
  cbn [regs]. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma reg_ne_mone (w : Int.int) (Hw : Int.eq w Int.mone = false) :
  Utility.reg_eqb (ZToReg (Int.unsigned w) : W) (Utility.add (ZToReg 0 : W) (ZToReg (-1))) = false.
Proof.
  assert (E0 : Utility.add (ZToReg 0 : W) (ZToReg (-1)) = ZToReg (-1)) by (vm_compute; reflexivity).
  rewrite E0.
  destruct (Utility.reg_eqb (ZToReg (Int.unsigned w) : W) (ZToReg (-1))) eqn:E; [|reflexivity]. exfalso.
  pose proof (proj1 (Zmod.eqb_eq _ _) E) as Q. apply (f_equal Zmod.unsigned) in Q. rewrite !unsigned_zreg in Q.
  pose proof (Int.unsigned_range w) as Hr.
  assert (Hm : Int.modulus = 4294967296) by reflexivity. rewrite Hm in Hr.
  rewrite Z.mod_small in Q by (unfold M32; lia).
  change ((-1) mod M32) with 4294967295 in Q.
  assert (Hu : Int.unsigned w = Int.unsigned Int.mone) by (rewrite Int.unsigned_mone, Hm; lia).
  unfold Int.eq in Hw. destruct (Coqlib.zeq (Int.unsigned w) (Int.unsigned Int.mone)) as [e|n]; [discriminate Hw | exact (n Hu)].
Qed.

Theorem msg_sim :
  forall s, Rz s -> srel addrc (Cm7 R v) s -> mrel addrc (mC m0) s -> PostCm R v (sw_state s).
Proof.
  intros s Hz S0 M0.
  pose proof (msg_seg s Hz S0 M0) as H.
  unfold LLCM, toSegs in H. cbn [ListDef.map List.map fst snd stepsSegsCZ stepsEcZ app] in H.
  rewrite step_addi in H. cbv beta in H.
  assert (Hx10 : getr s 10 = ZToReg (Int.unsigned v)).
  { destruct S0 as (Rl & _). exact (rel_get0 (Cm7 R v) s Rl X10 v CmX10_7). }
  assert (Hcon : forall c : bool, c = Utility.reg_eqb (getr (adv (setr s 31 (Utility.add (getr s 0) (ZToReg (-1))))) 10) (getr (adv (setr s 31 (Utility.add (getr s 0) (ZToReg (-1))))) 31) -> c = false).
  { intros c Ec. rewrite Ec. rewrite getr_adv_setr_other by lia. rewrite getr_adv_setr_same by lia. rewrite Hx10. exact (reg_ne_mone v Hv). }
  rewrite step_beq in H.
  - lazymatch type of H with context [ if ?c then _ else _ ] => destruct c eqn:Eb end.
    + exfalso. pose proof (Hcon true (eq_sym Eb)) as Ef. discriminate Ef.
    + rewrite step_lui in H. cbv beta in H.
      rewrite step_addi in H. cbv beta in H.
      rewrite step_slli in H. cbv beta in H.
      exact H.
  - intros Ht. pose proof (Hcon true (eq_sym Ht)) as Ef. discriminate Ef.
Qed.

End R1.

(** Le lien avec la reprise : à l'état réduit [u] de la reprise 0x3068 (après [addi a0 a1 0] et [jalr] de retour, a0 = [v] rendu par le noyau),
    [SIMSCm] donne [PostCm] à l'état [sw_state u]. *)
Theorem msg_link (R : regset) (v : Int.int) (Hv : Int.eq v Int.mone = false) (s2 : MPrivMachine) :
  SIMSCm R v s2 ->
  PostCm R v (sw_state (redR (Jalr 0 1 0) (redR (Addi 10 11 0) (reduce (getMachine (mpbase s2)))))).
Proof.
  intros (HR & S0 & M0 & Z0). exact (msg_sim R HR v Hv _ Z0 S0 M0).
Qed.

End MsgSim.

Print Assumptions msg_seg.
Print Assumptions msg_sim.
Print Assumptions msg_link.
