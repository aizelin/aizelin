(** * T8 : le consommateur de bout en bout, du démarrage de l image aux rondes sans message, relié à CompCert (Asm)

    PÉRIMÈTRE ET LIMITES. Ce fichier démontre [consumer_end_to_end] SOUS l hypothèse [Hq] : tout [ecall] de [sys_recv] (états
    [ECONC]) est suivi de [NM] (registre a1 = -1 à la reprise). [Hq] est FAUSSE dès la première reprise réelle : du démarrage de
    l image, le premier [sys_recv] du consommateur rend [msgw 0] et non 0xFFFFFFFF ([T8ConsQ.consumer_first_recv_not_nm]). Donc
    [consumer_end_to_end] est VIDE pour toute exécution réelle (vrai ex falso : [T8ConsEmpty.consumer_Hq_vide]) ; il ne dit rien
    de l exécution réelle du consommateur au-delà de son démarrage. Le chemin avec message ([sw] vers 0x1001200c) n a pas de
    sémantique CompCert ([sw_vint_stuck], docs/t8-plan.md).

    [RXC k R] : l exécution de CompCert (sémantique d [Asm], [T8Run2.runx_ok]) depuis l état initial [rs0], [m0] atteint [R] (à
    l étiquette 9) après [4 + 8 k] pas ([k] tours de boucle sans message). [SIMX k R s] : [RXC k R] et [SIMSC R s] ([T8ConsSimRounds] :
    l état réduit réel à la reprise qui suit [sys_recv] est en relation avec l état de CompCert).
    [consumer_end_to_end] : du démarrage de l image, le noyau atteint le premier état utilisateur du consommateur ; le segment de
    11 pas, l [ecall] de [sys_recv] (contrat du noyau, confinement de la mémoire de CompCert : [T8Conf.confined_cons]) et la reprise
    donnent [PRSC], [NM] et [SIMX 0 Q4 s] ; pour tout [n], [n] rondes réelles ([T8ConsRound.consumer_round_nm_full]) conservent
    [PRSC], [NM] et [SIMX n R s]. Les deux appels externes de CompCert ([sys_recv] rendant 0xFFFFFFFF, [sys_yield]) sont ceux de
    [T8Sem] ([recv_call], [yield_call]). *)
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
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8LinkSegProd2 t8.T8LinkSegProd3 t8.T8LinkStart3 t8.T8LinkSegCons.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).


Require Import t8.T8EcallFirstProdFinal t8.T8ExtConf t8.T8End t8.T8RunsToDet t8.T8EndT t8.T8EcallProd t8.T8EcallFirstProd t8.T8EcallFirstProdBootEnv t8.T8LinkPriv6 t8.T8LinkPriv10 t8.T8LinkPriv11 t8.T8TrapEntry t8.T8EcallStep t8.T8LinkSegMain5 t8.T8LinkConsB t8.T8LinkConsC1 t8.T8LinkConsC2 t8.T8LinkConsC3 t8.T8EcallFirstCons
  t8.T8LinkSegModes t8.T8LinkSegModesC t8.T8LinkSegMain11 t8.T8LinkSegMain12 t8.T8EcallLinkFinal t8.T8KernelSpU.


Require Import t8.T8Sim t8.T8Mem t8.T8Link t8.T8Run2 t8.T8Sem t8.T8Cons t8.T8Consumer t8.T8RoundSim t8.T8RoundSimC t8.T8StepsRed
  t8.T8Rz t8.T8RoundOk t8.T8EcallFirstSimC t8.T8ConsRound t8.T8ConsSimRounds t8.T8LinkConsC3 t8.T8LinkSegMain6 t8.T8LinkSegMain10.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Events compcert.common.Memory
  compcert.common.Globalenvs compcert.riscV.Asm.
Local Open Scope Z_scope.

Lemma runx_ok_appC ge f bf a0 symtab symaddr sv sr rs m n rs1 m1 k rs2 m2 :
  T8Run2.runx_ok ge f bf a0 symtab symaddr sv sr rs m n rs1 m1 ->
  T8Run2.runx_ok ge f bf a0 symtab symaddr sv sr rs1 m1 k rs2 m2 ->
  T8Run2.runx_ok ge f bf a0 symtab symaddr sv sr rs m (n + k) rs2 m2.
Proof.
  intros Ha Hb. revert Hb. induction Ha; intros Hb; cbn [Nat.add]; [exact Hb | (eapply T8Run2.XOS; eauto) | (eapply T8Run2.XOV; eauto) | (eapply T8Run2.XOR; eauto)].
Qed.

Definition RXD (Hp : Archi.ptr64 = false) (m0 : Memory.Mem.mem) (k : nat) (R : regset) : Prop :=
  T8Run2.runx_ok (T8Cons.ge Hp) (T8Cons.fmain Hp) T8Cons.bmain 12312 T8Consumer.symtab T8Cons.symaddr
    T8Cons.stubv T8Cons.stubr T8Cons.rs0 m0 (4 + k * 8)%nat R (T8Cons.mC m0).

Section End.
Variable Hp : Archi.ptr64 = false.
Variable m0 : Memory.Mem.mem.
Variable Hm0 : Genv.init_mem (T8Cons.prog Hp) = Some m0.
Variable Hinst : external_functions_sem = T8Sem.sys_sem.

Local Notation RXC k R := (RXD Hp m0 k R).

Definition SIMX (k : nat) (R : regset) (s : MPrivMachine) : Prop := RXC k R /\ SIMSC Hp m0 R s.

Lemma ext_calls :
  (exists t, external_call T8Cons.ef_recv (Genv.to_senv (T8Cons.ge Hp)) [Vint T8Cons.n0] (T8Cons.mC m0) t (Vint Int.mone) (T8Cons.mC m0)) /\
  (exists t, external_call T8Cons.ef_yield (Genv.to_senv (T8Cons.ge Hp)) [] (T8Cons.mC m0) t Vundef (T8Cons.mC m0)).
Proof.
  split; [eexists; exact (T8Sem.recv_call Hinst _ _ _ _) | exists Events.E0; exact (T8Sem.yield_call Hinst _ _)].
Qed.

Lemma rxc_step (k : nat) (R : regset) (HR : R PC = Vptr T8Cons.bmain (Ptrofs.repr 4)) :
  RXC k R -> RXC (Datatypes.S k) (C12 Hp R).
Proof.
  intros H. unfold RXD in *. destruct ext_calls as ((t1 & H1) & (t2 & H2)).
  pose proof (T8Cons.ctour Hp m0 R HR t1 t2 (ZToReg 0) H1 H2 0%nat (C12 Hp R) (T8Cons.mC m0) ltac:(apply T8Run2.XO0)) as T8.
  pose proof (runx_ok_appC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H T8) as RR.
  replace (4 + Datatypes.S k * 8)%nat with (4 + k * 8 + (8 + 0))%nat by lia. exact RR.
Qed.

Theorem loop_rounds_simx_c cs (Hq : forall sE s, ECONC 0x3064 0x3030 sE s -> NM s) (n : nat) : forall k R s2,
  PRSC cs 0x3068 0x3030 s2 -> NM s2 -> SIMX k R s2 ->
  after_rounds n s2 (fun s => PRSC cs 0x3068 0x3030 s /\ NM s /\ exists R', SIMX (k + n) R' s).
Proof.
  induction n as [|n IH]; intros k R s2 HP HN (HX & HS).
  - rewrite Nat.add_0_r. exact (conj HP (conj HN (ex_intro _ R (conj HX HS)))).
  - cbn [after_rounds]. eapply runsToNonDet.runsTo_weaken; [exact (round_sim_c Hp m0 Hm0 R cs Hq s2 HP HN HS)|].
    intros mid (Hm & Nm & R' & ER & HS'). subst R'.
    pose proof (IH (Datatypes.S k) (C12 Hp R) mid Hm Nm (conj (rxc_step k R (proj1 HS) HX) HS')) as I.
    replace (k + Datatypes.S n)%nat with (Datatypes.S k + n)%nat by lia. exact I.
Qed.

End End.

Theorem consumer_end_to_end (Hp : Archi.ptr64 = false) (m0 : Memory.Mem.mem) (Hm0 : Genv.init_mem (T8Cons.prog Hp) = Some m0)
  (Hinst : external_functions_sem = T8Sem.sys_sem)
  (Hq : forall sE s, ECONC 0x3064 0x3030 sE s -> NM s)
  (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\
    runsToNonDet.runsTo XS s0 (fun s3 => PRSC (cs_of (Wd 0) ctxs_img qs_img) 0x3068 0x3030 s3 /\ NM s3 /\
      exists R, SIMX Hp m0 0 R s3 /\ forall n,
        after_rounds n s3 (fun s => PRSC (cs_of (Wd 0) ctxs_img qs_img) 0x3068 0x3030 s /\ NM s /\ exists R', SIMX Hp m0 n R' s)).
Proof.
  intros Hok DB Hhi s0 Hs0.
  destruct (kernel_switch_first_user mb h Hok DB Hhi s0 Hs0) as (m & mc & h2 & Hs & HD & HR).
  exists m, mc, h2. refine (conj Hs _).
  eapply runsToNonDet.runsTo_trans; [exact HR|].
  intros s1 (curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & Es1 & HD1 & Hpa1 & Huh1 & Hnn1 & Hus1 & Hca1 & Hpp1 & Hab1 & E1 & Hpc1 & Hcfg1 & HDI1).
  subst s1.
  pose proof (UEnv_of_Dyn imgP curp1 ctxs1 qs1 R1 m1 mc1 h21 (stat2_img E_pcode_ex) HD1 Huh1) as HE.
  rewrite Hcfg1 in HE.
  assert (Hpc : RiscvMachine.getPc m1 = pcZ 0x3000) by exact Hpc1.
  assert (Hnpc : RiscvMachine.getNextPc m1 = Utility.add (RiscvMachine.getPc m1) (ZToReg 4)) by exact Hnn1.
  destruct (segment_main_cons m1 cfgP1 h21 mc1 HE eq_refl Hpc Hnpc) as (mp' & s' & Hd & HMC & Hinv & Rp & Hpc' & _ & Hz & Hx1 & Heq).
  assert (Hfet : forall mp0 : MPrivMachine, RiscvMachine.getPc (getMachine (mpbase mp0)) = ZToReg 0x3064 ->
            code_invC (RiscvMachine.getMem m1) (RiscvMachine.getXAddrs m1) mp0 ->
            ufetchable h21 (RiscvMachine.getPc (getMachine (mpbase mp0))) (RiscvMachine.getMem (getMachine (mpbase mp0)))
              (RiscvMachine.getXAddrs (getMachine (mpbase mp0))) (CSRInstruction Ecall) /\
            Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase mp0))) mod 4 = 0)
    by (intros mp0 Hp0 Hi; exact (ufetchable_ecall_cons m1 cfgP1 h21 mp0 HE eq_refl Hi Hp0)).
  eapply runsToNonDet.runsTo_weaken;
    [exact (round_seg_cons (cs_of (Wd 0) ctxs_img qs_img) curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1 Hpa1 Huh1 Hnn1 Hus1 Hca1 Hpp1 Hab1 HDI1 E1 Hcfg1
              11 mp' s' 0x3064 0x3030 Hd HMC Hinv Rp Hz Hpc' Hx1 Hfet)|].
  intros s3 (HP3 & Ec).
  assert (NM3 : NM s3) by exact (Hq _ _ Ec).
  refine (conj HP3 (conj NM3 _)).
  destruct (prsc_regs _ _ _ _ HP3) as (Hpc3 & H13).
  destruct (econc_mC Hp m0 Hm0 _ _ _ _ Ec) as (m2 & mc2 & h22 & E3 & Cy).
  pose proof NM3 as NMc. destruct NMc as (m2' & mc' & h' & E' & Ha).
  assert (E4 : getMachine (mpbase s3) = m2) by (rewrite E3; reflexivity).
  assert (Em : m2 = m2') by (rewrite E3 in E'; exact (f_equal (fun x => getMachine (mpbase x)) E')).
  subst m2'.
  assert (Hm : getReg (RiscvMachine.getRegs m2) 11 = ZToReg (Int.unsigned Int.mone)) by (rewrite Ha; vm_compute; reflexivity).
  rewrite Hm in Cy. rewrite Heq in Cy.
  destruct (cons_ecall_sim_real Hp m0 Hm0 m1 _ _ h21 HE Hpc Int.mone) as (_ & Hs1).
  pose proof (Hs1 (reduce m2) Cy) as Hf.
  rewrite (step_redS_one (Addi 10 11 0) (reduce m2) _ I) in Hf. cbv beta in Hf.
  change (redS (Addi 10 11 0) (reduce m2)) with (redR (Addi 10 11 0) (reduce m2)) in Hf.
  assert (HB1 : getr (redR (Addi 10 11 0) (reduce m2)) 1 = ZToReg 0x3030).
  { rewrite x1_addi10. rewrite E4 in H13. exact H13. }
  rewrite (step_jalr_redRC _ 0x3030 (or_introl eq_refl) HB1) in Hf.
  assert (HX0 : RXD Hp m0 0 T8Cons.Q4)
    by exact (T8Cons.cprelude Hp m0 Hm0 0%nat T8Cons.Q4 (T8Cons.mC m0) ltac:(apply T8Run2.XO0)).
  assert (HS0 : SIMSC Hp m0 T8Cons.Q4 s3) by exact (simsc_of Hp m0 T8Cons.Q4 s3 m2 ltac:(rewrite E3; reflexivity) (T8Cons.PC4 Hp) Hf).
  exists T8Cons.Q4. refine (conj (conj HX0 HS0) _).
  intros n. exact (loop_rounds_simx_c Hp m0 Hm0 Hinst _ Hq n 0%nat T8Cons.Q4 s3 HP3 NM3 (conj HX0 HS0)).
Qed.

Print Assumptions consumer_end_to_end.
