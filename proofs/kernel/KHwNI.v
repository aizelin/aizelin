(** * Non-interférence des lectures et du fetch dans l'exécution du processeur Kami (iso-lectures-fetch).

    [KHwIso.hw_system_iso] porte sur les écritures.  Ici, pour chaque phase utilisateur de l'exécution (de tout bon état
    [GoodI] jusqu'à la trap), [NIPhase g] : si l'on remplace la mémoire de [g] par une mémoire [m2] qui lui est égale sur la
    région du processus courant ([InReg] : son code, sa pile et, pour le consommateur, le port de sortie), toute exécution
    utilisateur depuis [g] a son pendant depuis [g2 = memswap g m2], avec le même journal, les mêmes registres, le même pc,
    les mêmes CSR, et une mémoire encore égale sur tous les octets que la PMP rend accessibles au processus
    ([KernelUserNI.user_phase_ni]).  Rien de ce que le processus lit ou exécute ne dépend de la mémoire hors de sa région,
    donc de celle de l'autre processus.  [hw_system_ni] : toute trace de [p4mm] depuis la mise sous tension est le journal MMIO
    d'une machine dont chaque bon état atteint vérifie [NIPhase]. *)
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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized compiler.GoFlatToRiscv.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import coqutil.Map.OfListWord coqutil.Word.LittleEndianList coqutil.Lift1Prop coqutil.Datatypes.PropSet.
Require Import KImageLayout KImageStat KChain8 KImageBoot KLayout KExist KImageMem KImageEx.
Require Import KImageWords KImageHex KImageHex2 KSafeImg KFinal.
Require Import processor.KernelMT processor.KernelBootRT.
Require Import KReset KRTEmbedQ KChain9.

Open Scope Z_scope.
Local Open Scope list_scope.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Platform.FE310ExtSpec riscv.Platform.MetricLogging riscv.Platform.RiscvMachine.
Require Import Kami.Syntax Kami.Semantics.
Require Import processor.KamiRiscv processor.KamiPrivEnd processor.Consistency.
Require Import processor.KernelXLe processor.KernelUnch processor.KernelIrq processor.KernelIrqRun.
Require Import KHwInv KHwMem KHwIrq KHw KChain10.
Require Import KHwL KIsoMem.

Open Scope Z_scope.
Local Open Scope list_scope.

Require Import KHwIso processor.KernelUserNI.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Open Scope Z_scope.
Local Open Scope list_scope.

Local Notation word := (bits 32).
Local Notation M := (free action result).

Definition NIPhase (g : MPrivMachine) : Prop :=
  exists h : HW, mpcsrs g = of_hw h /\ PmpAny h /\
    forall (m2 : @Interface.map.rep word Init.Byte.byte KCompile.mem32) (P : MPrivMachine -> Prop),
      (forall x : word, InReg (h_pmpcfg0 h) (Zmod.unsigned x) ->
         map.get (RiscvMachine.getMem (getMachine (mpbase g))) x = map.get m2 x) ->
      UT g P -> UT (memswap g m2) (fun t2 => exists t1, P t1 /\ MRel (of_hw h) t1 t2).

Definition GoodN (g : MPrivMachine) : Prop := GoodI g /\ NIPhase g.

Lemma goodN_of g : GoodI g -> GoodN g.
Proof.
  intros HG. refine (conj HG _). destruct HG as [Hg _].
  destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & _).
  exists h0. subst g. cbn [mpcsrs]. refine (conj eq_refl (conj Hpmp _)).
  intros m2 P Hm Hut. exact (user_phase_ni (Hw := eq_refl) h0 (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) m2 P eq_refl Hpmp Hm Hut).
Qed.

Definition SysInvN (s : MPrivMachine) : Prop := runsTo XS s GoodN.

Lemma sysinvN_of s : SysInvI s -> SysInvN s.
Proof.
  intros H. eapply runsToNonDet.runsTo_weaken; [ exact H | ]. intros t Ht. exact (goodN_of t Ht).
Qed.

Definition HInvN (s : MPrivMachine) : Prop :=
  exists s0, XLeM s0 s /\ SysInvN s0 /\ Unch img_mem xs_img2 s0 /\ IrqOff s0.

Theorem hw_system_ni :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 12 15 Hi1 Hi2 img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine),
      KamiLabelSeqR t t' /\ HInvN s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))).
Proof.
  intros t mFinal Hb. destruct (hw_system_iso t mFinal Hb) as (t' & s & H1 & H2 & H3).
  exists t', s. refine (conj H1 (conj _ H3)).
  destruct H2 as (s0 & Hl & HS & HU & HI). exists s0. exact (conj Hl (conj (sysinvN_of s0 HS) (conj HU HI))).
Qed.
