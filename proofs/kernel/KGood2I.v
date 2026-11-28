(** * Interruptions, phase 2, lot L1 : l invariant [Good2I] et [CtxAllI].

    Une interruption de [p0] enregistre dans son contexte (slot 32) le pc utilisateur non retiré : ce pc n est plus un
    point sain [USt3], d où [CtxAllI] (point sain exigé seulement pour les processus [q <> p0], configuration PMP du
    pc exigée pour tous).  Tant que [p0] n a pas repris, l invariant porte l exécution interrompue ([Pending] : un
    nœud [u] de [UT], l instantané [cs0] des CSR, mémoire de [p0], adresses exécutables et trace conservées depuis
    l interruption) ; à la reprise, [ResumeRel u r cs0] est exactement l hypothèse de [KIrqTransport.ut_resume] et
    [resume_UT] la livre. *)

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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7 KTrapG.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelConf processor.KernelConf2 processor.KernelUserNI processor.KernelPhase processor.KernelUser.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Utility.runsToNonDet riscv.Spec.Machine riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import coqutil.Map.Interface.
Require Import KChain8 KUCon KUtCsr KUtRel KIrqTransport.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

Section GoodI.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).
  Local Notation slot ctxs q k := (nth (36 * q + k) ctxs (bits.of_Z 32 0)).

  (** Contextes sauvés : point sain pour tout [q <> p0], configuration du pc pour tous. *)
  Definition CtxAllI (npn p0 : nat) (ctxs : list word) : Prop :=
    (forall q, (q < npn)%nat -> q <> p0 -> USt3 (slot ctxs q 32) (slot ctxs q 1) (slot ctxs q 8)) /\
    (forall q, (q < npn)%nat -> PcCfg (nth (36 * q) ctxs (bits.of_Z 32 0)) (slot ctxs q 32)).

  Lemma CtxAll_CtxAllI npn p0 ctxs : CtxAll npn ctxs -> CtxAllI npn p0 ctxs.
  Proof. intros (HA & HB). exact (conj (fun q Hq _ => HA q Hq) HB). Qed.

  Lemma CtxAllI_CtxAll npn p0 ctxs :
    CtxAllI npn p0 ctxs -> (p0 < npn)%nat -> USt3 (slot ctxs p0 32) (slot ctxs p0 1) (slot ctxs p0 8) -> CtxAll npn ctxs.
  Proof.
    intros (HA & HB) Hp Hu. refine (conj (fun q Hq => _) HB).
    destruct (Nat.eq_dec q p0) as [-> | Hne]; [exact Hu | exact (HA q Hq Hne)].
  Qed.

  Lemma CtxAllI_CtxCfg npn p0 ctxs : CtxAllI npn p0 ctxs -> (forall q, (q < npn)%nat -> PcCfg (nth (36 * q) ctxs (bits.of_Z 32 0)) (slot ctxs q 32)).
  Proof. intros (_ & HB). exact HB. Qed.

  (** L interruption de [p0] : [u] est l état utilisateur interrompu (nœud de [UT]), [cs0] ses CSR (région accessible
      [Acc cs0]), [ctxs] le contexte sauvé de [p0] (pc et registres de [u]) ; [m0] est la mémoire courante, dont la
      région accessible, les adresses exécutables et la trace sont celles de [u]. *)
  Definition Pending (p0 : nat) (ctxs : list word) (m0 : RiscvMachine.RiscvMachine) (u : MPrivMachine) (cs0 : PrivRegs)
    (Pu : MPrivMachine -> Prop) : Prop :=
    mpmode u = User /\ UT u Pu /\ pmpsame (mpcsrs u) cs0 /\
    RiscvMachine.getPc (getMachine (mpbase u)) = ZToReg (Z.land (Zmod.unsigned (slot ctxs p0 32)) (-4)) /\
    (forall r, In r save_regs -> getReg (RiscvMachine.getRegs (getMachine (mpbase u))) r = slot ctxs p0 (Z.to_nat r)) /\
    RiscvMachine.getNextPc (getMachine (mpbase u)) = Zmod.add (RiscvMachine.getPc (getMachine (mpbase u))) (bits.of_Z 32 4) /\
    RiscvMachine.getTrace (getMachine (mpbase u)) = RiscvMachine.getTrace m0 /\
    XEq (RiscvMachine.getXAddrs (getMachine (mpbase u))) (RiscvMachine.getXAddrs m0) /\
    (forall x, Acc cs0 x -> map.get (RiscvMachine.getMem (getMachine (mpbase u))) x = map.get (RiscvMachine.getMem m0) x).

  (** À la reprise de [p0] dans l état [r] : l hypothèse de [ut_resume] sur les CSR, le mode, les registres et le pc. *)
  Definition ResumeRel (u r : MPrivMachine) : Prop :=
    mpmode r = User /\ CsrRel (mpcsrs u) (mpcsrs r) /\
    RiscvMachine.getRegs (getMachine (mpbase u)) = RiscvMachine.getRegs (getMachine (mpbase r)) /\
    RiscvMachine.getPc (getMachine (mpbase u)) = RiscvMachine.getPc (getMachine (mpbase r)) /\
    RiscvMachine.getNextPc (getMachine (mpbase u)) = RiscvMachine.getNextPc (getMachine (mpbase r)).

  (** Livraison de [UT] à la reprise : [ut_resume] sur [Pending] et [ResumeRel]. *)
  Theorem resume_UT p0 ctxs (u r : MPrivMachine) cs0 Pu :
    Pending p0 ctxs (getMachine (mpbase r)) u cs0 Pu -> ResumeRel u r ->
    UT r (fun t2 => exists t1', (exists t1, Pu t1 /\ MRel cs0 t1 t1') /\
          RelS (RiscvMachine.getLog (getMachine (mpbase u))) (RiscvMachine.getLog (getMachine (mpbase r))) t1' t2).
  Proof.
    intros (Hu & HUT & Hs & _ & _ & _ & Htr & Hxa & HM) (Hr & Hc & Hrg & Hpc & Hnpc).
    exact (ut_resume cs0 u r Pu HUT Hu Hr Hc Hs Hrg Hpc Hnpc Htr Hxa HM).
  Qed.

  (** [Good2I] : un bon état au sens de [Good2], ou un état de phase d un processus [curp <> p0] pendant que [p0]
      est interrompu (point sain pour le pc courant), ou la reprise de [p0] elle-même. *)
  Definition GoodI (P : Params) (s : MPrivMachine) : Prop :=
    exists p0 curp ctxs qs R m0 mc0 h0 u cs0 Pu,
      s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn P curp ctxs qs R m0 mc0 h0 /\
      PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
      RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
      (p0 < pr_npn P)%nat /\ CtxAllI (pr_npn P) p0 ctxs /\ PmpPc (RiscvMachine.getPc m0) h0 /\
      Pending p0 ctxs m0 u cs0 Pu /\
      ((W2N curp <> p0 /\ USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8)) \/
       (W2N curp = p0 /\ ResumeRel u s)).

  Definition Good2I (P : Params) (s : MPrivMachine) : Prop := Good2 P s \/ GoodI P s.

  Lemma Good2_Good2I P s : Good2 P s -> Good2I P s.
  Proof. intros H. left. exact H. Qed.

  Lemma Good2I_user P s : Good2I P s -> mpmode s = User.
  Proof.
    intros [(curp & ctxs & qs & R & m0 & mc0 & h0 & -> & _) | (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & Pu & -> & _)]; reflexivity.
  Qed.
End GoodI.
