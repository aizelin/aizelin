(** * Interruptions, phase 2, (c2) point (2) : l'invariant [QQO], le lien « pc, x11, journal » de l'état interrompu.

    CONCEPTION.
    [PuB hu u] ([KGoodIB]) dit que la phase restante de l'état interrompu [u] s'arrête sur un trap avec le journal
    [phase_log (pc u) (regs u) (log u)] ; c'est faux dès que la phase écrit au port (consommateur : le [sw] de 0x3044),
    car [phase_log] ne connaît que 0x3068.  Pour le consommateur, le journal final depuis [u] est [flogPc] ([KUConPc]).
      [plogO u]        := flogPc (unsigned (pc u)) (regs u) (log u) ;
      [PuO hu u t]     := mode t = Machine /\ TrapAny (plogO u) hu t ;
      [PendingO]       := [PendingB] dont la clause « UT u (PuB hu u) » devient « UT u (PuO hu u) » ;
      [IBBodyO], [GoodIBnLO], [GoodIBrLO], [GoodIOO] : copies de [IBBody], [GoodIBnL], [GoodIBrL], [GoodIOL] avec [PendingO] ;
      [QQO cs s]       := GoodOffCL cs s \/ GoodIOO cs s   (comme [QQL]).
    Énoncés prouvés ici :
      [UT_PuO_cpc]      : établissement du lien en un nœud [u] de pc [n] avec [CPcSt n regs] : [UT u (PuO hu u)]
                          (par [user_ut_cpc], sans journal de phase ni [IrqOff]) ;
      [plogO_phase_log] : hors des pc « intermédiaires » [MidPc], [plogO u] = [phase_log …], donc [PuO = PuB] ([PuO_PuB]) ;
      [pendingO_of_B]   : [PendingB] + [~ MidPc (pc u)] -> [PendingO] ; [qqo_of_qql_nomid] : [QQL] sans nœud intermédiaire
                          est [QQO] (rétro-compatibilité ; les états de [KStepIG] sans MMIO restent couverts).
    CE QU'IL RESTE (non fait ici, voir la note du 31e relais).
    (a) Conservation par la phase, [phase_isoO] : [QQL]-like -> [PreM (QQO ..)].  Les six sites qui produisent le nœud [u]
        appellent [UT_PuB_node] ([KStepIC] 132, [KStepID] 254, [KStepIE] 117, [KStepIF] 349 et 428, [KStepIG] 396 et 481) ;
        il faut les reprendre avec [UT_PuO_cpc] sous [UT_XSI_PCNALHL] ([KUConLog]) au lieu de [UT_XSI_TAULHQ] (qui exige
        [NoMMIO] et [LogSame]) : le nœud [u] n'a plus [LogSame s0 u], seulement [LExt] et [UT_node_log].
        Les clauses [ut_resumeC … (PuB hu u)] (KStepIB 64, KStepID 111, KStepIF 206, KStepIG 246) sont génériques en [P] : OK.
    (b) La reprise : l'état repris [r] a le pc/registres de [u] (ResumeRelB) : le prochain nœud de départ n'est plus de
        la classe [USt3] (pc 0x3000, 0x3068, 0x3078) mais [USt3 \/ CPcSt] : [Good2L]/[Good2LAr] sont à élargir (point (3)).
    (c) Point (3) : [Auto] indexé par [k] (les [ctxw …32] des processus non courants valent un pc quelconque de boucle).
    (d) Point (4) : [SysInvQO], [HInvQO], [hw_system_Q_out] calqués sur [KStepIG] et [KServed.hw_served] sans [IrqOff],
        avec [hw_out] du journal (C6/C7) : exigent (a)–(c). *)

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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7 KTrapG.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys processor.KernelUserNI processor.KernelUnch processor.KernelUSysR.
Require Import KChain9 KStepIA KIrqCycle KNodeInv KUserAl KNodeInvA KLoopI KSafeGI KTrapAnyR KDynBC KStepIAA KExitCsr KSiteExt.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.
Require Import coqutil.Map.Interface.
Require Import KChain8 KUCon KUtCsr KUtRel KUtRelC KIrqTransport KIrqTransportC KGood2I KSafeGOI KXProg KCfgInj.
Require Import processor.KernelPmpSnip processor.KernelPmpProc.
Require Import KImageStat KImageEx KImageHex KImageHex2 KReset KHwInvI KStepIF KUConPc KNodeInvL KIrqPend KGoodIB.
Require Import compiler.MMIO bedrock2.FE310CSemantics coqutil.Map.SortedListZ.
Require Import processor.KernelUProd.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).

Section IGO.
  Context {UC : UCon}.
  Local Notation Regs u := (RiscvMachine.getRegs (getMachine (mpbase u))).
  Local Notation Pc u := (RiscvMachine.getPc (getMachine (mpbase u))).
  Local Notation Lg u := (RiscvMachine.getLog (getMachine (mpbase u))).
  Local Notation NPc_ u := (RiscvMachine.getNextPc (getMachine (mpbase u))).

  Definition plogO (u : MPrivMachine) : list LogItem := flogPc (Zmod.unsigned (Pc u)) (Regs u) (Lg u).

  Definition PuO (hu : HW) (u : MPrivMachine) : MPrivMachine -> Prop :=
    fun t => mpmode t = Machine /\ TrapAnyG (@site UC) (plogO u) hu t.

  (** Les pc de la phase du consommateur où [flogPc] diffère de [phase_log]. *)
  Definition MidPc (n : Z) : Prop :=
    n = 0x306c \/ n = 0x3030 \/ n = 0x3034 \/ n = 0x3038 \/ n = 0x303c \/ n = 0x3040 \/ n = 0x3044 \/ n = 0x3048.

  Lemma plogO_phase_log u : ~ MidPc (Zmod.unsigned (Pc u)) -> plogO u = phase_log (Pc u) (Regs u) (Lg u).
  Proof.
    intros Hn. unfold plogO, flogPc, phase_log.
    assert (Hz : Zmod.unsigned (pcZ 0x3068 : word) = 0x3068).
    { unfold pcZ. rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia). reflexivity. }
    assert (Hb : Utility.reg_eqb (Pc u) (pcZ 0x3068) = Z.eqb (Zmod.unsigned (Pc u)) 0x3068).
    { cbv [Utility.reg_eqb MkMachineWidth.MachineWidth_XLEN].
      destruct (Zmod.eqb (Pc u) (pcZ 0x3068)) eqn:E.
      - apply Zmod.eqb_eq in E. rewrite E, Hz. symmetry. apply Z.eqb_refl.
      - symmetry. apply Z.eqb_neq. intros H.
        assert (H0 : Pc u = pcZ 0x3068) by (apply Zmod.unsigned_inj; rewrite H, Hz; reflexivity).
        rewrite H0, Zmod.eqb_refl in E. discriminate. }
    rewrite Hb.
    destruct (Z.eqb (Zmod.unsigned (Pc u)) 0x3068) eqn:E.
    - reflexivity.
    - 
      unfold MidPc in Hn.
      destruct (Z.eqb (Zmod.unsigned (Pc u)) 0x306c) eqn:E1; [apply Z.eqb_eq in E1; exfalso; apply Hn; lia|].
      destruct (Z.eqb (Zmod.unsigned (Pc u)) 0x3030) eqn:E2; [apply Z.eqb_eq in E2; exfalso; apply Hn; lia|].
      destruct (Z.eqb (Zmod.unsigned (Pc u)) 0x3034) eqn:E3; [apply Z.eqb_eq in E3; exfalso; apply Hn; lia|].
      destruct (Z.eqb (Zmod.unsigned (Pc u)) 0x3038) eqn:E4; [apply Z.eqb_eq in E4; exfalso; apply Hn; lia|].
      destruct (Z.eqb (Zmod.unsigned (Pc u)) 0x303c) eqn:E5; [apply Z.eqb_eq in E5; exfalso; apply Hn; lia|].
      destruct (Z.eqb (Zmod.unsigned (Pc u)) 0x3040) eqn:E6; [apply Z.eqb_eq in E6; exfalso; apply Hn; lia|].
      destruct (Z.eqb (Zmod.unsigned (Pc u)) 0x3044) eqn:E7; [apply Z.eqb_eq in E7; exfalso; apply Hn; lia|].
      destruct (Z.eqb (Zmod.unsigned (Pc u)) 0x3048) eqn:E8; [apply Z.eqb_eq in E8; exfalso; apply Hn; lia|].
      cbn [orb]. reflexivity.
  Qed.

  Lemma PuO_PuB hu u : ~ MidPc (Zmod.unsigned (Pc u)) -> forall t, PuO hu u t <-> PuB hu u t.
  Proof.
    intros Hn t. unfold PuO, PuB. rewrite (plogO_phase_log u Hn). reflexivity.
  Qed.

  (** [PendingB] avec le lien : seule la clause [UT u (PuB hu u)] change. *)
  Definition PendingO (p0 : nat) (ctxs : list word) (m0 : RiscvMachine.RiscvMachine) (u : MPrivMachine) (cs0 : PrivRegs) (hu : HW) : Prop :=
    mpmode u = User /\ mpcsrs u = of_hw hu /\ UT u (PuO hu u) /\ pmpsame (mpcsrs u) cs0 /\
    Pc u = ZToReg (Z.land (Zmod.unsigned (nth (36 * p0 + 32) ctxs (bits.of_Z 32 0))) (-4)) /\
    (forall r, In r save_regs -> getReg (Regs u) r = nth (36 * p0 + Z.to_nat r) ctxs (bits.of_Z 32 0)) /\
    NPc_ u = Zmod.add (Pc u) (bits.of_Z 32 4) /\
    (forall a, In a (RiscvMachine.getXAddrs (getMachine (mpbase u))) -> Acc cs0 a -> XProg a) /\
    (forall x, Acc cs0 x -> map.get (RiscvMachine.getMem (getMachine (mpbase u))) x = map.get (RiscvMachine.getMem m0) x) /\
    PmpC (cfg_of_snip (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0)))) hu /\
    getReg (Regs u) 2 = nth (36 * p0 + 2) ctxs (bits.of_Z 32 0).

  Lemma pendingO_of_B p0 ctxs m0 u cs0 hu : PendingB p0 ctxs m0 u cs0 hu -> ~ MidPc (Zmod.unsigned (Pc u)) -> PendingO p0 ctxs m0 u cs0 hu.
  Proof.
    intros (H1 & H2 & H3 & H4) Hn.
    refine (conj H1 (conj H2 (conj _ H4))).
    unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact H3|].
    intros t Ht. exact (proj2 (PuO_PuB hu u Hn t) Ht).
  Qed.

  (** �tablissement du lien en un n�ud [u] de la phase du consommateur : [user_ut_cpc] donne directement [UT u (PuO hu u)]. *)
  Lemma UT_PuO_cpc (Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c)) (Hsite : forall pcE r, TrapSite pcE r -> @site UC pcE r) n regs mem xa lg hu (u : MPrivMachine) :
    Zmod.unsigned (pcZ n : word) = n -> UEnv (h_pmpcfg0 hu) mem xa hu -> h_pmpcfg0 hu = cfgP1 -> CPcSt n regs ->
    USt (pcZ n) regs mem xa lg hu u -> UT u (PuO hu u).
  Proof.
    intros Hz HE Hc Hcp Hust.
    pose proof Hust as (_ & m & mc & -> & Hpc & _ & Hr & _ & _ & Hl).
    assert (Hp : plogO (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw hu) User) = flogPc n regs lg).
    { change (flogPc (Zmod.unsigned (RiscvMachine.getPc m)) (RiscvMachine.getRegs m) (RiscvMachine.getLog m) = flogPc n regs lg).
      rewrite Hpc, Hr, Hl. unfold pcZ in Hz |- *. rewrite Hz. reflexivity. }
    pose proof (user_ut_cpc Hled regs n mem xa lg hu HE Hc Hcp _ Hust) as HU. unfold UT in *.
    eapply runsToNonDet.runsTo_weaken; [exact HU|].
    intros t (HTA & _). rewrite <- Hp in HTA.
    destruct HTA as (m' & mc' & HS & pcE & Hp1 & Hs & Hcf & He & Hl').
    refine (conj _ (ex_intro _ m' (ex_intro _ mc' (conj HS _)))).
    { destruct HS as (cause & info & mach' & mc'' & _ & _ & _ & _ & _ & Ht & _). rewrite Ht. reflexivity. }
    exists pcE. exact (conj Hp1 (conj (Hsite _ _ Hs) (conj Hcf (conj He Hl')))).
  Qed.

  Definition IBBodyO (P : Params) (s : MPrivMachine) (p0 : nat) (curp : word) (ctxs : list word)
    (qs : list (list word * list word)) R (m0 : RiscvMachine.RiscvMachine) mc0 (h0 : HW) (u : MPrivMachine) (cs0 : PrivRegs) (hu : HW) : Prop :=
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn P curp ctxs qs R m0 mc0 h0 /\
    PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
    RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
    (p0 < pr_npn P)%nat /\ CtxAllI (pr_npn P) p0 ctxs /\ CfgInj (pr_npn P) ctxs /\
    PendingO p0 ctxs m0 u cs0 hu /\ CsrKeep (of_hw hu) (of_hw h0) /\ r_meie (of_hw h0) = 0.

  Lemma ibbodyO_of_B P s p0 curp ctxs qs R m0 mc0 h0 u cs0 hu :
    IBBody P s p0 curp ctxs qs R m0 mc0 h0 u cs0 hu -> ~ MidPc (Zmod.unsigned (Pc u)) ->
    IBBodyO P s p0 curp ctxs qs R m0 mc0 h0 u cs0 hu.
  Proof.
    intros (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11) Hn.
    exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A8
      (conj (pendingO_of_B _ _ _ _ _ _ A9 Hn) (conj A10 A11)))))))))).
  Qed.

  Definition GoodIBnLO (P : Params) (cs : CS) (s : MPrivMachine) : Prop :=
    exists p0 curp ctxs qs R m0 mc0 h0 u cs0 hu,
      IBBodyO P s p0 curp ctxs qs R m0 mc0 h0 u cs0 hu /\ W2N curp <> p0 /\
      (@ust UC) (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) /\
      PmpPc (RiscvMachine.getPc m0) h0 /\ AbsRun P cs (cs_of curp ctxs qs).

  Definition GoodIBrLO (P : Params) (cs : CS) (s : MPrivMachine) : Prop :=
    exists p0 curp ctxs qs R m0 mc0 h0 u cs0 hu,
      IBBodyO P s p0 curp ctxs qs R m0 mc0 h0 u cs0 hu /\ W2N curp = p0 /\ ResumeRelB u s /\ AbsRun P cs (cs_of curp ctxs qs).

  Definition GoodIOO (cs : CS) (s : MPrivMachine) : Prop :=
    (GoodIBnLO imgP cs s \/ GoodIBrLO imgP cs s) /\ Unch img_mem xs_img2 s /\ IrqOffI s.

  (** Comme [QQL], avec le lien � pc, x11, journal � pour le n�ud interrompu. *)
  Definition QQO (cs : CS) (s : MPrivMachine) : Prop := GoodOffCL cs s \/ GoodIOO cs s.

  (** R�tro-compatibilit� : un �tat [QQL] dont les n�uds interrompus ne sont pas � un pc interm�diaire est [QQO]. *)
  Lemma qqo_of_qql_nomid cs s : QQL cs s ->
    (forall P p0 curp ctxs qs R m0 mc0 h0 u cs0 hu, IBBody P s p0 curp ctxs qs R m0 mc0 h0 u cs0 hu ->
       ~ MidPc (Zmod.unsigned (Pc u))) -> QQO cs s.
  Proof.
    intros Hq Hnm. destruct Hq as [H | (Hb & HU & HO)].
    - exact (or_introl H).
    - destruct Hb as [Hb | Hb].
      + destruct Hb as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & HB & Hr).
        refine (or_intror (conj (or_introl _) (conj HU HO))).
        exists p0, curp, ctxs, qs, R, m0, mc0, h0, u, cs0, hu.
        destruct Hr as (Hd & Hp & Hpc & Hab).
        exact (conj (ibbodyO_of_B _ _ _ _ _ _ _ _ _ _ _ _ _ HB (Hnm _ _ _ _ _ _ _ _ _ _ _ _ HB)) (conj Hd (conj Hp (conj Hpc Hab)))).
      + destruct Hb as (p0 & curp & ctxs & qs & R & m0 & mc0 & h0 & u & cs0 & hu & HB & Hr).
        refine (or_intror (conj (or_intror _) (conj HU HO))).
        exists p0, curp, ctxs, qs, R, m0, mc0, h0, u, cs0, hu.
        destruct Hr as (Hd & Hres & Hab).
        exact (conj (ibbodyO_of_B _ _ _ _ _ _ _ _ _ _ _ _ _ HB (Hnm _ _ _ _ _ _ _ _ _ _ _ _ HB)) (conj Hd (conj Hres Hab))).
  Qed.
End IGO.

Print Assumptions UT_PuO_cpc.
Print Assumptions qqo_of_qql_nomid.
