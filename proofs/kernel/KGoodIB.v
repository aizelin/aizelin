(** * Interruptions, phase 2, lot L2 : [GoodIB], le bon état d'un système où [p0] est interrompu (version sans trace).

    [GoodIB] reprend [KGood2I.GoodI] avec trois changements, imposés par la reprise de [p0] ([ut_resumeC],
    [TrapAnyG_resume]) :
    - [ResumeRelB u r] : à la reprise, [u] (état interrompu) et [r] (état repris) n'ont que le même [C.erase] de CSR
      ([mscratch], [mtie], [msie] ignorés), les mêmes registres (table entière, x2 compris), le même pc et le même
      [nextPc] ;
    - [PendingB] : l'état interrompu [u] porte ses CSR [of_hw hu], sa phase restante est le prédicat explicite
      [PuB hu u] (mode M et [TrapAnyG site (phase_log (pc u) (regs u) (journal u)) hu]) et la trace de fuite n'est plus
      comparée (l'exécution ne la lit pas) ; ses adresses exécutables accessibles sous [cs0] sont des octets de programme ([XProg]) : la
      machine reprise les a toujours ([UEnv_xprog]), sans égalité des deux listes ;
    - deux prédicats, [GoodIBn] (processus courant [<> p0]) et [GoodIBr] (reprise de [p0]).

    [Good2_of_CycPostI] : la postcondition d'un cycle du noyau depuis le trap de [p0] est un bon état [Good2]
    (au moins deux processus : le suivant est [<> p0]).  [phase_log_app] : le journal de phase se factorise. *)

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

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** [x land (-4)] est un mot aligné. *)
Lemma al_land4 (w : word) : Zmod.unsigned (ZToReg (Z.land (Zmod.unsigned w) (-4)) : word) mod 4 = 0.
Proof.
  assert (E : forall z : Z, Zmod.unsigned (ZToReg z : word) = z mod 2 ^ 32) by (intros z; exact (Zmod.unsigned_of_Z z)).
  rewrite E.
  assert (Hy : Z.land (Zmod.unsigned w) (-4) mod 4 = 0).
  { change 4 with (2 ^ 2). rewrite <- (Z.land_ones _ 2) by lia.
    rewrite <- Z.land_assoc. replace (Z.land (-4) (Z.ones 2)) with 0 by reflexivity. apply Z.land_0_r. }
  rewrite <- (Znumtheory.Zmod_div_mod 4 (2 ^ 32) (Z.land (Zmod.unsigned w) (-4))); [ exact Hy | lia | lia | ].
  exists (2 ^ 30). reflexivity.
Qed.

(** Le journal de phase est le journal initial, précédé de l'éventuelle ligne de sortie. *)
Lemma phase_log_app pc regs (lg : list LogItem) : phase_log pc regs lg = (phase_log pc regs [] ++ lg)%list.
Proof.
  unfold phase_log. destruct (Utility.reg_eqb pc (pcZ 0x3068)); [ | reflexivity ].
  unfold cons_out. destruct (Utility.reg_eqb (getReg regs 11) (ZToReg (-1))); reflexivity.
Qed.

(** Le journal de phase ne lit que le registre 11 : deux tables qui s'accordent sur ses valeurs donnent le même journal. *)
Lemma phase_log_agree pc (r1 r2 : @Interface.map.rep Z word KCompile.localsL32) lg :
  getReg r1 11 = getReg r2 11 -> phase_log pc r1 lg = phase_log pc r2 lg.
Proof. intros H. unfold phase_log, cons_out. rewrite H. reflexivity. Qed.

Section GoodIB.
  Context {UC : UCon} {SE : SiteExt UC}.
  Local Notation USt3 := (@ust UC).
  Local Notation slot ctxs q k := (nth (36 * q + k) ctxs (bits.of_Z 32 0)).
  Local Notation Regs u := (RiscvMachine.getRegs (getMachine (mpbase u))).
  Local Notation Pc u := (RiscvMachine.getPc (getMachine (mpbase u))).
  Local Notation NPc u := (RiscvMachine.getNextPc (getMachine (mpbase u))).

  (** À la reprise de [p0] dans l'état [r] : mode U, même [C.erase] des CSR, mêmes registres, même pc et même [nextPc]. *)
  Definition ResumeRelB (u r : MPrivMachine) : Prop :=
    mpmode r = User /\ C.erase (mpcsrs u) = C.erase (mpcsrs r) /\
    C.RegAgree (Regs u) (Regs r) /\ Pc u = Pc r /\ NPc u = NPc r.

  (** La phase restante de l'état interrompu [u] (CSR [of_hw hu]) : elle s'arrête sur un trap du site, avec le journal
      de la phase depuis [u]. *)
  Definition PuB (hu : HW) (u : MPrivMachine) : MPrivMachine -> Prop :=
    fun t => mpmode t = Machine /\ TrapAnyG (@site UC) (phase_log (Pc u) (Regs u) (RiscvMachine.getLog (getMachine (mpbase u)))) hu t.

  (** L'interruption de [p0] sans trace : [u] interrompu (CSR [of_hw hu], région accessible [Acc cs0]), [ctxs] le contexte
      sauvé de [p0], [m0] la mémoire courante dont la région accessible et les adresses exécutables sont celles de [u]. *)
  Definition PendingB (p0 : nat) (ctxs : list word) (m0 : RiscvMachine.RiscvMachine) (u : MPrivMachine) (cs0 : PrivRegs) (hu : HW) : Prop :=
    mpmode u = User /\ mpcsrs u = of_hw hu /\ UT u (PuB hu u) /\ pmpsame (mpcsrs u) cs0 /\
    Pc u = ZToReg (Z.land (Zmod.unsigned (slot ctxs p0 32)) (-4)) /\
    (forall r, In r save_regs -> getReg (Regs u) r = slot ctxs p0 (Z.to_nat r)) /\
    NPc u = Zmod.add (Pc u) (bits.of_Z 32 4) /\
    (forall a, In a (RiscvMachine.getXAddrs (getMachine (mpbase u))) -> Acc cs0 a -> XProg a) /\
    (forall x, Acc cs0 x -> map.get (RiscvMachine.getMem (getMachine (mpbase u))) x = map.get (RiscvMachine.getMem m0) x) /\
    PmpC (cfg_of_snip (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0)))) hu /\
    getReg (Regs u) 2 = slot ctxs p0 2.

  (** Le corps commun : un état [s] de mode U, bon pour le noyau, dont le contexte sauvé de [p0] est celui de [u].
      [CfgInj] : les configurations PMP des processus sont deux à deux distinctes (conservée par le noyau, [W0Same]). *)
  Definition IBBody (P : Params) (s : MPrivMachine) (p0 : nat) (curp : word) (ctxs : list word)
    (qs : list (list word * list word)) R (m0 : RiscvMachine.RiscvMachine) mc0 (h0 : HW) (u : MPrivMachine) (cs0 : PrivRegs) (hu : HW) : Prop :=
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn P curp ctxs qs R m0 mc0 h0 /\
    PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
    RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
    (p0 < pr_npn P)%nat /\ CtxAllI (pr_npn P) p0 ctxs /\ CfgInj (pr_npn P) ctxs /\
    PendingB p0 ctxs m0 u cs0 hu /\ CsrKeep (of_hw hu) (of_hw h0) /\ r_meie (of_hw h0) = 0.

  (** Processus courant [<> p0] : un point sain pour le pc courant. *)
  Definition GoodIBn (P : Params) (s : MPrivMachine) : Prop :=
    exists p0 curp ctxs qs R m0 mc0 h0 u cs0 hu,
      IBBody P s p0 curp ctxs qs R m0 mc0 h0 u cs0 hu /\ W2N curp <> p0 /\
      USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) /\
      PmpPc (RiscvMachine.getPc m0) h0.

  (** Le cycle du noyau ramène [p0] : le corps est établi, la relation de reprise [ResumeRelB] reste à fournir. *)
  Definition GoodIBr0 (P : Params) (s : MPrivMachine) : Prop :=
    exists p0 curp ctxs qs R m0 mc0 h0 u cs0 hu,
      IBBody P s p0 curp ctxs qs R m0 mc0 h0 u cs0 hu /\ W2N curp = p0.

  (** Reprise de [p0] elle-même. *)
  Definition GoodIBr (P : Params) (s : MPrivMachine) : Prop :=
    exists p0 curp ctxs qs R m0 mc0 h0 u cs0 hu,
      IBBody P s p0 curp ctxs qs R m0 mc0 h0 u cs0 hu /\ W2N curp = p0 /\ ResumeRelB u s.

  Definition GoodIB (P : Params) (s : MPrivMachine) : Prop := GoodIBn P s \/ GoodIBr P s.

  (** Au moins deux processus : le cycle du noyau depuis le trap de [p0] rend un bon état [Good2]. *)
  Lemma Good2_of_CycPostI (P : Params) p0 curp ctxs qs tm sf :
    (1 < pr_npn P)%nat -> (p0 < pr_npn P)%nat -> W2N curp = p0 -> CycPostI P p0 curp ctxs qs tm sf -> Good2 P sf.
  Proof.
    intros Hn Hp0 Hc (curp' & ctxs' & qs' & R' & m & mc & h2 & Hs & HD & Hpmp & Hhi & Hnpc & Hust & _ & HCall & HPc & _ & _ & Hcur' & _).
    assert (Hne : W2N curp' <> p0).
    { rewrite Hcur', Hc. intros E.
      destruct (Nat.lt_ge_cases (p0 + 1) (pr_npn P)) as [Hl | Hge].
      - rewrite Nat.mod_small in E by exact Hl. lia.
      - assert (Hq : (p0 + 1)%nat = pr_npn P) by lia. rewrite Hq in E. rewrite Nat.mod_same in E by lia. lia. }
    exists curp', ctxs', qs', R', m, mc, h2.
    exact (conj Hs (conj HD (conj Hpmp (conj Hhi (conj Hnpc (conj (Hust Hne) (conj (HCall Hc) (HPc Hne)))))))).
  Qed.
End GoodIB.

Print Assumptions al_land4.
Print Assumptions phase_log_app.
Print Assumptions Good2_of_CycPostI.
