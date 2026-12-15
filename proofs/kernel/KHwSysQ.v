(** * T6 avec interruptions : le système mémoire composé, sur [HInvQI] / [HInvQO].

    Port du lot A de docs/port-khw-cadrage.md : [KHwSys] et [KHwSysOut] reportés sur la machine de reset avec
    interruptions armées ([Hi1Q], [Hi2Q]) et sur les invariants [HInvQI] ([KStepIG]) et [HInvQO] ([KHwOutQ]),
    qui remplacent [KHwIrq.static_ok]. [p4sysQ] est [p4st] composé avec [KSysMem.sysMem] ;
    [p4sysQ_refines] : toute trace de [p4sysQ] est une trace de [p4mmQ] ; [sys_transferQ] transporte toute
    propriété des traces. Non-vacuité : [hinvQI_kreset], [hinvQO_kreset] (invariants sur l'état initial).
    La sortie reste conditionnée à [H_prol_irqoff] (lot D). La vivacité ne se transporte pas. *)
Require Import Coq.ZArith.ZArith Coq.micromega.Lia Coq.Lists.List.
Import ListNotations.
Require Import Kami.Lib.Word.
Require Import Kami.Syntax Kami.Semantics.
Require Import Kami.Ex.MemTypes Kami.Ex.SC Kami.Ex.ProcMemCorrect.
Require Import processor.KamiProc processor.KamiRiscv processor.KamiRiscvStep processor.KamiPrivEnd.
Require Import riscv.Utility.Utility riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.CsrSpec.
Require Import KOut KHwMem KSysMem KSysProc KSysDev KStepIE KStepIG KHwOutQ.

Definition p4mmQ : Modules := KamiRiscv.p4mm 14 16 Hi1Q Hi2Q img_vec.

Definition p4sysQ : Modules :=
  ltac:(let t := eval cbv [p4mmQ KamiRiscv.p4mm KamiProc.p4mm] in p4mmQ in
        lazymatch t with
        | ProcMemCorrect.p4mm ?hdb ?f ?d ?e _ ?gi ?gt ?pi ?mi =>
            exact (p4sys hdb f d e gi gt pi mi inRamD isDevD 0)
        end).

Theorem p4sysQ_refines : traceRefines (liftToMap1 (@idElementwise _)) p4sysQ p4mmQ.
Proof.
  unfold p4sysQ.
  intros s sig. apply (p4sys_refines_p4mm ammioD HramD HdevD).
Qed.

Lemma sys_transferQ (P : list KamiRiscvStep.Event -> Prop) :
  (forall t m, Behavior p4mmQ m t -> exists t', KamiLabelSeqR t t' /\ P t') ->
  forall t m, Behavior p4sysQ m t -> exists t', KamiLabelSeqR t t' /\ P t'.
Proof.
  intros H t m Hb.
  destruct (p4sysQ_refines _ _ Hb) as (m2 & t2 & B & E).
  destruct (H t2 m2 B) as (t' & L & Hp).
  exists t'. split; [ | exact Hp ].
  eapply KamiRiscv.equivalentLabelSeq_preserves_KamiLabelSeqR; eassumption.
Qed.

(** Non-vacuité : les invariants tiennent sur l'état initial réel (reset, image). *)
Local Notation kreset := (@s_reset KCompile.localsL32 KCompile.mem32 14 16 img_vec).

Example hinvQI_kreset : HInvQI kreset.
Proof. exact hinvQI_reset. Qed.

Example hinvQO_kreset (HP : H_prol_irqoff) : HInvQO kreset.
Proof. exact (hinvQO_reset HP). Qed.

Theorem hw_system_Q_sys :
  forall (t : list LabelT) (mFinal : RegsT),
    Behavior p4sysQ mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine),
      KamiLabelSeqR t t' /\ HInvQI s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))).
Proof.
  intros t mFinal Hb.
  destruct (sys_transferQ
              (fun t' => exists s, HInvQI s /\
                 KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))))
              (fun t0 m0 B => match hw_system_Q_iso t0 m0 B with
                              | ex_intro _ t' (ex_intro _ s (conj L R)) =>
                                  ex_intro _ t' (conj L (ex_intro _ s R))
                              end)
              t mFinal Hb) as (t' & L & s & R).
  exists t', s. exact (conj L R).
Qed.

Theorem hw_output_Q_sys (HP : H_prol_irqoff) :
  forall (t : list LabelT) (mFinal : RegsT),
    Behavior p4sysQ mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine) (j : nat),
      KamiLabelSeqR t t' /\ HInvQO s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))) /\
      RiscvMachine.getLog (getMachine (mpbase s)) = outlog j.
Proof.
  intros t mFinal Hb.
  destruct (sys_transferQ
              (fun t' => exists s j, HInvQO s /\
                 KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))) /\
                 RiscvMachine.getLog (getMachine (mpbase s)) = outlog j)
              (fun t0 m0 B => match hw_system_Q_out HP t0 m0 B with
                              | ex_intro _ t' (ex_intro _ s (ex_intro _ j (conj L R))) =>
                                  ex_intro _ t' (conj L (ex_intro _ s (ex_intro _ j R)))
                              end)
              t mFinal Hb) as (t' & L & s & j & R).
  exists t', s, j. exact (conj L R).
Qed.

Print Assumptions hw_system_Q_sys.
Print Assumptions hw_output_Q_sys.
