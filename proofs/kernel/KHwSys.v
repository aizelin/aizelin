(** * T6 : le théorème du système sur le processeur composé avec le modèle Kami du système mémoire.

    [KHw.hw_system] porte sur [p4mm = (p4st ++ iom) ++ mm]. Seul [p4st] est extrait en Verilog. [p4sysD] est [p4st]
    composé avec [KSysMem.sysMem] : deux files de deux places ([Top.bsv]), le relais de [iom], et une mémoire qui
    ne répond que pour la RAM (les adresses sous 2^16) et pour les dix registres que [system.v] sert.
    [p4sysD_refines] : toute trace de [p4sysD] est une trace de [p4mm]. [hw_system_sys] : la conclusion de
    [hw_system] vaut pour toute exécution de [p4sysD].

    Hors de Rocq : que [system.v], [FIFO2.v] et [Top.bsv] se comportent comme [sysMem]
    (docs/t6-system-formel.md). *)
Require Import Coq.ZArith.ZArith Coq.micromega.Lia Coq.Lists.List.
Import ListNotations.
Require Import Kami.Lib.Word.
Require Import Kami.Syntax Kami.Semantics.
Require Import Kami.Ex.MemTypes Kami.Ex.SC Kami.Ex.ProcMemCorrect.
Require Import processor.KamiProc processor.KamiRiscv processor.KamiRiscvStep processor.KamiPrivEnd.
Require Import riscv.Utility.Utility riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.CsrSpec.
Require Import KHwMem KHw KSysMem KSysProc KSysDev.

Definition p4mmD : Modules := KamiRiscv.p4mm 14 16 Hi1 Hi2 img_vec.

(** [p4st] de [p4mm], composé avec le système mémoire : files de deux places ([qsz = 0]). *)
Definition p4sysD : Modules :=
  ltac:(let t := eval cbv [p4mmD KamiRiscv.p4mm KamiProc.p4mm] in p4mmD in
        lazymatch t with
        | ProcMemCorrect.p4mm ?hdb ?f ?d ?e _ ?gi ?gt ?pi ?mi =>
            exact (p4sys hdb f d e gi gt pi mi inRamD isDevD 0)
        end).

Theorem p4sysD_refines : traceRefines (liftToMap1 (@idElementwise _)) p4sysD p4mmD.
Proof.
  unfold p4sysD.
  intros s sig. apply (p4sys_refines_p4mm ammioD HramD HdevD).
Qed.

(** ** Le théorème du système, sur le processeur composé avec le modèle du système mémoire *)
Theorem hw_system_sys :
  forall (t : list LabelT) (mFinal : RegsT),
    Behavior p4sysD mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine),
      KamiLabelSeqR t t' /\ HInv s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))).
Proof.
  intros t mFinal Hb.
  destruct (p4sysD_refines _ _ Hb) as (m2 & t2 & B & E).
  destruct (hw_system t2 m2 B) as (t' & s & L & I & T).
  exists t', s. split; [ | split; assumption ].
  eapply KamiRiscv.equivalentLabelSeq_preserves_KamiLabelSeqR; eassumption.
Qed.

(** Transport général : toute propriété des traces d'événements de [p4mm] vaut pour [p4sysD]. *)
Lemma sys_transfer (P : list KamiRiscvStep.Event -> Prop) :
  (forall t m, Behavior p4mmD m t -> exists t', KamiLabelSeqR t t' /\ P t') ->
  forall t m, Behavior p4sysD m t -> exists t', KamiLabelSeqR t t' /\ P t'.
Proof.
  intros H t m Hb.
  destruct (p4sysD_refines _ _ Hb) as (m2 & t2 & B & E).
  destruct (H t2 m2 B) as (t' & L & Hp).
  exists t'. split; [ | exact Hp ].
  eapply KamiRiscv.equivalentLabelSeq_preserves_KamiLabelSeqR; eassumption.
Qed.

Goal True. idtac "Print Assumptions hw_system_sys:". Abort.
Print Assumptions hw_system_sys.
