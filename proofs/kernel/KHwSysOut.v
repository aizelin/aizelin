(** * T6 : la sortie et l'isolation, sur le processeur composé avec le modèle Kami du système mémoire.

    [KHwOut.hw_output] et [KHwIso.hw_system_iso] transportés à [KHwSys.p4sysD] par [KHwSys.sys_transfer].
    La vivacité ([KHwProg.p4mm_output_progress]) ne se transporte pas : un raffinement est une inclusion de traces
    et ne dit pas que [p4sysD] avance. *)
Require Import Coq.Lists.List.
Require Import Kami.Syntax Kami.Semantics.
Require Import riscv.Utility.Utility riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine.
Require Import processor.KamiRiscv processor.KamiRiscvStep processor.PrivPlatform processor.CsrSpec.
Require Import KOut KHwMem KHw KHwIso KHwOut KHwSys.

Theorem hw_output_sys :
  forall (t : list LabelT) (mFinal : RegsT),
    Behavior p4sysD mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine) (j : nat),
      KamiLabelSeqR t t' /\ HInvO s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))) /\
      RiscvMachine.getLog (getMachine (mpbase s)) = outlog j.
Proof.
  intros t mFinal Hb.
  destruct (sys_transfer
              (fun t' => exists s j, HInvO s /\
                 KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))) /\
                 RiscvMachine.getLog (getMachine (mpbase s)) = outlog j)
              (fun t0 m0 B => match hw_output t0 m0 B with
                              | ex_intro _ t' (ex_intro _ s (ex_intro _ j (conj L R))) =>
                                  ex_intro _ t' (conj L (ex_intro _ s (ex_intro _ j R)))
                              end)
              t mFinal Hb) as (t' & L & s & j & R).
  exists t', s, j. exact (conj L R).
Qed.

Theorem hw_system_iso_sys :
  forall (t : list LabelT) (mFinal : RegsT),
    Behavior p4sysD mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine),
      KamiLabelSeqR t t' /\ HInvI s /\
      KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))).
Proof.
  intros t mFinal Hb.
  destruct (sys_transfer
              (fun t' => exists s, HInvI s /\
                 KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))))
              (fun t0 m0 B => match hw_system_iso t0 m0 B with
                              | ex_intro _ t' (ex_intro _ s (conj L R)) =>
                                  ex_intro _ t' (conj L (ex_intro _ s R))
                              end)
              t mFinal Hb) as (t' & L & s & R).
  exists t', s. exact (conj L R).
Qed.

Goal True. idtac "Print Assumptions hw_output_sys:". Abort.
Print Assumptions hw_output_sys.
Goal True. idtac "Print Assumptions hw_system_iso_sys:". Abort.
Print Assumptions hw_system_iso_sys.
