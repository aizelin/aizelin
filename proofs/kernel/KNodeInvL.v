(** * Interruptions, phase 2, lot L4 (c-2) : le journal du nœud interrompu est le journal de départ.

    - [nommio_P0] : sous la configuration PMP du producteur ([cfgP0]), aucun octet accessible en mode U n'est une
      adresse MMIO (fenêtres [0x2000, 0x3000) et [0x4000, 0x6000), sous 0x20000) ; faux pour [cfgP1] (l'UART) : d'où la
      restriction à la phase du producteur.
    - [UT_XSI_PCNAL] : [KNodeInvA.UT_XSI_PCNA] avec, dans l'invariant de nœud, [LogSame s0 u] (le journal de [u] est celui
      de [s0]), conservé par chaque pas du mode U ([KLogU.run1_log]), et [MemLo s0 u] ([u] a, sur les adresses < 0x4000 :
      noyau, code et données des programmes, les octets de [s0] ; [KMemU.run1_lo]) ; hypothèses de plus :
      [NoMMIO (mpcsrs s0)] et [NoLoSt (mpcsrs s0)] (aucun rangement permis en mode U sous 0x4000).
    - [UT_XSI_TAULQ] : [KStepIAA.UT_XSI_TAUQ] avec [LogSame] et [MemLo] à l'obligation d'interruption.
    - [phase_log_node] : sous [cfgP0], tout pc de [PmpPc] est sous 0x3000 (jamais le point de reprise 0x3068) ; donc le
      journal de phase d'un nœud interrompu [u] de journal [log s0] est celui de [s0]. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.Memory riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie KHwInvI KUserPC KIrqPhase KIrqDrive.
Require Import KChain6 KChain8 KUCon KStepIA KNodeInv KUserAl KNodeInvA KLogU KMemU.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr processor.KernelUnch
  processor.KernelUProd processor.KernelUSys processor.Transfer processor.KernelUserNI processor.KernelPmpProc.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** Sous la configuration du producteur, aucun accès permis en mode U ne vise une adresse MMIO. *)
Lemma nommio_P0 h : PmpAny h -> h_pmpcfg0 h = cfgP0 -> NoMMIO (of_hw h).
Proof.
  intros HP Hc x Hacc.
  pose proof (Acc_InReg (Hw := eq_refl) h x HP Hacc) as H.
  rewrite Hc in H. unfold InReg in H. cbv [cfgP0 cfgP1 cfgP2] in H.
  apply notMMIO. lia.
Qed.

(** Le journal de [u] est celui de [s0]. *)
Definition LogSame (s0 u : MPrivMachine) : Prop :=
  getLog (getMachine (mpbase u)) = getLog (getMachine (mpbase s0)).

(** [u] a, sur les adresses < 0x4000, les octets de [s0]. *)
Definition MemLo (s0 u : MPrivMachine) : Prop :=
  LoSame (getMachine (mpbase s0)) (getMachine (mpbase u)).

Theorem UT_XSI_PCNAL K mem0 xa0 s0 P Q :
  mpmode s0 = User -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 -> NN s0 -> AlPc s0 -> NoMMIO (mpcsrs s0) ->
  NoLoSt (mpcsrs s0) ->
  UT s0 P -> (forall t, P t -> runsTo XSI t Q) ->
  (forall u b, UT u P -> PC K s0 u -> Unch mem0 xa0 u -> NN u -> AlPc u -> LogSame s0 u -> MemLo s0 u ->
     irq_taken b u -> r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
  runsTo XSI s0 Q.
Proof.
  intros Hm HK HU0 HN0 HA0 Hnm Hnl HUT Hc Hi.
  refine (UT_XSI_I (fun u => PC K s0 u /\ Unch mem0 xa0 u /\ NN u /\ AlPc u /\ LogSame s0 u /\ MemLo s0 u) s0 P Q HUT
            (conj (PC_refl K s0) (conj HU0 (conj HN0 (conj HA0 (conj eq_refl (LoSame_refl _)))))) _ Hc _).
  - intros u mid (Hpc & Hun & Hn & Ha & Hl & Hlo) Hmu Hs.
    pose proof Hpc as (_ & Hcs & Hmd).
    assert (Hps : pmpsame (mpcsrs u) (mpcsrs s0)) by (rewrite Hcs; exact (pmpsame_refl _)).
    pose proof (run1_NN u _ _ Hs) as H1.
    pose proof (run1_al (Hw := eq_refl) (mpcsrs u) u _ _ (conj Hmu eq_refl) (NA_of_NN_Al u Hn Ha) H1) as H1a.
    pose proof (run1_log (mpcsrs s0) u _ _ Hnm Hmu Hps H1a) as H1l.
    pose proof (run1_lo (mpcsrs s0) u _ _ Hnl Hmu Hps H1l) as H1m.
    pose proof (run1_upc (Hw := eq_refl) K (mpcsrs s0) u
                  (fun _ t => (((mid t /\ NN t) /\ AlPc t) /\ LRel (mpcsrs s0) u t) /\ LoRel (mpcsrs s0) u t)
                  (fun t => ((mid t /\ NN t) /\ getLog (getMachine (mpbase t)) = getLog (getMachine (mpbase u)))
                            /\ LoSame (getMachine (mpbase u)) (getMachine (mpbase t)))
                  HK (conj Hmu Hcs) H1m) as H2.
    pose proof (sat_unch (Hw := eq_refl) mem0 xa0 (run1 RV32IM : M unit) u _ _ Hun H2) as H3.
    unfold sat_step. eapply sat_weaken; [ | | exact H3 ].
    + intros r t ((((((Ht & Hn') & Ha') & (_ & Hl' & _)) & (_ & Hm1 & _)) & Hp) & Hu).
      split; [exact Ht | left; exact (conj (PC_trans K _ _ _ Hpc Hp) (conj Hu (conj Hn' (conj Ha' (conj (eq_trans Hl' Hl) (LoSame_trans _ _ _ Hlo Hm1))))))].
    + intros t (((((Ht & Hn') & _) & _) & Hm' & _) & Hu). split; [exact Ht | right; exact Hm'].
  - intros u b HUu (Hpc & Hun & Hn & Ha & Hl & Hlo) Ht. exact (Hi u b HUu Hpc Hun Hn Ha Hl Hlo Ht).
Qed.

Section StepIAL.
  Context {UC : UCon}.
  Local Notation TrapAny := (TrapAnyG (@site UC)).

  (** [UT_XSI_TAUQ] avec le journal de chaque nœud interrompu égal au journal de départ. *)
  Theorem UT_XSI_TAULQ K mem0 xa0 s0 h0 lg (P : MPrivMachine -> Prop) Q :
    mpmode s0 = User -> mpcsrs s0 = of_hw h0 -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 -> NN s0 -> AlPc s0 ->
    NoMMIO (of_hw h0) -> NoLoSt (of_hw h0) ->
    UT s0 P ->
    (forall t, P t -> BC K (getMachine (mpbase s0)) (getMachine (mpbase t)) -> Unch mem0 xa0 t ->
       mpmode t = Machine /\ TrapAny lg h0 t) ->
    (forall sl t, PC K s0 sl -> TrapState h0 sl t -> TrapAny lg h0 t -> P t -> Unch mem0 xa0 t -> runsTo XSI t Q) ->
    (forall u b, UT u P -> PC K s0 u -> Unch mem0 xa0 u -> NN u -> AlPc u -> LogSame s0 u -> MemLo s0 u ->
       irq_taken b u -> r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
    runsTo XSI s0 Q.
  Proof.
    intros Hm Hcs HK HU0 HN0 HA0 Hnm Hnl HUT HP Hc Hi.
    pose proof (UT_BCU K mem0 xa0 s0 _ Hm HK HU0 HUT) as HUT'.
    refine (UT_XSI_PCNAL K mem0 xa0 s0 _ Q Hm HK HU0 HN0 HA0 (eq_ind_r NoMMIO Hnm Hcs) (eq_ind_r NoLoSt Hnl Hcs) HUT' _ _).
    - intros t (Ht & Hbc & Hun). destruct (HP t Ht Hbc Hun) as (_ & HT).
      destruct (TrapAnyG_PC K lg h0 s0 t Hcs Hm HT Hbc) as (sl & Hpc & HTS & HT').
      exact (Hc sl t Hpc HTS HT' Ht Hun).
    - intros u b HUu Hpc Hun Hnn Hal Hl Hlo Ht.
      refine (Hi u b _ Hpc Hun Hnn Hal Hl Hlo Ht).
      unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact HUu|].
      intros t (Ht0 & _). exact Ht0.
  Qed.
End StepIAL.

(** Sous [cfgP0], tout pc admis par [PmpPc] est sous 0x3000. *)
Lemma pmppc_P0_lt (pc : word) h : PmpPc pc h -> h_pmpcfg0 h = cfgP0 -> Zmod.unsigned pc < 0x3000.
Proof.
  intros (_ & _ & H3) Hc. cbv [cfgP0 cfgP1] in H3, Hc.
  destruct (Z_lt_ge_dec (Zmod.unsigned pc) 0x3000) as [H | H]; [exact H | ].
  pose proof (H3 ltac:(lia)) as E. lia.
Qed.

Lemma phase_log_lt (pc : word) regs lg : Zmod.unsigned pc < 0x3000 -> phase_log pc regs lg = lg.
Proof.
  intros H. unfold phase_log.
  assert (E : Utility.reg_eqb pc (pcZ 0x3068) = false).
  { cbv [Utility.reg_eqb MkMachineWidth.MachineWidth_XLEN].
    destruct (Zmod.eqb pc (pcZ 0x3068)) eqn:E; [ | reflexivity ].
    apply Zmod.eqb_eq in E. exfalso. rewrite E in H. unfold pcZ in H.
    rewrite unsigned_ZToReg32 in H by (change (2 ^ 32) with 4294967296; lia). lia. }
  rewrite E. reflexivity.
Qed.

(** Le journal de phase d'un nœud interrompu [u] (de journal [log s0], pc sous [PmpPc] de la configuration du
    producteur) est celui de l'état de départ [s0] (pc sous [PmpPc] aussi, par exemple 0x2000). *)
Lemma phase_log_node h0 (s0 u : MPrivMachine) :
  h_pmpcfg0 h0 = cfgP0 ->
  PmpPc (RiscvMachine.getPc (getMachine (mpbase s0))) h0 -> PmpPc (RiscvMachine.getPc (getMachine (mpbase u))) h0 ->
  LogSame s0 u ->
  phase_log (RiscvMachine.getPc (getMachine (mpbase u))) (RiscvMachine.getRegs (getMachine (mpbase u)))
    (RiscvMachine.getLog (getMachine (mpbase u))) =
  phase_log (RiscvMachine.getPc (getMachine (mpbase s0))) (RiscvMachine.getRegs (getMachine (mpbase s0)))
    (RiscvMachine.getLog (getMachine (mpbase s0))).
Proof.
  intros Hc H0 Hu Hl.
  rewrite (phase_log_lt _ _ _ (pmppc_P0_lt _ _ Hu Hc)), (phase_log_lt _ _ _ (pmppc_P0_lt _ _ H0 Hc)).
  exact Hl.
Qed.

Print Assumptions nommio_P0.
Print Assumptions UT_XSI_PCNAL.
Print Assumptions UT_XSI_TAULQ.
Print Assumptions phase_log_node.
