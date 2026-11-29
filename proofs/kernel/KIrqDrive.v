(** * Interruptions, phase 2, lot L2 : le moteur d'assemblage d'une phase dans le pas permissif.

    Le bloquant noté au § 7 de [docs/irq-noninterference-cadrage.md] (« [UT_XSI_PC] ne donne au cas terminal que [P t], pas
    l'état utilisateur [sl] précédent ») tombe : l'état d'arrêt [t] d'une phase vérifie [TrapAny lg h0 t], qui expose
    déjà [m], [mc] et [TrapState h0 (sP m mc (of_hw h0) User) t].  Il suffit que la phase conserve [K] ([UT_BC]) : alors
    [BC K s0 t], donc (mêmes registres, mémoire et adresses exécutables) [BC K s0 sl], donc [PC K s0 sl] pour
    [sl := sP m mc (of_hw h0) User].  Aucune variante déterministe de [user_step_cases] n'est nécessaire.

    [UT_XSI_TA] : pour une phase [UT s0 (Machine /\ TrapAny lg h0)], le pas permissif atteint [Q] si (i) chaque état
    d'arrêt, vu depuis son état utilisateur [sl] avec [PC K s0 sl] et [TrapState h0 sl t], atteint [Q] ; (ii) chaque nœud
    [u] de la phase (avec [PC K s0 u], [Unch]) qui prend une interruption mène à [Q] par [irq_entry u]. *)

Require Import Coq.Lists.List.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie KHwInvI KUserPC KIrqPhase.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr
  processor.KernelUSys.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.
Import ListNotations.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** [BC] ne lit que les registres, la mémoire et les adresses exécutables du second état. *)
Lemma BC_fields K (b b' b'' : RiscvMachine.RiscvMachine) :
  BC K b b' -> RiscvMachine.getRegs b'' = RiscvMachine.getRegs b' -> RiscvMachine.getMem b'' = RiscvMachine.getMem b' -> RiscvMachine.getXAddrs b'' = RiscvMachine.getXAddrs b' -> BC K b b''.
Proof. intros H E1 E2 E3. unfold BC in *. rewrite E1, E2, E3. exact H. Qed.

(** De l'état d'arrêt [t] d'une phase qui conserve [K] à l'état utilisateur [sl] qui le précède. *)
Lemma TrapAny_PC K lg h0 s0 t :
  mpcsrs s0 = of_hw h0 -> mpmode s0 = User ->
  TrapAny lg h0 t -> BC K (getMachine (mpbase s0)) (getMachine (mpbase t)) ->
  exists sl, PC K s0 sl /\ TrapState h0 sl t /\ TrapAny lg h0 t.
Proof.
  intros Hcs Hmd HT Hbc. refine (let HT0 := HT in _).
  destruct HT as (m & mc & HTS & Hrest).
  exists (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User).
  refine (conj _ (conj HTS HT0)).
  unfold PC. split; [|cbn [mpcsrs mpmode]; split; [symmetry; exact Hcs | symmetry; exact Hmd]].
  destruct HTS as (cause & info & mach' & mc' & Ha1 & Ha2 & Ha3 & Ha4 & Ha5 & Ht & Ha6 & Ha7 & Hr & Hm & Hx & Ha8).
  cbn [mpbase getMachine getMetrics RiscvMachine.getRegs RiscvMachine.getMem RiscvMachine.getXAddrs] in Hr, Hm, Hx.
  assert (Hb : getMachine (mpbase t) = mach') by (rewrite Ht; reflexivity).
  rewrite Hb in Hbc. cbn [mpbase getMachine].
  exact (BC_fields K _ _ _ Hbc (eq_sym Hr) (eq_sym Hm) (eq_sym Hx)).
Qed.

Theorem UT_XSI_TA K mem0 xa0 s0 h0 lg Q :
  mpmode s0 = User -> mpcsrs s0 = of_hw h0 -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 ->
  UT s0 (fun t => mpmode t = Machine /\ TrapAny lg h0 t) ->
  (forall sl t, PC K s0 sl -> TrapState h0 sl t -> TrapAny lg h0 t -> runsTo XSI t Q) ->
  (forall u b, PC K s0 u -> Unch mem0 xa0 u -> irq_taken b u ->
     r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
  runsTo XSI s0 Q.
Proof.
  intros Hm Hcs HK HU0 HUT Hc Hi.
  pose proof (UT_BC K s0 _ Hm HK HUT) as HUT'.
  refine (UT_XSI_PC K mem0 xa0 s0 _ Q Hm HK HU0 HUT' _ Hi).
  intros t (Ht & Hbc). destruct Ht as (_ & HT).
  destruct (TrapAny_PC K lg h0 s0 t Hcs Hm HT Hbc) as (sl & Hpc & HTS & HT').
  exact (Hc sl t Hpc HTS HT').
Qed.
