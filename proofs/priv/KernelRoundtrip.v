(** * J4.4 : le noyau compilé suivi de [trap_exit].

    [kernel_then_exit] : on part de l'état [s1] (mode M, CSR matériels [h1]) où commence le noyau.
    Hypothèses :
    - [Hk] : le noyau, vu comme calcul de bedrock2 sur [MetricMinimalMMIO], atteint des états [Pk]
      (c'est la conclusion de [compiler_correct] pour la fonction compilée, via [runsTo]) ;
    - [Hpk] : tout état [Pk] est une entrée valide de [trap_exit] (pc, [sp] = [ctx], code et
      zone de contexte lisibles) ;
    - (la PMP : aucune hypothèse, la sûreté [RT] de la suite contient la réussite de chaque accès,
      voir [KernelRT2.RT_after_base] ; l'ancienne hypothèse « la PMP laisse tout passer » était fausse
      dès qu'une entrée PMP est allumée) ;
    - [RT s1 PostU] : toute exécution est sûre et atteint le mode non-Machine (l'hypothèse de sûreté
      de plus haut niveau, dans le style « élimination » du projet).
    Conclusion : toute exécution atteint un état de sortie décrit par [trap_exit_correct] : pc =
    [mepc] restauré, mode = MPP, registres restaurés depuis la mémoire du contexte telle que le
    noyau l'a laissée. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.MkMachineWidth.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.Run.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelRT.
Require Import processor.KernelRT2.
Require Import processor.KernelTrip.
Require Import processor.KernelSaves.
Require Import processor.KernelEntry.
Require Import processor.KernelExit processor.KernelPmpSnip.
Require Import processor.KernelPmpProc.
Import ListNotations.

Local Open Scope Z_scope.

Section KernelRoundtrip.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  Lemma RT_bind s (P Q: MPrivMachine -> Prop) :
    RT s P -> (forall s', P s' -> RT s' Q) -> RT s Q.
  Proof. intros H HP. exact (runsTo_trans _ _ _ _ H HP). Qed.

  Definition PostU (s: MPrivMachine) : Prop := mpmode s <> Machine.

  (** Les états de sortie. *)
  Definition ExitFinal (ex ctx: word) (h1: HW) (b': MetricRiscvMachine) (sf: MPrivMachine) : Prop :=
    exists regs'' h'' z128 z8 z0,
      StRet regs'' b'.(getMem) b'.(getXAddrs) b'.(getLog) h'' sf /\
      Memory.load_Z b'.(getMem) (slot ctx 128) 4 = Some z128 /\
      Memory.load_Z b'.(getMem) (slot ctx 8) 4 = Some z8 /\
      Memory.load_Z b'.(getMem) (slot ctx 0) 4 = Some z0 /\ SnipZ z0 /\
      h'' = hs_pmp (hs_mscratch (hs_mepc h1 (Z.land z128 (-4))) (Zmod.unsigned ctx)) (cfg_of_snip z0) /\
      getReg regs'' 2 = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z8) /\
      (forall r z, In r save_regs -> Memory.load_Z b'.(getMem) (slot ctx (4 * r)) 4 = Some z ->
         getReg regs'' r = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)).

  Theorem kernel_then_exit (ex ctx: word) (h1: HW) (b1: MetricRiscvMachine) (Pk: MetricRiscvMachine -> Prop) :
    @hw_okM width h1 -> Zmod.unsigned ex mod 4 = 0 ->
    Zmod.unsigned ctx mod 4 = 0 -> Zmod.unsigned ctx + 144 <= 2 ^ 32 ->
    runsToNonDet.runsTo (fun (b: MetricRiscvMachine) (mid: MetricRiscvMachine -> Prop) =>
                           free.interp interp_action (run1 RV32IM : M unit) b (fun _ => mid)) b1 Pk ->
    (forall b', Pk b' ->
        b'.(getPc) = ex /\ b'.(getNextPc) = Zmod.add ex 4 /\ getReg b'.(getRegs) 2 = ctx /\
        CodeAt b'.(getMem) ex exit_prog /\ XAt b'.(getXAddrs) ex 37 /\
        (exists z, Memory.load_Z b'.(getMem) (slot ctx 128) 4 = Some z) /\
        (exists z, Memory.load_Z b'.(getMem) (slot ctx 8) 4 = Some z) /\
        (exists z, Memory.load_Z b'.(getMem) (slot ctx 0) 4 = Some z /\ SnipZ z) /\
        (forall r, In r save_regs -> exists z, Memory.load_Z b'.(getMem) (slot ctx (4 * r)) 4 = Some z) /\
        Snips b'.(getMem) b'.(getXAddrs)) ->
    RT (mkMPrivMachine b1 (of_hw h1) Machine) PostU ->
    RT (mkMPrivMachine b1 (of_hw h1) Machine)
       (fun s => exists b', s = mkMPrivMachine b' (of_hw h1) Machine /\ Pk b' /\
          exists sf, ExitFinal ex ctx h1 b' sf /\ RT sf PostU).
  Proof.
    intros Hok Hexa Hca Hcr Hk Hpk HR.
    pose proof (RT_after_base (of_hw h1) PostU Pk b1 (fun s H => H) Hk HR) as H1.
    eapply RT_bind; [exact H1|].
    intros s ((b' & -> & HPk) & HRs).
    destruct (Hpk b' HPk) as (Hpc & Hnp & Hr2 & Hcode & Hxa & (z128 & Hz128) & (z8 & Hz8) & (z0 & Hz0 & Hcfg0) & Hrd & Hsn).
    destruct b' as [m mc]. cbn [getMem getXAddrs getPc getNextPc getRegs getMachine getMetrics] in *.
    destruct (trap_exit_correct (Hw := Hw) ex ctx m.(RiscvMachine.getRegs) m.(RiscvMachine.getMem)
                m.(RiscvMachine.getXAddrs) m.(RiscvMachine.getLog) h1 z128 z8 z0 Hca Hcr Hr2 Hcode Hxa Hz128 Hz8 Hz0 Hcfg0 Hsn Hexa Hrd)
      as (regs' & h' & Texit & Hh' & Hsp & Hregs & _).
    destruct (Texit (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h1) Machine) PostU (fun s H => H)
                ltac:(split; [exact Hok|exists m, mc; repeat split; assumption]) HRs)
      as (sf & Hsf & Hrest).
    apply RT_done. exists (mkMetricRiscvMachine m mc). split; [reflexivity|]. split; [exact HPk|]. exists sf. split; [|exact Hrest].
    cbn [getMem getXAddrs getLog].
    exact (ex_intro _ regs' (ex_intro _ h' (ex_intro _ z128 (ex_intro _ z8 (ex_intro _ z0
      (conj Hsf (conj Hz128 (conj Hz8 (conj Hz0 (conj Hcfg0 (conj Hh' (conj Hsp Hregs)))))))))))).
  Qed.

  (** Variante où le noyau compilé rend le contexte dans [a0] (registre 10) : voir [trap_exit_a0_correct]. *)
  Definition ExitFinalA (ex ctx: word) (h1: HW) (b': MetricRiscvMachine) (sf: MPrivMachine) : Prop :=
    exists regs'' h'' z128 z8 z0,
      StRet regs'' b'.(getMem) b'.(getXAddrs) b'.(getLog) h'' sf /\
      Memory.load_Z b'.(getMem) (slot ctx 128) 4 = Some z128 /\
      Memory.load_Z b'.(getMem) (slot ctx 8) 4 = Some z8 /\
      Memory.load_Z b'.(getMem) (slot ctx 0) 4 = Some z0 /\ SnipZ z0 /\
      h'' = hs_pmp (hs_mscratch (hs_mepc (hs_mscratch h1 (Zmod.unsigned ctx)) (Z.land z128 (-4))) (Zmod.unsigned ctx))
              (cfg_of_snip z0) /\
      getReg regs'' 2 = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z8) /\
      (forall r z, In r save_regs -> Memory.load_Z b'.(getMem) (slot ctx (4 * r)) 4 = Some z ->
         getReg regs'' r = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) /\
      (forall r, 0 < r < 32 -> exists v, map.get regs'' r = Some v).

  Theorem kernel_then_exit_a0 (ex ctx: word) (h1: HW) (b1: MetricRiscvMachine) (Pk: MetricRiscvMachine -> Prop) :
    @hw_okM width h1 -> Zmod.unsigned ex mod 4 = 0 ->
    Zmod.unsigned ctx mod 4 = 0 -> Zmod.unsigned ctx + 144 <= 2 ^ 32 ->
    runsToNonDet.runsTo (fun (b: MetricRiscvMachine) (mid: MetricRiscvMachine -> Prop) =>
                           free.interp interp_action (run1 RV32IM : M unit) b (fun _ => mid)) b1 Pk ->
    (forall b', Pk b' ->
        b'.(getPc) = ex /\ b'.(getNextPc) = Zmod.add ex 4 /\ getReg b'.(getRegs) 10 = ctx /\
        CodeAt b'.(getMem) ex exit_prog_a0 /\ XAt b'.(getXAddrs) ex 39 /\
        (exists z, Memory.load_Z b'.(getMem) (slot ctx 128) 4 = Some z) /\
        (exists z, Memory.load_Z b'.(getMem) (slot ctx 8) 4 = Some z) /\
        (exists z, Memory.load_Z b'.(getMem) (slot ctx 0) 4 = Some z /\ SnipZ z) /\
        (forall r, In r save_regs -> exists z, Memory.load_Z b'.(getMem) (slot ctx (4 * r)) 4 = Some z) /\
        Snips b'.(getMem) b'.(getXAddrs)) ->
    RT (mkMPrivMachine b1 (of_hw h1) Machine) PostU ->
    RT (mkMPrivMachine b1 (of_hw h1) Machine)
       (fun s => exists b', s = mkMPrivMachine b' (of_hw h1) Machine /\ Pk b' /\
          exists sf, ExitFinalA ex ctx h1 b' sf /\ RT sf PostU).
  Proof.
    intros Hok Hexa Hca Hcr Hk Hpk HR.
    pose proof (RT_after_base (of_hw h1) PostU Pk b1 (fun s H => H) Hk HR) as H1.
    eapply RT_bind; [exact H1|].
    intros s ((b' & -> & HPk) & HRs).
    destruct (Hpk b' HPk) as (Hpc & Hnp & Hr2 & Hcode & Hxa & (z128 & Hz128) & (z8 & Hz8) & (z0 & Hz0 & Hcfg0) & Hrd & Hsn).
    destruct b' as [m mc]. cbn [getMem getXAddrs getPc getNextPc getRegs getMachine getMetrics] in *.
    destruct (trap_exit_a0_correct (Hw := Hw) ex ctx m.(RiscvMachine.getRegs) m.(RiscvMachine.getMem)
                m.(RiscvMachine.getXAddrs) m.(RiscvMachine.getLog) h1 z128 z8 z0 Hca Hcr Hr2 Hcode Hxa Hz128 Hz8 Hz0 Hcfg0 Hsn Hexa Hrd)
      as (regs' & h' & Texit & Hh' & Hsp & Hregs & Hinit).
    destruct (Texit (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h1) Machine) PostU (fun s H => H)
                ltac:(split; [exact Hok|exists m, mc; repeat split; assumption]) HRs)
      as (sf & Hsf & Hrest).
    apply RT_done. exists (mkMetricRiscvMachine m mc). split; [reflexivity|]. split; [exact HPk|]. exists sf. split; [|exact Hrest].
    cbn [getMem getXAddrs getLog].
    exact (ex_intro _ regs' (ex_intro _ h' (ex_intro _ z128 (ex_intro _ z8 (ex_intro _ z0
      (conj Hsf (conj Hz128 (conj Hz8 (conj Hz0 (conj Hcfg0 (conj Hh' (conj Hsp (conj Hregs Hinit))))))))))))).
  Qed.
End KernelRoundtrip.
