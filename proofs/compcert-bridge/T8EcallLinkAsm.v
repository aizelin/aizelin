(** * T8 : assemblage de la partie « trappe » d'[EcallLink]

    DÉMONTRÉ : [ecall_link_trap] : soit [u] la machine utilisateur qu'atteint le segment déterministe (relation de
    sortie [Rpm DomU cs User (start s) u]), [t] l'état de trappe qu'elle produit ([TrapState h u t]) et [m] la machine de
    [phaseS] / [ecall_exec] ([TrapState h m t]) ; si [pc u] et [pc m] sont alignés, alors
    [exists n, Rm DomU (mkst (regs s) (pc s) n) (getMachine (mpbase m))] ([n := getNextPc m] : l'entrée de trappe perd le
    [npc], que le contrat ne lit pas) : la machine de trappe [m] est en relation avec l'état réduit [s].
    Utilise [T8TrapUniq.trapstate_same] (l'entrée de trappe garde registres, mémoire, [xAddrs], journal et [mepc]).

    NON FAIT (hypothèses explicites) : [TrapState h u t] pour la machine atteinte par le segment (sémantique de l'[ecall]
    dans la machine privilégiée, côté [xs_run1_unique]) ; la sortie du segment [Rpm …] (segment_main_prod). *)
From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Byte coqutil.Word.Bitwidth.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MinimalMMIO.
Require Import riscv.Spec.CSRField riscv.Spec.Machine.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelPhase.
Require Import t8.T8Validate t8.T8Sim t8.T8Real t8.T8Kernel t8.T8TrapUniq.
Local Open Scope Z_scope.

Section ELA.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.

  Theorem ecall_link_trap Dom cs h s (u m t : MPrivMachine) :
    TrapState h u t -> TrapState h m t ->
    Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase u))) mod 4 = 0 ->
    Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase m))) mod 4 = 0 ->
    Rpm Dom cs User (start s) u ->
    exists n, Rm Dom (mkst (regs s) (pc s) n) (getMachine (mpbase m)).
  Proof.
    intros TU TM Hau Ham R.
    destruct R as ((R1 & R2 & R3 & R4 & R5) & _ & _).
    destruct (trapstate_same h u m t TU TM) as (Er & Em & Ex & El & Epc).
    assert (Epc' : RiscvMachine.getPc (getMachine (mpbase u)) = RiscvMachine.getPc (getMachine (mpbase m))).
    { apply Zmod.unsigned_inj.
      exact (eq_trans (eq_sym (land_m4 _ Hau)) (eq_trans Epc (land_m4 _ Ham))). }
    refine (ex_intro _ (RiscvMachine.getNextPc (getMachine (mpbase m))) _).
    refine (conj _ (conj _ (conj _ (conj _ _)))).
    - intros r Hr. rewrite <- Er. exact (R1 r Hr).
    - rewrite <- Epc'. exact R2.
    - reflexivity.
    - rewrite <- Em. exact R4.
    - rewrite <- Em. exact R5.
  Qed.
End ELA.

Print Assumptions ecall_link_trap.
