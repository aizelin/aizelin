(** * T8 (point (c) d'EcallLink) : les faits de code du crt0 du producteur, tirés de [UEnv]

    [pmp_gate_code0] : pour [h] dont la configuration PMP est celle du producteur ([PmpC cfgP0 h]), le fetch de 4 octets à une
    adresse du code ([0x2000, 0x3000)) en mode U passe la garde PMP.
    [uenv_prod_crt0] : de [UEnv c mem xa h] avec [c = cfgP0] : les trois premiers mots de [prod_prog] ([auipc], [addi],
    [jal]) sont lus à 0x2000, 0x2004, 0x2008 et décodés en ces instructions, ces adresses sont exécutables, la garde
    de fetch passe : ce sont les hypothèses de [T8LinkSegProd2.segment_crt0_free] sur la machine initiale. *)
From Coq Require Import ZArith List Lia Bool.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Utility.Encode riscv.Proofs.EncodeBound.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import KCompile processor.KernelProgs processor.KernelUProd processor.KernelSaves processor.KernelProg.
Require Import processor.PrivPlatform processor.PmpSpec processor.CsrSpec processor.KernelPmpProc.
Require Import t8.T8Validate t8.T8Sim.
Import ListNotations.
Local Open Scope Z_scope.

Lemma pmp_gate_code0 (h: HW) addr sz :
  PmpC cfgP0 h -> 0x2000 <= addr -> addr + sz <= 0x3000 -> 1 <= sz ->
  pmp_gate Fetch (of_hw h) User (ld_access Fetch) addr sz = true.
Proof.
  intros (Hcfg & A0 & A1 & A2 & A3) Hlo Hhi Hsz.
  unfold pmp_gate, ld_access, pmp_okR. cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3 of_hw].
  rewrite A0, A1, A2, A3, Hcfg.
  exact (pmp_p0_code addr sz Instr (or_intror eq_refl) Hlo Hhi Hsz).
Qed.

Print Assumptions pmp_gate_code0.
