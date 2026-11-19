(** * T8 (point (c) d'EcallLink) : la PMP laisse passer les accès à la pile du processus

    [pmp_gate_stack] : pour un matériel [h] dont la configuration PMP est celle du processus [c] ([PmpC c h], donc
    [PmpAny h] pour l'un des deux), un accès de [sz] octets, lecture ou écriture, à l'adresse [addr] de la pile du processus
    (producteur : [0x4000, 0x6000) ; consommateur : [0x6000, 0x10013000), pile et port de sortie), en mode U, passe la
    garde [pmp_gate Execute (of_hw h) User].  C'est la garde PMP [GateP] / [GrdP] des lemmes [stepGP_lbu] / [stepGP_sw]
    (T8LinkPrivG2.v) quand [cs] est [of_hw h] et [md] est [User] (la machine [G0 m mc h] de [ecall_exec_img]).
    Appuis : [pmp_p0_stack] et [pmp_p1_data] (KernelPmpProc.v). *)
From Coq Require Import ZArith List Lia.
Require Import riscv.Spec.Machine.
Require Import processor.PrivPlatform processor.PmpSpec processor.CsrSpec processor.KernelPmpProc processor.KernelUProd.
Local Open Scope Z_scope.

Lemma pmp_gate_stack c (h: HW) at_ addr sz :
  (c = cfgP0 \/ c = cfgP1) -> PmpC c h -> (at_ = Load \/ at_ = Store) -> 1 <= sz ->
  (c = cfgP0 -> 0x4000 <= addr /\ addr + sz <= 0x6000) ->
  (c = cfgP1 -> 0x6000 <= addr /\ addr + sz <= 0x10013000) ->
  pmp_gate Execute (of_hw h) User at_ addr sz = true.
Proof.
  intros Hc (Hcfg & A0 & A1 & A2 & A3) Hat Hsz R0 R1.
  unfold pmp_gate, pmp_okR, data_mode, of_hw. cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3].
  rewrite A0, A1, A2, A3, Hcfg.
  destruct Hc as [-> | ->].
  - destruct (R0 eq_refl) as [Hlo Hhi]. exact (pmp_p0_stack addr sz at_ Hat Hlo Hhi Hsz).
  - destruct (R1 eq_refl) as [Hlo Hhi]. exact (pmp_p1_data addr sz at_ Hat Hlo Hhi Hsz).
Qed.

Print Assumptions pmp_gate_stack.
