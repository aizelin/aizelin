(** * T8 : l'état de trappe [t] détermine la machine utilisateur qui l'a produit (à son pc près modulo 4 et aux métriques près)

    DÉMONTRÉ : [trapstate_same] : si [TrapState h u t] et [TrapState h u' t], alors [u] et [u'] ont les mêmes registres,
    la même mémoire, les mêmes [xAddrs], le même journal, et [Z.land pc (-4)] égal (le [mepc] de [t] est
    [pc & ~3]).  Les [npc] et les métriques ne sont pas conservés par l'entrée de trappe.  Sert à identifier la machine
    [m] de la conclusion de [phaseS] / [ecall_exec] (T8KernelSp.v) avec celle qu'atteint un segment déterministe. *)
From Coq Require Import ZArith List Lia.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import coqutil.Map.Interface coqutil.Byte coqutil.Word.Bitwidth.
Require Import riscv.Spec.Decode riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import t8.T8Validate t8.T8Sim.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelPhase.
Local Open Scope Z_scope.

Section TU.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.

Lemma trapstate_same h u u' t :
  TrapState h u t -> TrapState h u' t ->
  RiscvMachine.getRegs (getMachine (mpbase u)) = RiscvMachine.getRegs (getMachine (mpbase u')) /\
  RiscvMachine.getMem (getMachine (mpbase u)) = RiscvMachine.getMem (getMachine (mpbase u')) /\
  RiscvMachine.getXAddrs (getMachine (mpbase u)) = RiscvMachine.getXAddrs (getMachine (mpbase u')) /\
  RiscvMachine.getLog (getMachine (mpbase u)) = RiscvMachine.getLog (getMachine (mpbase u')) /\
  Z.land (regToZ_unsigned (RiscvMachine.getPc (getMachine (mpbase u)))) (-4) =
  Z.land (regToZ_unsigned (RiscvMachine.getPc (getMachine (mpbase u')))) (-4).
Proof.
  intros (c1 & i1 & m1 & mc1 & _ & _ & _ & _ & _ & Ht1 & _ & _ & Hr1 & Hm1 & Hx1 & Hl1)
         (c2 & i2 & m2 & mc2 & _ & _ & _ & _ & _ & Ht2 & _ & _ & Hr2 & Hm2 & Hx2 & Hl2).
  pose proof (eq_trans (eq_sym Ht1) Ht2) as E.
  pose proof (f_equal (fun x => getMachine (mpbase x)) E) as Eb. cbn in Eb.
  assert (Em : m1 = m2) by exact Eb.
  subst m2.
  refine (conj _ (conj _ (conj _ (conj _ _)))).
  - rewrite <- Hr1, <- Hr2. reflexivity.
  - rewrite <- Hm1, <- Hm2. reflexivity.
  - rewrite <- Hx1, <- Hx2. reflexivity.
  - rewrite <- Hl1, <- Hl2. reflexivity.
  - pose proof (f_equal (fun x => r_mepc (mpcsrs x)) E) as Ec. cbn in Ec.
    cbv [trap_hw_i] in Ec. cbn in Ec. exact Ec.
Qed.
End TU.

Print Assumptions trapstate_same.
