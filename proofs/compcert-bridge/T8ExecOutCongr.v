(** * T8 : [ExecOut] ne lit la machine du site de l'[ecall] que par ses registres, son [pc] et sa mémoire

    [ExecOut_congr] : si [m] et [m'] ont mêmes registres, même [pc] et même mémoire, alors [ExecOut P c0 p qs m s2 c1] donne
    [ExecOut P c0 p qs m' s2 c1].  Avec [T8TrapUniq.trapstate_same] (deux machines de même trappe ont mêmes registres, mémoire
    et [mepc]) cela transporte l'existentiel [m] des conclusions de [T8KernelSp.ecall_exec*] à la machine [mu] du segment. *)
From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.FE310ExtSpec.
Require Import KCompile KChain6.
Require Import t8.T8KernelSp.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.

Lemma ExecOut_congr (P : Params) c0 p qs (m m' : RiscvMachine.RiscvMachine) s2 c1 :
  RiscvMachine.getRegs m = RiscvMachine.getRegs m' -> RiscvMachine.getMem m = RiscvMachine.getMem m' ->
  RiscvMachine.getPc m = RiscvMachine.getPc m' ->
  ExecOut P c0 p qs m s2 c1 -> ExecOut P c0 p qs m' s2 c1.
Proof.
  intros Hr Hm Hp H.
  destruct m as [r1 p1 n1 m1 x1 l1 t1]. destruct m' as [r2 p2 n2 m2 x2 l2 t2].
  cbn in Hr, Hm, Hp. subst r2 m2 p2.
  unfold ExecOut in H |- *. cbn in H |- *. exact H.
Qed.

Print Assumptions ExecOut_congr.
