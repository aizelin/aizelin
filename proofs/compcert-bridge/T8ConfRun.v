(** * T8 : mémoires des exécutions concrètes du producteur et du consommateur : confinement

    DÉMONTRÉ : la mémoire [T8Prod.mD] (celle de toute la boucle du producteur après le cadre de [main], [producer_run_loop]) et la
    mémoire [T8Cons.mC] (celle du consommateur, [consumer_run_loop], [consumer_msg_prefix]) sont [Confined] pour la région
    [OwnSt c ∪ CodeReg] de leur processus ([c = cfgP0] / [cfgP1]) et l'adresse plate de leur programme : ce sont les mémoires que
    voit l'[ecall] des routines [sys_*] dans ces exécutions.  C'est [T8Conf.confined_prod] / [confined_cons] (toute mémoire qui
    vérifie [Vinv]) appliqué à [T8Prod.Vinv_D] / [T8Cons.Vinv_C] (invariant établi par l'allocation du cadre et ses écritures).

    NON FAIT ICI : brancher ces lemmes sur le contrat [ecall_contract_conf] des boucles (il faut le [stepsE] confiné de
    T8ExtConf.v, branche t8-kernel-link). *)
From Coq Require Import ZArith List Lia Bool.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import t8.T8Sim t8.T8Link t8.T8Mem t8.T8Kernel t8.T8KernelSp t8.T8Conf.
Require Import processor.KernelPmpProc processor.KernelPmpSnip processor.KernelUProd processor.KernelUSysR.
Require t8.T8Producer t8.T8Consumer t8.T8Prod t8.T8Cons.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memdata compcert.common.Memory
  compcert.common.Globalenvs.
Local Open Scope Z_scope.

Lemma confined_mD (Hp: Archi.ptr64 = false) (m0: Memory.Mem.mem) (Hm0: Genv.init_mem (T8Prod.prog Hp) = Some m0) :
  Confined (fun a => OwnSt cfgP0 a \/ CodeReg a) (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) (T8Prod.mD m0).
Proof. exact (confined_prod Hp _ (T8Prod.Vinv_D Hp m0 Hm0)). Qed.

Lemma confined_mC (Hp: Archi.ptr64 = false) (m0: Memory.Mem.mem) (Hm0: Genv.init_mem (T8Cons.prog Hp) = Some m0) :
  Confined (fun a => OwnSt cfgP1 a \/ CodeReg a) (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) (T8Cons.mC m0).
Proof. exact (confined_cons Hp _ (T8Cons.Vinv_C Hp m0 Hm0)). Qed.

Print Assumptions confined_mD.
Print Assumptions confined_mC.
