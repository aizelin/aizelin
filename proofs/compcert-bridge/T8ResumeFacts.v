(** * T8 (A2) : la machine de reprise de [ecall_exec] : [npc], [UEnv] et domaine

    DÉMONTRÉ : [resume_facts] : [ExecOut … s2] (la machine de reprise [m2]) et [NextRound … s2] (le tour suivant : [Dyn],
    [UHi], [getNextPc], …) portent sur le même état [s2] : on en tire, pour la machine de reprise [m2] :
    - [getNextPc m2 = getPc m2 + 4] (la seule hypothèse non-noyau de [T8EcallResume.ecall_resume_prod]) ;
    - [UEnv (h_pmpcfg0 h22) (getMem m2) (getXAddrs m2) h22] (le code, le rodata et les adresses exécutables du programme,
      par [UEnv_of_Dyn]), pour que le segment suivant reparte avec [code_inv] / [CodeAtP] ;
    - [DomU] dans la mémoire de [m2] (de [ExecOut]) ;
    et [Dyn P curp2 ctxs2 qs2 R2 m2 mc2 h22] pour le tour suivant. *)
From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.FE310ExtSpec.
Require Import processor.PrivPlatform processor.CsrSpec.
Require Import KCompile KChain4 KChain5 KChain6 KChain7 KChain8 KChain9 KChain10 KImageLayout KImageEx.
Require Import processor.KernelUProd processor.KernelUSys processor.KernelPmpProc processor.KernelPmpSnip processor.KernelUSysR.
Require Import riscv.Platform.MetricMinimalMMIO riscv.Spec.Decode riscv.Spec.CSRField riscv.Spec.Machine.
Require Import t8.T8Validate t8.T8Sim t8.T8Real t8.T8Kernel t8.T8KernelSp.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.

Theorem resume_facts (P : Params) (HS2 : Stat2 P) c0 p qs m s2 c1 cs curp ctxs :
  ExecOut P c0 p qs m s2 c1 -> NextRound P cs curp ctxs s2 ->
  exists curp2 ctxs2 qs2 R2 m2 mc2 h22,
    s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
    Dyn P curp2 ctxs2 qs2 R2 m2 mc2 h22 /\
    RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4) /\
    UEnv (h_pmpcfg0 h22) (RiscvMachine.getMem m2) (RiscvMachine.getXAddrs m2) h22 /\
    (forall x, DomU x -> map.get (RiscvMachine.getMem m2) x <> None).
Proof.
  intros (m2 & mc2 & h2 & Es & _ & _ & _ & _ & _ & _ & HDom & _)
         (curp2 & ctxs2 & qs2 & R2 & m2' & mc2' & h22 & Es' & HD2 & Hp & Huh & Hnpc & _).
  pose proof Es' as Es0.
  rewrite Es in Es'.
  assert (Em : m2 = m2') by exact (f_equal (fun x => getMachine (mpbase x)) Es').
  subst m2'.
  exists curp2, ctxs2, qs2, R2, m2, mc2', h22.
  refine (conj Es0 (conj HD2 (conj Hnpc (conj (UEnv_of_Dyn P curp2 ctxs2 qs2 R2 m2 mc2' h22 HS2 HD2 Huh) _)))).
  intros x Hx. exact (proj2 (HDom x Hx)).
Qed.

Print Assumptions resume_facts.
