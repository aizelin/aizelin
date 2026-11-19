(** * T8 (point (c) d'EcallLink) : l'[ecall] de [sys_send] est lisible à l'arrivée du segment

    [mp_as_sP] : un [mp] en relation [Rpm … (of_hw h) User] est [mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h) User].
    [ufetchable_ecall_prod] : de [UEnv c (getMem b) (getXAddrs b) h] ([c = cfgP0]) et [code_inv (getMem b) (getXAddrs b) mp]
    avec [pc mp = 0x2074] : le mot de [mp] au [pc] est l'[ecall] ([ufetchable h pc mem xa (CSRInstruction Ecall)], mot k = 29
    de [prod_prog]), et le [pc] est aligné. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Utility.Encode.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import KCompile processor.KernelProgs processor.KernelUProd processor.KernelUT processor.KernelSaves processor.KernelProg
  processor.PrivPlatform processor.PmpSpec processor.CsrSpec processor.KernelPmpProc.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8KernelSp t8.T8LinkPriv6 t8.T8LinkSegProd3 t8.T8LinkSegMain
  t8.T8LinkSegMain2 t8.T8LinkSegMain3 t8.T8LinkSegMain5 t8.T8LinkSegMain6 t8.T8LinkSegMain7 t8.T8LinkSegMain8 t8.T8LinkSegMain9.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Section E12.
  Context {mmio_spec : MMIOSpec}.

  Lemma mp_as_sP Dom h (s : st) (mp : MPrivMachine) :
    Rpm Dom (of_hw h) User s mp ->
    exists mu mcu, mp = mkMPrivMachine (mkMetricRiscvMachine mu mcu) (of_hw h) User.
  Proof.
    intros (_ & Hcs & Hmd). destruct mp as [mm csrs mode]. destruct mm as [b metrics].
    cbn [mpcsrs mpmode] in Hcs, Hmd. subst csrs mode. exists b, metrics. reflexivity.
  Qed.

  Lemma ufetchable_ecall_prod (b : RiscvMachine.RiscvMachine) c h (mp : MPrivMachine)
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP0)
    (Hinv : code_inv (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) mp)
    (Hpc : RiscvMachine.getPc (getMachine (mpbase mp)) = ZToReg 0x2074) :
    ufetchable h (RiscvMachine.getPc (getMachine (mpbase mp))) (RiscvMachine.getMem (getMachine (mpbase mp)))
      (RiscvMachine.getXAddrs (getMachine (mpbase mp))) (CSRInstruction Ecall) /\
    Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase mp))) mod 4 = 0.
  Proof.
    pose proof HU as HU'. destruct HU' as (HC & HX & Hpmp & _).
    destruct Hinv as [Hc1 Hc2].
    destruct (CodeAt_nth _ _ _ 29 (CSRInstruction Ecall) HC eq_refl) as (L & V).
    pose proof (XAt_nth _ _ _ 29 HX ltac:(lia)) as X.
    assert (E : processor.KernelSaves.adv (pcZ 0x2000) 29 = ZToReg 0x2074).
    { unfold pcZ. rewrite adv_zreg by lia. reflexivity. }
    rewrite E in L, X.
    assert (Hu : Zmod.unsigned (ZToReg 0x2074 : W) = 0x2074) by (rewrite unsigned_zreg; apply Z.mod_small; lia).
    rewrite Hpc. split; [|rewrite Hu; reflexivity].
    refine (conj (conj _ (conj _ V)) _).
    - unfold isXAddr4 in *. destruct X as (X0 & X1 & X2 & X3).
      refine (conj _ (conj _ (conj _ _))).
      + apply Hc2; [rewrite Hu; lia | exact X0].
      + apply Hc2; [ | exact X1]. rewrite (unsigned_add_small _ 1) by (try rewrite Hu; lia). rewrite Hu. lia.
      + apply Hc2; [ | exact X2]. rewrite (unsigned_add_small _ 2) by (try rewrite Hu; lia). rewrite Hu. lia.
      + apply Hc2; [ | exact X3]. rewrite (unsigned_add_small _ 3) by (try rewrite Hu; lia). rewrite Hu. lia.
    - rewrite (load_Z_ext (RiscvMachine.getMem (getMachine (mpbase mp))) (RiscvMachine.getMem b) (ZToReg 0x2074) 4); [exact L|].
      intros k Hk. apply Hc1. rewrite (unsigned_add_small _ (Z.of_nat k)) by (try rewrite Hu; lia). rewrite Hu. lia.
    - subst c. unfold pmp_fetchR. rewrite rtz_unsigned, Hu.
      exact (T8LinkSegProd3.pmp_gate_code0 h 0x2074 4 Hpmp ltac:(lia) ltac:(lia) ltac:(lia)).
  Qed.
End E12.

Print Assumptions mp_as_sP.
Print Assumptions ufetchable_ecall_prod.
