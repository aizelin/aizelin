(** * T8 (point (c) d'EcallLink) : lecture, xaddr et gardes PMP de la [k]-ième instruction de [prod_prog]

    [uenv_prod_fetch] : de [UEnv c mem xa h] ([c = cfgP0]) et [nth_error prod_prog k = Some i] ([k < 39]) : l'instruction [i]
    est lue à l'adresse [0x2000 + 4k], décodée en [i] pour un mot [w], l'adresse est exécutable et la garde PMP de fetch
    passe ; c'est le [CodeAtP] de chaque pas de [main_path_prod] (T8LinkSegMain.v).
    [pmp_load_code0] : une lecture (octet, mot) dans le code du producteur [0x2000, 0x3000) passe la garde PMP en mode U
    ([lbu] de [msg]). *)
From Coq Require Import ZArith List Lia Bool.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Utility.Encode riscv.Proofs.EncodeBound.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import KCompile processor.KernelProgs processor.KernelUProd processor.KernelSaves processor.KernelProg
  processor.PrivPlatform processor.PmpSpec processor.CsrSpec processor.KernelPmpProc.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8LinkSegProd3.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Lemma pmp_load_code0 (h: HW) at_ addr sz :
  PmpC cfgP0 h -> (at_ = Load \/ at_ = Instr) -> 0x2000 <= addr -> addr + sz <= 0x3000 -> 1 <= sz ->
  pmp_gate Execute (of_hw h) User at_ addr sz = true.
Proof.
  intros (Hcfg & A0 & A1 & A2 & A3) Hat Hlo Hhi Hsz.
  unfold pmp_gate, pmp_okR, data_mode. cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3 of_hw].
  rewrite A0, A1, A2, A3, Hcfg.
  exact (pmp_p0_code addr sz at_ Hat Hlo Hhi Hsz).
Qed.

Section Fetch.
  Context {mmio_spec : MMIOSpec}.

  Lemma add4_zreg a : 0 <= a -> a + 4 < 4294967296 -> Zmod.add (ZToReg a) 4 = ZToReg (a + 4).
  Proof.
    intros H0 H1. apply Zmod.unsigned_inj. rewrite Zmod.unsigned_add.
    rewrite !unsigned_zreg. change (Zmod.unsigned (4 : Zmod 4294967296)) with 4.
    rewrite Z.add_mod_idemp_l by lia. reflexivity.
  Qed.

  Lemma adv_zreg k : forall a, 0 <= a -> a + 4 * Z.of_nat k < 4294967296 -> processor.KernelSaves.adv (ZToReg a) k = ZToReg (a + 4 * Z.of_nat k).
  Proof.
    induction k as [|k IH]; intros a H0 H1.
    - cbn. f_equal. lia.
    - cbn [processor.KernelSaves.adv]. rewrite add4_zreg by lia. rewrite IH by lia. f_equal. lia.
  Qed.
End Fetch.

Print Assumptions pmp_load_code0.
Print Assumptions adv_zreg.
