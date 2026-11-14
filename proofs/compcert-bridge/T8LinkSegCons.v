(** * T8 (point (c) d'EcallLink) : le crt0 du consommateur sur la machine privilégiée, depuis [UEnv]

    Pendant de T8LinkSegProd3.v et T8LinkSegProd4.v pour le consommateur (base 0x3000, [imm] = 20480, configuration
    PMP [cfgP1], code dans [0x3000, 0x4000)).
    [pmp_gate_code1] : le fetch en mode U dans le code du consommateur passe la garde PMP.
    [uenv_cons_crt0] : de [UEnv c mem xa h] ([c = cfgP1]) : les trois premiers mots de [cons_prog] sont lus à 0x3000,
    0x3004, 0x3008, décodés, exécutables, et la garde de fetch passe.
    [cons_crt0_priv] : la machine privilégiée [G0 b mc h] exécute [runN 3] de façon déterministe ; l'unique résultat a la
    même mémoire et les mêmes xaddrs que [b] et est en relation [Rpm DomU] avec l'état réduit de [cons_crt0]. *)
From Coq Require Import ZArith List Lia Bool.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Primitives riscv.Utility.Encode riscv.Proofs.EncodeBound.
Require Import riscv.Platform.MetricLogging riscv.Platform.Run riscv.Platform.MetricRiscvMachine riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import KCompile processor.KernelProgs processor.KernelUProd processor.KernelSaves processor.KernelProg
  processor.PrivPlatform processor.PmpSpec processor.CsrSpec processor.KernelPmpProc.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkDet t8.T8LinkPriv t8.T8LinkPriv6
  t8.T8LinkPriv7 t8.T8LinkSegProd2 t8.T8LinkSegProd3 t8.T8LinkStart3.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Arguments det_run : simpl never.

Lemma pmp_gate_code1 (h: HW) addr sz :
  PmpC cfgP1 h -> 0x3000 <= addr -> addr + sz <= 0x4000 -> 1 <= sz ->
  pmp_gate Fetch (of_hw h) User (ld_access Fetch) addr sz = true.
Proof.
  intros (Hcfg & A0 & A1 & A2 & A3) Hlo Hhi Hsz.
  unfold pmp_gate, ld_access, pmp_okR. cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3 of_hw].
  rewrite A0, A1, A2, A3, Hcfg.
  exact (pmp_p1_code addr sz Instr (or_intror eq_refl) Hlo Hhi Hsz).
Qed.

Section Cons.
  Context {mmio_spec : MMIOSpec}.

  Lemma caddr_a : Zmod.add (pcZ 0x3000) 4 = ZToReg 12292.
  Proof. apply Zmod.unsigned_inj. vm_compute. reflexivity. Qed.
  Lemma caddr_b : Zmod.add (ZToReg 12292) 4 = ZToReg 12296.
  Proof. apply Zmod.unsigned_inj. vm_compute. reflexivity. Qed.

  Lemma uenv_cons_crt0 (b : RiscvMachine.RiscvMachine) c xa h
    (HU : UEnv c (RiscvMachine.getMem b) xa h) (Hc : c = cfgP1) :
    exists w0 w1 w2 : W,
      decode RV32IM (Zmod.unsigned w0) = IInstruction (Auipc 2 20480) /\
      decode RV32IM (Zmod.unsigned w1) = IInstruction (Addi 2 2 0) /\
      decode RV32IM (Zmod.unsigned w2) = IInstruction (Jal 1 16) /\
      Memory.load_Z (RiscvMachine.getMem b) (ZToReg 12288) 4 = Some (Zmod.unsigned w0) /\
      Memory.load_Z (RiscvMachine.getMem b) (ZToReg 12292) 4 = Some (Zmod.unsigned w1) /\
      Memory.load_Z (RiscvMachine.getMem b) (ZToReg 12296) 4 = Some (Zmod.unsigned w2) /\
      isXAddr4 (ZToReg 12288) xa /\ isXAddr4 (ZToReg 12292) xa /\ isXAddr4 (ZToReg 12296) xa /\
      pmp_gate Fetch (of_hw h) User (ld_access Fetch) 12288 4 = true /\
      pmp_gate Fetch (of_hw h) User (ld_access Fetch) 12292 4 = true /\
      pmp_gate Fetch (of_hw h) User (ld_access Fetch) 12296 4 = true.
  Proof.
    destruct HU as (_ & _ & Hpmp & _ & _ & _ & HC & HX & _). subst c.
    unfold cons_prog in HC. cbn [CodeAt] in HC. destruct HC as (L0 & V0 & L1 & V1 & L2 & V2 & _).
    cbn [XAt] in HX. destruct HX as (X0 & X1 & X2 & _).
    rewrite caddr_a in L1, X1. rewrite caddr_a, caddr_b in L2, X2.
    destruct (fetched_word _ _ _ V0 L0) as (w0 & D0 & M0).
    destruct (fetched_word _ _ _ V1 L1) as (w1 & D1 & M1).
    destruct (fetched_word _ _ _ V2 L2) as (w2 & D2 & M2).
    exists w0, w1, w2. refine (conj D0 (conj D1 (conj D2 (conj M0 (conj M1 (conj M2 (conj X0 (conj X1 (conj X2 _))))))))).
    repeat split; apply pmp_gate_code1; try exact Hpmp; lia.
  Qed.

  Theorem cons_crt0_priv (b : RiscvMachine.RiscvMachine) c h mc
    (HU : UEnv c (RiscvMachine.getMem b) (RiscvMachine.getXAddrs b) h) (Hc : c = cfgP1)
    (Hpc : RiscvMachine.getPc b = pcZ 0x3000) (Hnpc : RiscvMachine.getNextPc b = Utility.add (RiscvMachine.getPc b) (ZToReg 4)) :
    exists mp', det_run interp_action_priv (runN 3)
        (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) tt mp' /\
      same_base (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) mp' /\
      exists s', Rpm DomU (of_hw h) User (start s') mp' /\
        (pc s' = ZToReg (12288 + 8 + 16) /\ npc s' = ZToReg (12288 + 8 + 16) /\
         regs s' 1 = ZToReg (12288 + 12) /\ regs s' 2 = ZToReg (12288 + 20480) /\
         forall x, x <> 1 -> x <> 2 -> regs s' x = regs (reduce b) x).
  Proof.
    destruct (start_rm b c (RiscvMachine.getXAddrs b) h HU) as (Rm0 & _).
    destruct (uenv_cons_crt0 b c (RiscvMachine.getXAddrs b) h HU Hc) as (w0 & w1 & w2 & D0 & D1 & D2 & L0 & L1 & L2 & X0 & X1 & X2 & G0 & G1 & G2).
    assert (Hst : start (reduce b) = reduce b).
    { unfold start, reduce. cbn [pc]. rewrite <- Hnpc. reflexivity. }
    assert (Rp : Rpm DomU (of_hw h) User (start (reduce b)) (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User)).
    { rewrite Hst. refine (conj Rm0 (conj eq_refl eq_refl)). }
    assert (Hpcs : pc (reduce b) = ZToReg 12288) by (unfold reduce; cbn [pc]; rewrite Hpc; reflexivity).
    exact (segment_crt0_free DomU (of_hw h) User 12288 20480 16 ltac:(lia) ltac:(vm_compute; reflexivity) ltac:(lia)
             ltac:(vm_compute; reflexivity) ltac:(lia) (reduce b) (mkMPrivMachine (mkMetricRiscvMachine b mc) (of_hw h) User) Hpcs Rp
             w0 w1 w2 D0 D1 D2 L0 L1 L2 X0 X1 X2 G0 G1 G2).
  Qed.
End Cons.

Print Assumptions cons_crt0_priv.
