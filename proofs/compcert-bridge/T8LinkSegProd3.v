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


Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Section FromUEnv.
  Context {mmio_spec : MMIOSpec}.

  Lemma addr_add4_a : Zmod.add (pcZ 0x2000) 4 = ZToReg 8196.
  Proof. apply Zmod.unsigned_inj. vm_compute. reflexivity. Qed.
  Lemma addr_add4_b : Zmod.add (ZToReg 8196) 4 = ZToReg 8200.
  Proof. apply Zmod.unsigned_inj. vm_compute. reflexivity. Qed.

  Lemma fetched_word (i : Instruction) (mem : KCompile.mem32) a :
    verify i RV32IM -> Memory.load_Z mem a 4 = Some (encode i) ->
    exists w : W, decode RV32IM (Zmod.unsigned w) = i /\ Memory.load_Z mem a 4 = Some (Zmod.unsigned w).
  Proof.
    intros Hv HL. exists (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) (encode i)). split.
    - exact (decode_fetched i (encode i) Hv eq_refl).
    - pose proof (encode_range i) as R. rewrite Zmod.unsigned_of_Z, Z.mod_small.
      + exact HL.
      + change (2 ^ (8 * Z.of_nat 4)) with 4294967296. exact R.
  Qed.

  Lemma uenv_prod_crt0 (b : RiscvMachine.RiscvMachine) c xa h
    (HU : UEnv c (RiscvMachine.getMem b) xa h) (Hc : c = cfgP0) :
    exists w0 w1 w2 : W,
      decode RV32IM (Zmod.unsigned w0) = IInstruction (Auipc 2 16384) /\
      decode RV32IM (Zmod.unsigned w1) = IInstruction (Addi 2 2 0) /\
      decode RV32IM (Zmod.unsigned w2) = IInstruction (Jal 1 16) /\
      Memory.load_Z (RiscvMachine.getMem b) (ZToReg 8192) 4 = Some (Zmod.unsigned w0) /\
      Memory.load_Z (RiscvMachine.getMem b) (ZToReg 8196) 4 = Some (Zmod.unsigned w1) /\
      Memory.load_Z (RiscvMachine.getMem b) (ZToReg 8200) 4 = Some (Zmod.unsigned w2) /\
      isXAddr4 (ZToReg 8192) xa /\ isXAddr4 (ZToReg 8196) xa /\ isXAddr4 (ZToReg 8200) xa /\
      pmp_gate Fetch (of_hw h) User (ld_access Fetch) 8192 4 = true /\
      pmp_gate Fetch (of_hw h) User (ld_access Fetch) 8196 4 = true /\
      pmp_gate Fetch (of_hw h) User (ld_access Fetch) 8200 4 = true.
  Proof.
    destruct HU as (HC & HX & Hpmp & _). subst c.
    unfold prod_prog in HC. cbn [CodeAt] in HC. destruct HC as (L0 & V0 & L1 & V1 & L2 & V2 & _).
    cbn [XAt] in HX. destruct HX as (X0 & X1 & X2 & _).
    rewrite addr_add4_a in L1, X1. rewrite addr_add4_a, addr_add4_b in L2, X2.
    destruct (fetched_word _ _ _ V0 L0) as (w0 & D0 & M0).
    destruct (fetched_word _ _ _ V1 L1) as (w1 & D1 & M1).
    destruct (fetched_word _ _ _ V2 L2) as (w2 & D2 & M2).
    exists w0, w1, w2. refine (conj D0 (conj D1 (conj D2 (conj M0 (conj M1 (conj M2 (conj X0 (conj X1 (conj X2 _))))))))).
    repeat split; apply pmp_gate_code0; try exact Hpmp; lia.
  Qed.
End FromUEnv.

Print Assumptions uenv_prod_crt0.
