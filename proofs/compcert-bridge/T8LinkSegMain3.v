(** * T8 (point (c) d'EcallLink) : la [k]-ième instruction de [prod_prog] depuis [UEnv] (lecture, décodage, xaddr, garde de fetch)

    [uenv_prod_fetch] : de [UEnv c mem xa h] ([c = cfgP0]) et [nth_error prod_prog k = Some (IInstruction i)] ([k < 39]) :
    il existe un mot [w] décodé en [i], lu à [0x2000 + 4k], dont l'adresse est exécutable et dont le fetch passe la garde PMP
    en mode U.  C'est [CodeAtP] (T8LinkPriv6.v) de chacun des 13 pas de [main_path_prod] (T8LinkSegMain.v) à l'adresse
    [0x2000 + 4k]. *)
From Coq Require Import ZArith List Lia Bool.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Utility.Encode riscv.Proofs.EncodeBound.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import KCompile processor.KernelProgs processor.KernelUProd processor.KernelSaves processor.KernelProg
  processor.PrivPlatform processor.PmpSpec processor.CsrSpec processor.KernelPmpProc.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8LinkSegProd3 t8.T8LinkSegMain2.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Section Nth.
  Context {mmio_spec : MMIOSpec}.

  Lemma CodeAt_nth (mem : KCompile.mem32) : forall prog (pc : W) k i,
    CodeAt mem pc prog -> nth_error prog k = Some i ->
    Memory.load_Z mem (processor.KernelSaves.adv pc k) 4 = Some (encode i) /\ verify i RV32IM.
  Proof.
    induction prog as [|j prog IH]; intros pc k i HC Hn; [destruct k; discriminate|].
    cbn [CodeAt] in HC. destruct HC as (Hl & Hv & HC').
    destruct k as [|k]; cbn in Hn.
    - injection Hn as <-. cbn [processor.KernelSaves.adv]. exact (conj Hl Hv).
    - cbn [processor.KernelSaves.adv]. exact (IH _ k i HC' Hn).
  Qed.

  Lemma XAt_nth (xa : XAddrs) : forall n (pc : W) k,
    XAt xa pc n -> (k < n)%nat -> isXAddr4 (processor.KernelSaves.adv pc k) xa.
  Proof.
    induction n as [|n IH]; intros pc k HX Hk; [lia|].
    cbn [XAt] in HX. destruct HX as (Hx & HX').
    destruct k as [|k]; cbn [processor.KernelSaves.adv].
    - exact Hx.
    - exact (IH _ k HX' ltac:(lia)).
  Qed.

  Lemma uenv_prod_fetch (b : RiscvMachine.RiscvMachine) c xa h
    (HU : UEnv c (RiscvMachine.getMem b) xa h) (Hc : c = cfgP0) k i
    (Hk : nth_error prod_prog k = Some i) (Hlt : (k < 39)%nat) :
    exists w : W, decode RV32IM (Zmod.unsigned w) = i /\
      Memory.load_Z (RiscvMachine.getMem b) (ZToReg (0x2000 + 4 * Z.of_nat k)) 4 = Some (Zmod.unsigned w) /\
      isXAddr4 (ZToReg (0x2000 + 4 * Z.of_nat k)) xa /\
      pmp_gate Fetch (of_hw h) User (ld_access Fetch) (0x2000 + 4 * Z.of_nat k) 4 = true.
  Proof.
    destruct HU as (HC & HX & Hpmp & _). subst c.
    destruct (CodeAt_nth _ _ _ _ _ HC Hk) as (L & V).
    pose proof (XAt_nth _ _ _ k HX Hlt) as X.
    assert (E : processor.KernelSaves.adv (pcZ 0x2000) k = ZToReg (0x2000 + 4 * Z.of_nat k)).
    { unfold pcZ. rewrite adv_zreg; [reflexivity | lia | lia]. }
    rewrite E in L, X.
    destruct (fetched_word _ _ _ V L) as (w & D & M).
    exists w. refine (conj D (conj M (conj X _))).
    apply pmp_gate_code0; [exact Hpmp | lia | lia | lia].
  Qed.
End Nth.

Print Assumptions uenv_prod_fetch.
