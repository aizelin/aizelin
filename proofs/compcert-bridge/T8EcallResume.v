(** * T8 (A1) : l'état réduit de la reprise après un [ecall] et le contrat de [stepsEc]

    DÉMONTRÉ : [ecall_resume_prod] : soit [m2] la machine de reprise ([ExecOut] de [ecall_exec_img]) : [DomU] est dans sa
    mémoire et [getNextPc m2 = getPc m2 + 4].  Alors [s' := reduce m2] vérifie [EcallLink s' m2] ([Rm DomU (start s') m2] car
    [start (reduce m2) = reduce m2], et [Rz] par [reduce_Rm]) ; si le contrat du noyau [Hk] (la forme de la conclusion de
    [T8End.ecall_end_to_end_at], pour la mémoire [mm] confinée) tient pour tout [s'] en relation avec [m2], on obtient
    [ecall_contract_at addr mm s (getReg m2 11) s'] pour ce [s'] : registres inchangés sauf [a1 = w], [pc s' = pc s + 4]
    et mémoire de CompCert préservée ([ecall_contract_at], T8ExtConf.v).

    HYPOTHÈSES EXPLICITES : [EcallLink s m] (T8EcallLinkFinal), [Hnpc2], [Hdom2] (de [ExecOut] : [DomU] en mémoire),
    [Hk]. *)
From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.FE310ExtSpec.
Require Import KCompile.
Require Import compcert.common.Memory compcert.common.Values.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Ext t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8ExtConf t8.T8End.
Import ListNotations.
Local Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance FE310ExtSpec.FE310_mmio.

Section Resume.
  Theorem ecall_resume_prod (UR : W -> Prop) (addr : compcert.common.Values.block -> Z -> Z)
    (mm : compcert.common.Memory.Mem.mem) (s : st) (m m2 : RiscvMachine.RiscvMachine) :
    (forall a, DomU a -> exists y, map.get (RiscvMachine.getMem m2) a = Some y) ->
    RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4) ->
    (forall s s' : st, EcallLink s m -> EcallLink s' m2 -> Confined UR addr mm ->
       ecall_contract_at addr mm s (getReg (RiscvMachine.getRegs m2) 11) s') ->
    EcallLink s m -> Confined UR addr mm ->
    exists s', EcallLink s' m2 /\ ecall_contract_at addr mm s (getReg (RiscvMachine.getRegs m2) 11) s'.
  Proof.
    intros Hdom2 Hnpc2 Hk Hl C.
    destruct (reduce_Rm (MP := KCompile.mem32) (Regs := KCompile.localsL32) DomU m2 Hdom2) as (R & Z).
    assert (Hst : start (reduce m2) = reduce m2).
    { unfold start, reduce. cbn [pc]. rewrite Hnpc2. reflexivity. }
    assert (Hl2 : EcallLink (reduce m2) m2).
    { split; [|exact Z]. rewrite Hst. exact R. }
    exists (reduce m2). split; [exact Hl2|].
    exact (Hk s (reduce m2) Hl Hl2 C).
  Qed.
End Resume.

Print Assumptions ecall_resume_prod.
