(** * Entrée en trap côté spécification : ECALL et EBREAK *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia List.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth riscv.Utility.FreeMonad riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteCSR riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRGetSet.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.MetricRiscvMachine.
Require Import processor.PrivPlatform processor.SpecExec.
Require Import Aizelin.Sail.SailSpec Aizelin.Sail.SailCsrSpec Aizelin.Sail.SailSpecJump Aizelin.Sail.SailMretSpec.
Require Import Stdlib.Strings.String Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Local Open Scope Z_scope.

Definition raised_regs (code pc: Z) (r: PrivRegs) : PrivRegs :=
  set_mcc (set_mepc (set_mpie (set_mpp (set_mtval r 0) (encodePrivMode Machine)) 0) pc) code.

Lemma trap_fields (md: PrivMode) (code pcz: Z) (cs: PrivRegs) :
  let r' := trap_final md (raised_regs code pcz cs) in
  r_mscratch r' = r_mscratch cs /\ r_mepc r' = Z.land pcz (-4) /\ r_mtval r' = 0 /\ r_mtvb r' = r_mtvb cs /\ r_mtvm r' = r_mtvm cs
  /\ r_mcc r' = code /\ r_mci r' = 0 /\ r_mie r' = 0 /\ r_mpie r' = r_mie cs /\ r_mpp r' = encodePrivMode md
  /\ r_pmpcfg0 r' = r_pmpcfg0 cs /\ r_pmpaddr0 r' = r_pmpaddr0 cs /\ r_pmpaddr1 r' = r_pmpaddr1 cs /\ r_pmpaddr2 r' = r_pmpaddr2 cs
  /\ r_pmpaddr3 r' = r_pmpaddr3 cs /\ r_mprv r' = r_mprv cs.
Proof.
  destruct cs. cbv zeta. vm_compute. repeat split; reflexivity.
Qed.


Section T.
  Context {Mem: map.map (bits 32) Init.Byte.byte} {Registers: map.map Register (bits 32)}.
  Context {Regs_ok: map.ok Registers}.

  Lemma ef_getPC s : exec_free getPC s = ONormal (spc s) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_getCSRField_MTVecBase s : exec_free (getCSRField MTVecBase) s = ONormal (r_mtvb (mpcsrs s)) s.
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_setCSRField_MTVal v s : exec_free (setCSRField MTVal v) s = ONormal tt (mkMPrivMachine (mpbase s) (set_mtval (mpcsrs s) v) (mpmode s)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_setCSRField_MEPC v s : exec_free (setCSRField MEPC v) s = ONormal tt (mkMPrivMachine (mpbase s) (set_mepc (mpcsrs s) v) (mpmode s)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_setCSRField_MCauseCode v s : exec_free (setCSRField MCauseCode v) s = ONormal tt (mkMPrivMachine (mpbase s) (set_mcc (mpcsrs s) v) (mpmode s)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_setCSRField_MPP v s : exec_free (setCSRField MPP v) s = ONormal tt (mkMPrivMachine (mpbase s) (set_mpp (mpcsrs s) v) (mpmode s)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.
  Lemma ef_setCSRField_MPIE v s : exec_free (setCSRField MPIE v) s = ONormal tt (mkMPrivMachine (mpbase s) (set_mpie (mpcsrs s) v) (mpmode s)).
  Proof. destruct s as [b cs md]. destruct b as [m mt]. vm_compute. reflexivity. Qed.

  Ltac sb L := rewrite exec_free_bind, L; cbv iota beta; cbn [mpcsrs mpbase mpmode].

  Lemma ef_end (s: MPrivMachine) : trap_okb (mpcsrs s) = true ->
    exists s', exec_free (endCycleEarly unit) s = OEarly s' /\ mpcsrs s' = trap_final (mpmode s) (mpcsrs s)
      /\ mpmode s' = Spec.Machine.Machine /\ spc s' = snpc s /\ snpc s' = Zmod.add (snpc s) 4 /\ sregs s' = sregs s.
  Proof.
    intros H. destruct s as [[m mt] cs md]. cbn in H. eexists. split.
    - cbv -[trap_okb finalize_trap]. rewrite H. reflexivity.
    - destruct m. cbv [finalize_trap MinimalMMIO.updatePc RiscvMachine.withPc RiscvMachine.withNextPc]. unfold spc, snpc, sregs. cbn. repeat split; reflexivity.
  Qed.

  Lemma regToZ_ZToReg_code (code: Z) : 0 <= code < 2 ^ 32 -> regToZ_unsigned (ZToReg code) = code.
  Proof.
    intros H. change (regToZ_unsigned (ZToReg code)) with (Zmod.unsigned (Zmod.of_Z (2 ^ 32) code)).
    rewrite Zmod.unsigned_of_Z. apply Z.mod_small. lia.
  Qed.

  Lemma exec_raise (code: Z) (s: MPrivMachine) : 0 <= code < 2 ^ 32 ->
    trap_okb (raised_regs code (regToZ_unsigned (spc s)) (mpcsrs s)) = true ->
    exists s', exec_free (Spec.Machine.raiseException (ZToReg 0) (ZToReg code) : free _ _ unit) s = OEarly s'
      /\ mpcsrs s' = trap_final (mpmode s) (raised_regs code (regToZ_unsigned (spc s)) (mpcsrs s))
      /\ mpmode s' = Spec.Machine.Machine
      /\ spc s' = ZToReg (r_mtvb (mpcsrs s) * 4) /\ snpc s' = Zmod.add (ZToReg (r_mtvb (mpcsrs s) * 4)) 4 /\ sregs s' = sregs s.
  Proof.
    intros Hc Hok.
    cbv [Spec.Machine.raiseException Spec.Machine.raiseExceptionWithInfo].
    sb ef_getPC. sb ef_getCSRField_MTVecBase. sb ef_setCSRField_MTVal. sb ef_setCSRField_MPP. sb ef_setCSRField_MPIE.
    sb ef_setCSRField_MEPC. sb ef_setCSRField_MCauseCode.
    rewrite exec_free_bind.
    destruct (exec_setpc2 (ZToReg (r_mtvb (mpcsrs s) * 4))
      {| mpbase := mpbase s;
         mpcsrs := set_mcc (set_mepc (set_mpie (set_mpp (set_mtval (mpcsrs s) (regToZ_unsigned (ZToReg 0))) (encodePrivMode Machine)) 0)
                      (regToZ_unsigned (spc s))) (regToZ_unsigned (ZToReg code));
         mpmode := mpmode s |}) as (s1 & E1 & P1 & N1 & R1 & C1 & M1).
    rewrite E1. cbv iota. cbn [mpcsrs mpmode] in C1, M1.
    assert (E0 : regToZ_unsigned (ZToReg 0) = 0) by reflexivity. rewrite E0 in C1.
    rewrite (regToZ_ZToReg_code code Hc) in C1.
    assert (Hok1 : trap_okb (mpcsrs s1) = true) by (rewrite C1; exact Hok).
    destruct (ef_end s1 Hok1) as (s' & E2 & C2 & M2 & P2 & N2 & R2).
    exists s'. split; [exact E2|]. split.
    - rewrite C2, C1, M1. reflexivity.
    - split; [exact M2|]. split.
      + rewrite P2. exact N1.
      + split.
        * rewrite N2, N1. reflexivity.
        * rewrite R2, R1. reflexivity.
  Qed.

  Lemma trap_okb_raised (code pc: Z) (r: PrivRegs) : (code = 2 \/ code = 3 \/ code = 8 \/ code = 11) ->
    trap_okb (raised_regs code pc r) = true.
  Proof.
    intros [H|[H|[H|H]]]; subst code; unfold trap_okb, raised_regs; reflexivity.
  Qed.

  Definition trap_result (s s': MPrivMachine) (code: Z) : Prop :=
    mpcsrs s' = trap_final (mpmode s) (raised_regs code (regToZ_unsigned (spc s)) (mpcsrs s))
    /\ mpmode s' = Spec.Machine.Machine
    /\ spc s' = ZToReg (r_mtvb (mpcsrs s) * 4) /\ snpc s' = Zmod.add (ZToReg (r_mtvb (mpcsrs s) * 4)) 4 /\ sregs s' = sregs s.

  Lemma exec_Ecall (s: MPrivMachine) (code: Z) :
    (mpmode s = Spec.Machine.Machine /\ code = 11) \/ (mpmode s = Spec.Machine.User /\ code = 8) ->
    exists s', exec_free (Execute.execute (CSRInstruction Ecall)) s = OEarly s' /\ trap_result s s' code.
  Proof.
    intros H.
    change (Execute.execute (CSRInstruction Ecall)) with (ExecuteCSR.execute Ecall).
    cbv [ExecuteCSR.execute]. rewrite exec_free_bind, ef_getPrivMode.
    destruct H as [[Hm Hc]|[Hm Hc]]; subst code; rewrite Hm; cbv iota.
    - destruct (exec_raise 11 s ltac:(lia) (trap_okb_raised 11 (regToZ_unsigned (spc s)) (mpcsrs s) ltac:(tauto))) as (s' & E & R). exists s'. split; [exact E|exact R].
    - destruct (exec_raise 8 s ltac:(lia) (trap_okb_raised 8 (regToZ_unsigned (spc s)) (mpcsrs s) ltac:(tauto))) as (s' & E & R). exists s'. split; [exact E|exact R].
  Qed.

  Lemma exec_Ebreak (s: MPrivMachine) :
    exists s', exec_free (Execute.execute (CSRInstruction Ebreak)) s = OEarly s' /\ trap_result s s' 3.
  Proof.
    change (Execute.execute (CSRInstruction Ebreak)) with (ExecuteCSR.execute Ebreak).
    cbv [ExecuteCSR.execute].
    destruct (exec_raise 3 s ltac:(lia) (trap_okb_raised 3 (regToZ_unsigned (spc s)) (mpcsrs s) ltac:(tauto))) as (s' & E & R). exists s'. split; [exact E|exact R].
  Qed.
End T.
