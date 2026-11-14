(** * T8 : le pas [run1] d'une machine utilisateur sur un [ecall] est déterministe et mène à l'entrée de trappe

    DÉMONTRÉ.
    - [sat_ecall_user_iff] : [sat_ecall_user] (KernelUT.v) en équivalence.
    - [ecall_step] : pour une machine [m] en mode [User] dont le mot au [pc] est l'encodage de [Ecall] (lisible,
      exécutable, PMP de fetch ouverte : [ufetchable]), il existe un état [t] tel que [sat_step run1 u post <-> post t]
      pour toute [post] et [TrapState h u t] ([u = sP m mc (of_hw h) User]).  C'est la dernière hypothèse explicite de
      [T8EcallLinkAsm.ecall_link_trap] et de [T8TrapEntry.trap_entry_phase]. *)
From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Primitives riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI.
Require Import riscv.Spec.LeakageOfInstr riscv.Utility.Encode riscv.Platform.Memory riscv.Platform.Run.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import riscv.Platform.MinimalMMIO riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelModel processor.KernelProg processor.KernelTrip.
Require Import processor.KernelConf2 processor.KernelPhase processor.KernelUT.
Import ListNotations.
Local Open Scope Z_scope.

Section ES.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Lemma sat_ecall_user_iff m mc h postF postA :
    @hw_ok width h ->
    mcomp_sat_priv (ExecuteCSR.execute Ecall : M unit) (sP m mc (of_hw h) User) postF postA <->
    postA (apply_out (trap_out h User m.(RiscvMachine.getPc) 8 m.(RiscvMachine.getRegs)) m mc).
  Proof.
    intros Hok. split; [|apply (sat_ecall_user (Hw := Hw)); exact Hok].
    intros H.
    cbv [ExecuteCSR.execute] in H.
    rewrite sat_bind, sat_get_mode in H. cbn beta in H.
    cbv [raiseException raiseExceptionWithInfo] in H.
    repeat first [ rewrite sat_bind in H | rewrite sat_getPC in H | rewrite sat_get_mtvb in H | rewrite sat_set_mtval in H
                 | rewrite sat_set_mpp in H | rewrite sat_set_mpie in H | rewrite sat_set_mepc in H | rewrite sat_set_mcc in H
                 | rewrite sat_setPC in H | (progress cbn beta in H) ].
    assert (E0 : regToZ_unsigned (ZToReg 0 : word) = 0) by (apply regToZ_ZToReg_small; rewrite Hw; lia).
    assert (E8 : regToZ_unsigned (ZToReg 8 : word) = 8) by (apply regToZ_ZToReg_small; rewrite Hw; lia).
    rewrite sat_trap in H. rewrite E0, E8 in H. destruct H as (_ & H).
    change (trap_final User (set_mcc (set_mepc (set_mpie (set_mpp (set_mtval (of_hw h) 0) (encodePrivMode Machine)) 0)
                                        (regToZ_unsigned (RiscvMachine.getPc m))) 8))
      with (trap_final User (raise_regs (of_hw h) (regToZ_unsigned (RiscvMachine.getPc m)) 8 0)) in H.
    rewrite (trap_final_hw_i (width := width) h User _ 8 0 ltac:(lia)) in H.
    destruct m as [r0 p0 n0 m0 x0 l0 t0]. exact H.
  Qed.

  Theorem ecall_step m mc h :
    @hw_ok width h ->
    ufetchable h m.(RiscvMachine.getPc) m.(RiscvMachine.getMem) m.(RiscvMachine.getXAddrs) (CSRInstruction Ecall) ->
    exists t, (forall post, sat_step (run1 RV32IM : M unit) (sP m mc (of_hw h) User) post <-> post t) /\
              TrapState h (sP m mc (of_hw h) User) t.
  Proof.
    intros Hok ((Hx & Hl & Hv) & Hg).
    eexists. split.
    - intros post. unfold sat_step.
      rewrite (run1_pre RV32IM m mc _ User (encode (CSRInstruction Ecall)) (CSRInstruction Ecall) _ _ Hg Hx Hl
                 (decode_fetched _ _ Hv eq_refl)).
      unfold tail_of.
      cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage].
      repeat first [ rewrite sat_bind | rewrite sat_ret | rewrite sat_getRegister | rewrite sat_getPC | rewrite sat_leakEvent
                   | rewrite sat_setRegister | rewrite sat_setPC | rewrite sat_endCycleNormal | (progress cbn beta) ].
      cbn [Execute.execute].
      rewrite sat_ecall_user_iff by exact Hok.
      repeat rewrite ?getPc_wle, ?getRegs_wle.
      reflexivity.
    - cbv [trap_out]. repeat rewrite ?getPc_wle, ?getRegs_wle.
      refine (TrapState_of_out m mc h 8 0 _ Hok _ _); [lia | rewrite Hw; lia].
  Qed.
End ES.

Print Assumptions ecall_step.
