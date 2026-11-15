(** * T14 lot 2 : règles de [UT] avec compte (engendré par scripts/mk-utn.py à partir de KernelUT.v).

    [UTsN n Q P] : de tout état de [Q], toute exécution utilisateur atteint [P] en au plus [n] pas.  Chaque règle
    [UTN_<instruction>] est celle de [KernelUT] avec un pas de plus au compte. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.Monads.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteI.
Require Import riscv.Spec.LeakageOfInstr.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMinimalMMIO.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelModel.
Require Import processor.KernelProg.
Require Import processor.KernelTrip.
Require Import processor.KernelConf2.
Require Import processor.KernelPhase.
Require Import processor.KernelUT.
Require Import processor.KernelCount.
Import ListNotations.

Local Open Scope Z_scope.

Section KernelUTN.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation mkM := mkMetricRiscvMachine.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Definition UTsN (n: nat) (Q: MPrivMachine -> Prop) (P: MPrivMachine -> Prop) : Prop :=
    forall s, Q s -> runsToN UStep n s P.

  Lemma UTsN_mono (n m: nat) Q P : (n <= m)%nat -> UTsN n Q P -> UTsN m Q P.
  Proof. intros H HU s Hs. exact (runsToN_mono _ n m s P H (HU s Hs)). Qed.

  Lemma UTsN_monoR {n m: nat} Q P : UTsN n Q P -> (n <= m)%nat -> UTsN m Q P.
  Proof. intros H Hnm. exact (UTsN_mono n m Q P Hnm H). Qed.

  Lemma UTsN_wm {n m: nat} Q P P' : UTsN n Q P -> (n <= m)%nat -> (forall t, P t -> P' t) -> UTsN m Q P'.
  Proof. intros H Hnm Hp s Hs. exact (runsToN_weaken _ m s P P' (runsToN_mono _ n m s P Hnm (H s Hs)) Hp). Qed.

  Lemma UTsN_weak n (Q P P': MPrivMachine -> Prop) : UTsN n Q P -> (forall t, P t -> P' t) -> UTsN n Q P'.
  Proof. intros H Hp s Hs. exact (runsToN_weaken _ n s P P' (H s Hs) Hp). Qed.

  Lemma UTsN_UTs n Q P : UTsN n Q P -> UTs Q P.
  Proof. intros H s Hs. exact (runsToN_runsTo _ n s P (H s Hs)). Qed.

  (** Boucle de réduction de la queue d'une instruction (introduction). *)
  Ltac uloop :=
    repeat first
      [ rewrite sat_bind | rewrite sat_ret | rewrite sat_getRegister | rewrite sat_getPC | rewrite sat_leakEvent
      | rewrite sat_setRegister | rewrite sat_setPC | rewrite sat_endCycleNormal | (progress cbn beta) ].

  (** Règle générale : une instruction lisible et exécutable dont la queue est sûre et mène dans [Q]. *)
  Lemma UTN_tail pc regs mem xa lg h i P (Q: MPrivMachine -> Prop) {n: nat} :
    ufetchable h pc mem xa i ->
    (forall m mc, @hw_ok width h -> m.(RiscvMachine.getPc) = pc -> m.(RiscvMachine.getNextPc) = Zmod.add pc 4 ->
        m.(RiscvMachine.getRegs) = regs -> m.(RiscvMachine.getMem) = mem -> m.(RiscvMachine.getXAddrs) = xa ->
        m.(RiscvMachine.getLog) = lg ->
        mcomp_sat_priv (tail_of i)
          (sP (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr pc)) m) (addMetricLoads 1 mc) (of_hw h) User)
          (fun _ => Q) Q) ->
    UTsN n Q P -> UTsN (S n) (USt pc regs mem xa lg h) P.
  Proof.
    intros ((Hx & Hl & Hv) & Hg) Htail HQ s (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa & Hlg).
    apply rtnStep with (mid := Q); [|exact HQ].
    refine (conj eq_refl _).
    destruct m as [r0 p0 n0 m0 x0 l0 t0]. cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp, Hr, Hm, Hxa, Hlg. subst.
    apply (proj2 (run1_pre RV32IM (RiscvMachine.mkRiscvMachine regs pc (Zmod.add pc 4) mem xa lg t0) mc _ User (encode i) i _ _ Hg Hx Hl (decode_fetched _ _ Hv eq_refl))).
    exact (Htail (RiscvMachine.mkRiscvMachine regs pc (Zmod.add pc 4) mem xa lg t0) mc Hok eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  Qed.


  (** Fin d'une règle à registres seuls : l'état suivant est [USt (pc+4) regs' mem xa h]. *)
  Ltac ufin :=
    lazymatch goal with
    | |- USt _ _ _ _ _ _ (sP (updatePc (RiscvMachine.withRegs _ (RiscvMachine.withLeakageEvent _ (RiscvMachine.withLeakageEvent _ ?m)))) _ _ _) =>
        destruct m as [?r0 ?p0 ?n0 ?m0 ?x0 ?l0 ?t0]
    end;
    cbn in *; subst;
    (split; [assumption|]); eexists _, _; (split; [reflexivity|]); cbn; repeat split; reflexivity.

  (** [addi] *)
  Lemma UTN_addi pc regs mem xa lg h rd rs imm P {n: nat} :
    ufetchable h pc mem xa (IInstruction (Addi rd rs imm)) ->
    UTsN n (USt (Zmod.add pc 4) (setReg rd (Utility.add (getReg regs rs) (ZToReg imm)) regs) mem xa lg h) P ->
    UTsN (S n) (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Hnext.
    refine (UTN_tail pc regs mem xa lg h _ P _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg.
    unfold tail_of.
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I].
    uloop.
    cbv [Execute.execute ExecuteI.execute]. uloop.
    ufin.
  Qed.
  Ltac ureg_rule :=
    intros Hf Hnext;
    refine (UTN_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext);
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg;
    unfold tail_of;
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I];
    uloop; cbv [Execute.execute ExecuteI.execute]; uloop; ufin.

  (** [add] *)
  Lemma UTN_add pc regs mem xa lg h rd rs1 rs2 P {n: nat} :
    ufetchable h pc mem xa (IInstruction (Add rd rs1 rs2)) ->
    UTsN n (USt (Zmod.add pc 4) (setReg rd (Utility.add (getReg regs rs1) (getReg regs rs2)) regs) mem xa lg h) P ->
    UTsN (S n) (USt pc regs mem xa lg h) P.
  Proof. ureg_rule. Qed.

  (** [lui] *)
  Lemma UTN_lui pc regs mem xa lg h rd imm P {n: nat} :
    ufetchable h pc mem xa (IInstruction (Lui rd imm)) ->
    UTsN n (USt (Zmod.add pc 4) (setReg rd (ZToReg imm) regs) mem xa lg h) P ->
    UTsN (S n) (USt pc regs mem xa lg h) P.
  Proof. ureg_rule. Qed.

  (** [auipc] *)
  Lemma UTN_auipc pc regs mem xa lg h rd imm P {n: nat} :
    ufetchable h pc mem xa (IInstruction (Auipc rd imm)) ->
    UTsN n (USt (Zmod.add pc 4) (setReg rd (Utility.add (ZToReg imm) pc) regs) mem xa lg h) P ->
    UTsN (S n) (USt pc regs mem xa lg h) P.
  Proof. ureg_rule. Qed.

  (** [slli] *)
  Lemma UTN_slli pc regs mem xa lg h rd rs sh P {n: nat} :
    ufetchable h pc mem xa (IInstruction (Slli rd rs sh)) ->
    UTsN n (USt (Zmod.add pc 4) (setReg rd (Utility.sll (getReg regs rs) sh) regs) mem xa lg h) P ->
    UTsN (S n) (USt pc regs mem xa lg h) P.
  Proof. ureg_rule. Qed.

  Ltac ufin2 :=
    cbn in *; subst;
    (split; [assumption|]); eexists _, _; (split; [reflexivity|]); cbn; repeat split; reflexivity.

  Ltac udestr m Hpc Hnp Hr Hm Hx :=
    destruct m as [?r0 ?p0 ?n0 ?m0 ?x0 ?l0 ?t0];
    cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs] in Hpc, Hnp, Hr, Hm, Hx; subst.

  (** [jal] *)
  Lemma UTN_jal pc regs mem xa lg h rd imm P {n: nat} :
    ufetchable h pc mem xa (IInstruction (Jal rd imm)) ->
    Utility.remu (Utility.add pc (ZToReg imm)) (ZToReg 4) = ZToReg 0 ->
    UTsN n (USt (Utility.add pc (ZToReg imm)) (setReg rd (Utility.add pc (ZToReg 4)) regs) mem xa lg h) P ->
    UTsN (S n) (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Hal Hnext.
    refine (UTN_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestr m Hpc Hnp Hr Hm Hx.
    unfold tail_of.
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I].
    uloop. cbv [Execute.execute ExecuteI.execute]. uloop.
    cbn [RiscvMachine.getPc RiscvMachine.withLeakageEvent]. rewrite Hal.
    match goal with |- context [if ?c then _ else _] => replace c with false by (symmetry; exact (negb_reg_eqb_refl _)) end.
    cbn iota. uloop.
    ufin2.
  Qed.

  Ltac uprep :=
    unfold tail_of;
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I];
    uloop; cbv [Execute.execute ExecuteI.execute]; uloop;
    cbn [RiscvMachine.getPc RiscvMachine.getRegs RiscvMachine.withLeakageEvent].

  Ltac unotmis Hal :=
    rewrite Hal;
    match goal with |- context [if ?c then _ else _] => replace c with false by (symmetry; exact (negb_reg_eqb_refl _)) end;
    cbn iota.

  (** [jalr] *)
  Lemma UTN_jalr pc regs mem xa lg h rd rs imm P {n: nat} :
    ufetchable h pc mem xa (IInstruction (Jalr rd rs imm)) ->
    Utility.remu (Utility.and (Utility.add (getReg regs rs) (ZToReg imm)) (Utility.lnot (ZToReg 1))) (ZToReg 4) = ZToReg 0 ->
    UTsN n (USt (Utility.and (Utility.add (getReg regs rs) (ZToReg imm)) (Utility.lnot (ZToReg 1)))
           (setReg rd (Utility.add pc (ZToReg 4)) regs) mem xa lg h) P ->
    UTsN (S n) (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Hal Hnext.
    refine (UTN_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestr m Hpc Hnp Hr Hm Hx.
    uprep. unotmis Hal. uloop. ufin2.
  Qed.

  (** [beq] pris *)
  Lemma UTN_beq_taken pc regs mem xa lg h rs1 rs2 imm P {n: nat} :
    ufetchable h pc mem xa (IInstruction (Beq rs1 rs2 imm)) ->
    Utility.reg_eqb (getReg regs rs1) (getReg regs rs2) = true ->
    Utility.remu (Utility.add pc (ZToReg imm)) (ZToReg 4) = ZToReg 0 ->
    UTsN n (USt (Utility.add pc (ZToReg imm)) regs mem xa lg h) P ->
    UTsN (S n) (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Heq Hal Hnext.
    refine (UTN_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestr m Hpc Hnp Hr Hm Hx.
    uprep. rewrite Heq. cbv [when]. cbn iota. unotmis Hal. uloop. ufin2.
  Qed.

  (** [beq] non pris *)
  Lemma UTN_beq_not pc regs mem xa lg h rs1 rs2 imm P {n: nat} :
    ufetchable h pc mem xa (IInstruction (Beq rs1 rs2 imm)) ->
    Utility.reg_eqb (getReg regs rs1) (getReg regs rs2) = false ->
    UTsN n (USt (Zmod.add pc 4) regs mem xa lg h) P ->
    UTsN (S n) (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Heq Hnext.
    refine (UTN_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestr m Hpc Hnp Hr Hm Hx.
    uprep. rewrite Heq. cbv [when]. cbn iota. uloop. ufin2.
  Qed.



  (** [lbu] : chargement d'un octet permis par la PMP, dans la mémoire. *)
  Lemma UTN_lbu pc regs mem xa lg h rd rs imm z P {n: nat} :
    ufetchable h pc mem xa (IInstruction (Lbu rd rs imm)) ->
    pmp_gate Execute (of_hw h) User Load (regToZ_unsigned (Utility.add (getReg regs rs) (ZToReg imm))) 1 = true ->
    Memory.load_Z mem (Utility.add (getReg regs rs) (ZToReg imm)) 1 = Some z ->
    UTsN n (USt (Zmod.add pc 4) (setReg rd (Utility.uInt8ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 1)) z)) regs) mem xa lg h) P ->
    UTsN (S n) (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Hg Hlz Hnext.
    refine (UTN_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestr m Hpc Hnp Hr Hm Hx.
    uprep. cbv [Spec.VirtualMemory.translate DefaultRiscvState]. uloop.
    rewrite (sat_loadByte_exec _ z);
      [ cbn beta; uloop | exact Hg | cbn [RiscvMachine.getMem RiscvMachine.withLeakageEvent]; exact Hlz ].
    ufin2.
  Qed.

  (** [sw] : rangement d'un mot permis par la PMP, dans la mémoire. *)
  Lemma UTN_sw pc regs mem xa lg h rs1 rs2 imm mem' P {n: nat} :
    ufetchable h pc mem xa (IInstruction (Sw rs1 rs2 imm)) ->
    pmp_gate Execute (of_hw h) User Store (regToZ_unsigned (Utility.add (getReg regs rs1) (ZToReg imm))) 4 = true ->
    Memory.store_bytes 4 mem (Utility.add (getReg regs rs1) (ZToReg imm)) (regToInt32 (getReg regs rs2)) = Some mem' ->
    UTsN n (USt (Zmod.add pc 4) regs mem' (invalidateWrittenXAddrs 4 (Utility.add (getReg regs rs1) (ZToReg imm)) xa) lg h) P ->
    UTsN (S n) (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Hg Hs Hnext.
    refine (UTN_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestr m Hpc Hnp Hr Hm Hx.
    uprep. cbv [Spec.VirtualMemory.translate DefaultRiscvState]. uloop.
    rewrite (sat_storeWord_exec _ _ mem');
      [ cbn beta; uloop | exact Hg | cbn [RiscvMachine.getMem RiscvMachine.withLeakageEvent]; exact Hs ].
    ufin2.
  Qed.


  Lemma UTN_sw_mmio pc regs mem xa lg h rs1 rs2 imm P {n: nat} :
    ufetchable h pc mem xa (IInstruction (Sw rs1 rs2 imm)) ->
    pmp_gate Execute (of_hw h) User Store (regToZ_unsigned (Utility.add (getReg regs rs1) (ZToReg imm))) 4 = true ->
    Memory.store_bytes 4 mem (Utility.add (getReg regs rs1) (ZToReg imm)) (regToInt32 (getReg regs rs2)) = None ->
    isMMIOAddr (Utility.add (getReg regs rs1) (ZToReg imm)) ->
    isMMIOAligned 4 (Utility.add (getReg regs rs1) (ZToReg imm)) ->
    UTsN n (USt (Zmod.add pc 4) regs mem (invalidateWrittenXAddrs 4 (Utility.add (getReg regs rs1) (ZToReg imm)) xa)
             (mmioStoreEvent (n := 4) (Utility.add (getReg regs rs1) (ZToReg imm)) (regToInt32 (getReg regs rs2)) :: lg) h) P ->
    UTsN (S n) (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Hg Hs Hm1 Hm2 Hnext.
    refine (UTN_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestr m Hpc Hnp Hr Hm Hx.
    uprep. cbv [Spec.VirtualMemory.translate DefaultRiscvState]. uloop.
    rewrite sat_storeWord_mmio;
      [ split; [exact Hm1 | split; [exact Hm2 | cbn beta; uloop]]
      | exact Hg | cbn [RiscvMachine.getMem RiscvMachine.withLeakageEvent]; exact Hs ].
    ufin2.
  Qed.



  (** [ecall] : l'exécution s'arrête à l'état d'arrivée du trap (mode M, cause 8) ; [P] ne porte que
      sur ces états. *)
  Lemma UTN_ecall pc regs mem xa lg h P {n: nat} :
    ufetchable h pc mem xa (CSRInstruction Ecall) ->
    (forall m mc t, m.(RiscvMachine.getPc) = pc -> m.(RiscvMachine.getNextPc) = Zmod.add pc 4 ->
       m.(RiscvMachine.getRegs) = regs -> m.(RiscvMachine.getMem) = mem -> m.(RiscvMachine.getXAddrs) = xa ->
       m.(RiscvMachine.getLog) = lg ->
       TrapState h (sP m mc (of_hw h) User) t -> P t) ->
    UTsN (S n) (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf HP.
    refine (UTN_tail pc regs mem xa lg h _ P P Hf _ (fun s Hs => rtnDone UStep n s P Hs)).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. subst pc regs mem xa lg.
    unfold tail_of.
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage].
    uloop. cbn [Execute.execute].
    apply (sat_ecall_user (Hw := Hw)); [exact Hok|].
    eapply HP; [reflexivity | exact Hnp | reflexivity | reflexivity | reflexivity | reflexivity |].
    cbv [trap_out]. rewrite !getPc_wle, !getRegs_wle.
    refine (TrapState_of_out m mc h 8 0 _ Hok _ _); [lia | rewrite Hw; lia].
  Qed.
End KernelUTN.
