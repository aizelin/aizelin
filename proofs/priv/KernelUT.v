(** * J7 : règles de preuve de [UT] pour le code machine utilisateur (forme « introduction »).

    Les lemmes de [KernelStep.v] sont des éliminations : à partir de la sûreté de [run1] ils décrivent
    l'état suivant.  Pour établir [UT] d'un programme il faut l'inverse : montrer que [run1] est sûr et
    que son seul successeur est l'état attendu.  [USt pc regs mem xa h] décrit exactement un état
    utilisateur (compteur ordinal, registres, mémoire, adresses exécutables, CSR [h]) ; chaque règle
    [UT_<instruction>] dit : si l'instruction est lisible et exécutable à [pc], et si [UT] tient pour
    l'état suivant, alors [UT] tient pour l'état courant. *)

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
Import ListNotations.

Local Open Scope Z_scope.

Section KernelUT.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation mkM := mkMetricRiscvMachine.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  (** ** Les primitives non privilégiées, en équivalences *)
  Lemma sat_getRegister x m mc cs md postF postA :
    mcomp_sat_priv (getRegister x : M word) (sP m mc cs md) postF postA <->
    postF (getReg m.(RiscvMachine.getRegs) x) (sP m mc cs md).
  Proof.
    split; [apply elim_getRegister|]. intros H.
    change (getRegister x : M word) with (free.act (id, GetRegister x) (fun x => free.ret x) : M word).
    rewrite priv_step_nonpriv by exact I. exact H.
  Qed.

  Lemma sat_setRegister x v m mc cs md postF postA :
    mcomp_sat_priv (setRegister x v : M unit) (sP m mc cs md) postF postA <->
    postF tt (sP (RiscvMachine.withRegs (setReg x v m.(RiscvMachine.getRegs)) m) mc cs md).
  Proof.
    split; [apply elim_setRegister|]. intros H.
    change (setRegister x v : M unit) with (free.act (id, SetRegister x v) (fun x => free.ret x) : M unit).
    rewrite priv_step_nonpriv by exact I. exact H.
  Qed.

  Lemma sat_leakEvent e m mc cs md postF postA :
    mcomp_sat_priv (leakEvent e : M unit) (sP m mc cs md) postF postA <->
    postF tt (sP (RiscvMachine.withLeakageEvent e m) mc cs md).
  Proof.
    split; [apply elim_leakEvent|]. intros H.
    change (leakEvent e : M unit) with (free.act (id, LeakEvent e) (fun x => free.ret x) : M unit).
    rewrite priv_step_nonpriv by exact I. exact H.
  Qed.

  Lemma sat_endCycleNormal m mc cs md postF postA :
    mcomp_sat_priv (endCycleNormal : M unit) (sP m mc cs md) postF postA <->
    postF tt (sP (updatePc m) (addMetricInstructions 1 mc) cs md).
  Proof.
    split; [apply elim_endCycleNormal|]. intros H.
    change (endCycleNormal : M unit)
      with (free.act (addMetricInstructions 1, EndCycleNormal) (fun x => free.ret x) : M unit).
    rewrite priv_step_nonpriv by exact I. exact H.
  Qed.

  (** ** États utilisateur exacts *)
  (** C6 : [lg] est le journal des entrées-sorties de la machine. *)
  Definition USt (pc: word) (regs: Registers) (mem: Mem) (xa: XAddrs) (lg: list LogItem) (h: HW) : MPrivMachine -> Prop :=
    fun s => @hw_ok width h /\ exists m mc, s = sP m mc (of_hw h) User /\
      m.(RiscvMachine.getPc) = pc /\ m.(RiscvMachine.getNextPc) = Zmod.add pc 4 /\
      m.(RiscvMachine.getRegs) = regs /\ m.(RiscvMachine.getMem) = mem /\ m.(RiscvMachine.getXAddrs) = xa /\
      m.(RiscvMachine.getLog) = lg.

  Lemma USt_mode pc regs mem xa lg h s : USt pc regs mem xa lg h s -> mpmode s = User.
  Proof. intros (_ & m & mc & -> & _). reflexivity. Qed.

  (** [UT] de tous les états d'une classe. *)
  Definition UTs (Q: MPrivMachine -> Prop) (P: MPrivMachine -> Prop) : Prop :=
    forall s, Q s -> UT s P.

  Lemma UTs_weak (Q P P': MPrivMachine -> Prop) : UTs Q P -> (forall t, P t -> P' t) -> UTs Q P'.
  Proof. intros H Hp s Hs. unfold UT. eapply runsToNonDet.runsTo_weaken; [exact (H s Hs)|exact Hp]. Qed.

  Lemma sat_getPC m mc cs md postF postA :
    mcomp_sat_priv (getPC : M word) (sP m mc cs md) postF postA <->
    postF m.(RiscvMachine.getPc) (sP m mc cs md).
  Proof.
    split; [apply elim_getPC|]. intros H.
    change (getPC : M word) with (free.act (id, GetPC) (fun x => free.ret x) : M word).
    rewrite priv_step_nonpriv by exact I. exact H.
  Qed.

  Lemma sat_setPC v m mc cs md postF postA :
    mcomp_sat_priv (setPC v : M unit) (sP m mc cs md) postF postA <->
    postF tt (sP (RiscvMachine.withNextPc v m) (addMetricJumps 1 mc) cs md).
  Proof.
    split; [apply elim_setPC|]. intros H.
    change (setPC v : M unit) with (free.act (addMetricJumps 1, SetPC v) (fun x => free.ret x) : M unit).
    rewrite priv_step_nonpriv by exact I. exact H.
  Qed.

  (** C4b : l'instruction est lisible et exécutable à [pc] (au sens de la plateforme de base) et la PMP de [h]
      permet le fetch en mode U. *)
  Definition ufetchable (h: HW) (pc: word) (mem: Mem) (xa: XAddrs) (i: Instruction) : Prop :=
    fetchable pc mem xa i /\ pmp_fetchR (of_hw h) User (regToZ_unsigned pc) = true.

  (** Boucle de réduction de la queue d'une instruction (introduction). *)
  Ltac uloop :=
    repeat first
      [ rewrite sat_bind | rewrite sat_ret | rewrite sat_getRegister | rewrite sat_getPC | rewrite sat_leakEvent
      | rewrite sat_setRegister | rewrite sat_setPC | rewrite sat_endCycleNormal | (progress cbn beta) ].

  (** Règle générale : une instruction lisible et exécutable dont la queue est sûre et mène dans [Q]. *)
  Lemma UT_tail pc regs mem xa lg h i P (Q: MPrivMachine -> Prop) :
    ufetchable h pc mem xa i ->
    (forall m mc, @hw_ok width h -> m.(RiscvMachine.getPc) = pc -> m.(RiscvMachine.getNextPc) = Zmod.add pc 4 ->
        m.(RiscvMachine.getRegs) = regs -> m.(RiscvMachine.getMem) = mem -> m.(RiscvMachine.getXAddrs) = xa ->
        m.(RiscvMachine.getLog) = lg ->
        mcomp_sat_priv (tail_of i)
          (sP (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr pc)) m) (addMetricLoads 1 mc) (of_hw h) User)
          (fun _ => Q) Q) ->
    UTs Q P -> UTs (USt pc regs mem xa lg h) P.
  Proof.
    intros ((Hx & Hl & Hv) & Hg) Htail HQ s (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa & Hlg).
    apply runsToStep with (midset := Q); [|exact HQ].
    refine (conj eq_refl _).
    destruct m as [r0 p0 n0 m0 x0 l0 t0]. cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp, Hr, Hm, Hxa, Hlg. subst.
    apply (proj2 (run1_pre RV32IM (RiscvMachine.mkRiscvMachine regs pc (Zmod.add pc 4) mem xa lg t0) mc _ User (encode i) i _ _ Hg Hx Hl (decode_fetched _ _ Hv eq_refl))).
    exact (Htail (RiscvMachine.mkRiscvMachine regs pc (Zmod.add pc 4) mem xa lg t0) mc Hok eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  Qed.

  (** L'état suivant d'une instruction qui n'écrit que dans les registres et passe à la suivante. *)
  Lemma USt_next pc regs' mem xa lg h m mc :
    @hw_ok width h ->
    m.(RiscvMachine.getMem) = mem -> m.(RiscvMachine.getXAddrs) = xa -> m.(RiscvMachine.getLog) = lg ->
    m.(RiscvMachine.getPc) = pc -> m.(RiscvMachine.getNextPc) = Zmod.add pc 4 ->
    USt (Zmod.add pc 4) regs' mem xa lg h
      (sP (updatePc (RiscvMachine.withRegs regs' m)) mc (of_hw h) User).
  Proof.
    intros Hok Hm Hx Hlg Hpc Hnp. split; [exact Hok|]. eexists _, _. split; [reflexivity|].
    destruct m as [r0 p0 n0 m0 x0 l0 t0]. cbn in *. subst. repeat split; reflexivity.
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
  Lemma UT_addi pc regs mem xa lg h rd rs imm P :
    ufetchable h pc mem xa (IInstruction (Addi rd rs imm)) ->
    UTs (USt (Zmod.add pc 4) (setReg rd (Utility.add (getReg regs rs) (ZToReg imm)) regs) mem xa lg h) P ->
    UTs (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Hnext.
    refine (UT_tail pc regs mem xa lg h _ P _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg.
    unfold tail_of.
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I].
    uloop.
    cbv [Execute.execute ExecuteI.execute]. uloop.
    ufin.
  Qed.
  Ltac ureg_rule :=
    intros Hf Hnext;
    refine (UT_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext);
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg;
    unfold tail_of;
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I];
    uloop; cbv [Execute.execute ExecuteI.execute]; uloop; ufin.

  (** [add] *)
  Lemma UT_add pc regs mem xa lg h rd rs1 rs2 P :
    ufetchable h pc mem xa (IInstruction (Add rd rs1 rs2)) ->
    UTs (USt (Zmod.add pc 4) (setReg rd (Utility.add (getReg regs rs1) (getReg regs rs2)) regs) mem xa lg h) P ->
    UTs (USt pc regs mem xa lg h) P.
  Proof. ureg_rule. Qed.

  (** [lui] *)
  Lemma UT_lui pc regs mem xa lg h rd imm P :
    ufetchable h pc mem xa (IInstruction (Lui rd imm)) ->
    UTs (USt (Zmod.add pc 4) (setReg rd (ZToReg imm) regs) mem xa lg h) P ->
    UTs (USt pc regs mem xa lg h) P.
  Proof. ureg_rule. Qed.

  (** [auipc] *)
  Lemma UT_auipc pc regs mem xa lg h rd imm P :
    ufetchable h pc mem xa (IInstruction (Auipc rd imm)) ->
    UTs (USt (Zmod.add pc 4) (setReg rd (Utility.add (ZToReg imm) pc) regs) mem xa lg h) P ->
    UTs (USt pc regs mem xa lg h) P.
  Proof. ureg_rule. Qed.

  (** [slli] *)
  Lemma UT_slli pc regs mem xa lg h rd rs sh P :
    ufetchable h pc mem xa (IInstruction (Slli rd rs sh)) ->
    UTs (USt (Zmod.add pc 4) (setReg rd (Utility.sll (getReg regs rs) sh) regs) mem xa lg h) P ->
    UTs (USt pc regs mem xa lg h) P.
  Proof. ureg_rule. Qed.
  (** ** Sauts et branches *)
  Lemma negb_reg_eqb_refl (x: word) : negb (Utility.reg_eqb x x) = false.
  Proof.
    cbv [Utility.reg_eqb MkMachineWidth.MachineWidth_XLEN]. rewrite (proj2 (Zmod.eqb_eq _ _) eq_refl). reflexivity.
  Qed.

  Ltac ufin2 :=
    cbn in *; subst;
    (split; [assumption|]); eexists _, _; (split; [reflexivity|]); cbn; repeat split; reflexivity.

  Ltac udestr m Hpc Hnp Hr Hm Hx :=
    destruct m as [?r0 ?p0 ?n0 ?m0 ?x0 ?l0 ?t0];
    cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs] in Hpc, Hnp, Hr, Hm, Hx; subst.

  (** [jal] *)
  Lemma UT_jal pc regs mem xa lg h rd imm P :
    ufetchable h pc mem xa (IInstruction (Jal rd imm)) ->
    Utility.remu (Utility.add pc (ZToReg imm)) (ZToReg 4) = ZToReg 0 ->
    UTs (USt (Utility.add pc (ZToReg imm)) (setReg rd (Utility.add pc (ZToReg 4)) regs) mem xa lg h) P ->
    UTs (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Hal Hnext.
    refine (UT_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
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
  Lemma UT_jalr pc regs mem xa lg h rd rs imm P :
    ufetchable h pc mem xa (IInstruction (Jalr rd rs imm)) ->
    Utility.remu (Utility.and (Utility.add (getReg regs rs) (ZToReg imm)) (Utility.lnot (ZToReg 1))) (ZToReg 4) = ZToReg 0 ->
    UTs (USt (Utility.and (Utility.add (getReg regs rs) (ZToReg imm)) (Utility.lnot (ZToReg 1)))
           (setReg rd (Utility.add pc (ZToReg 4)) regs) mem xa lg h) P ->
    UTs (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Hal Hnext.
    refine (UT_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestr m Hpc Hnp Hr Hm Hx.
    uprep. unotmis Hal. uloop. ufin2.
  Qed.

  (** [beq] pris *)
  Lemma UT_beq_taken pc regs mem xa lg h rs1 rs2 imm P :
    ufetchable h pc mem xa (IInstruction (Beq rs1 rs2 imm)) ->
    Utility.reg_eqb (getReg regs rs1) (getReg regs rs2) = true ->
    Utility.remu (Utility.add pc (ZToReg imm)) (ZToReg 4) = ZToReg 0 ->
    UTs (USt (Utility.add pc (ZToReg imm)) regs mem xa lg h) P ->
    UTs (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Heq Hal Hnext.
    refine (UT_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestr m Hpc Hnp Hr Hm Hx.
    uprep. rewrite Heq. cbv [when]. cbn iota. unotmis Hal. uloop. ufin2.
  Qed.

  (** [beq] non pris *)
  Lemma UT_beq_not pc regs mem xa lg h rs1 rs2 imm P :
    ufetchable h pc mem xa (IInstruction (Beq rs1 rs2 imm)) ->
    Utility.reg_eqb (getReg regs rs1) (getReg regs rs2) = false ->
    UTs (USt (Zmod.add pc 4) regs mem xa lg h) P ->
    UTs (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Heq Hnext.
    refine (UT_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestr m Hpc Hnp Hr Hm Hx.
    uprep. rewrite Heq. cbv [when]. cbn iota. uloop. ufin2.
  Qed.

  (** ** Accès aux données permis par la PMP, dans la mémoire (hors périphériques) *)
  Lemma sat_loadByte_exec a z m mc cs md postF postA :
    pmp_gate Execute cs md Load (regToZ_unsigned a) 1 = true ->
    Memory.load_Z m.(RiscvMachine.getMem) a 1 = Some z ->
    mcomp_sat_priv (Machine.loadByte Execute a : M _) (sP m mc cs md) postF postA <->
    postF (Zmod.of_Z (2 ^ (8 * Z.of_nat 1)) z) (sP m (addMetricLoads 1 mc) cs md).
  Proof.
    intros Hg Hl.
    change (Machine.loadByte Execute a : M _)
      with (free.act (addMetricLoads 1, LoadByte Execute a) (fun x => free.ret x) : M _).
    rewrite priv_step_gate_ok by (cbv [data_gate ld_access]; rewrite Hg; reflexivity).
    cbv [interp_action MinimalMMIO.interpret_action]. cbn. rewrite Hl.
    split.
    - intros [_ H]. exact H.
    - intros H. split; [intros E; discriminate E | exact H].
  Qed.

  Lemma sat_storeWord_exec a v m' m mc cs md postF postA :
    pmp_gate Execute cs md Store (regToZ_unsigned a) 4 = true ->
    Memory.store_bytes 4 m.(RiscvMachine.getMem) a v = Some m' ->
    mcomp_sat_priv (Machine.storeWord Execute a v : M _) (sP m mc cs md) postF postA <->
    postF tt (sP (RiscvMachine.withXAddrs (invalidateWrittenXAddrs 4 a m.(RiscvMachine.getXAddrs))
                    (RiscvMachine.withMem m' m)) (addMetricStores 1 mc) cs md).
  Proof.
    intros Hg Hs.
    change (Machine.storeWord Execute a v : M _)
      with (free.act (addMetricStores 1, StoreWord Execute a v) (fun x => free.ret x) : M _).
    rewrite priv_step_gate_ok by (cbv [data_gate ld_access]; rewrite Hg; reflexivity).
    cbv [interp_action MinimalMMIO.interpret_action]. cbn. cbv [MinimalMMIO.store]. rewrite Hs.
    split; intros H; exact H.
  Qed.

  (** [lbu] : chargement d'un octet permis par la PMP, dans la mémoire. *)
  Lemma UT_lbu pc regs mem xa lg h rd rs imm z P :
    ufetchable h pc mem xa (IInstruction (Lbu rd rs imm)) ->
    pmp_gate Execute (of_hw h) User Load (regToZ_unsigned (Utility.add (getReg regs rs) (ZToReg imm))) 1 = true ->
    Memory.load_Z mem (Utility.add (getReg regs rs) (ZToReg imm)) 1 = Some z ->
    UTs (USt (Zmod.add pc 4) (setReg rd (Utility.uInt8ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 1)) z)) regs) mem xa lg h) P ->
    UTs (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Hg Hlz Hnext.
    refine (UT_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestr m Hpc Hnp Hr Hm Hx.
    uprep. cbv [Spec.VirtualMemory.translate DefaultRiscvState]. uloop.
    rewrite (sat_loadByte_exec _ z);
      [ cbn beta; uloop | exact Hg | cbn [RiscvMachine.getMem RiscvMachine.withLeakageEvent]; exact Hlz ].
    ufin2.
  Qed.

  (** [sw] : rangement d'un mot permis par la PMP, dans la mémoire. *)
  Lemma UT_sw pc regs mem xa lg h rs1 rs2 imm mem' P :
    ufetchable h pc mem xa (IInstruction (Sw rs1 rs2 imm)) ->
    pmp_gate Execute (of_hw h) User Store (regToZ_unsigned (Utility.add (getReg regs rs1) (ZToReg imm))) 4 = true ->
    Memory.store_bytes 4 mem (Utility.add (getReg regs rs1) (ZToReg imm)) (regToInt32 (getReg regs rs2)) = Some mem' ->
    UTs (USt (Zmod.add pc 4) regs mem' (invalidateWrittenXAddrs 4 (Utility.add (getReg regs rs1) (ZToReg imm)) xa) lg h) P ->
    UTs (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Hg Hs Hnext.
    refine (UT_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestr m Hpc Hnp Hr Hm Hx.
    uprep. cbv [Spec.VirtualMemory.translate DefaultRiscvState]. uloop.
    rewrite (sat_storeWord_exec _ _ mem');
      [ cbn beta; uloop | exact Hg | cbn [RiscvMachine.getMem RiscvMachine.withLeakageEvent]; exact Hs ].
    ufin2.
  Qed.

  (** [sw] vers un périphérique : l'adresse n'est pas dans la mémoire, la plateforme exige [isMMIOAddr] et
      l'alignement ; l'événement d'écriture est ajouté au journal. *)
  Lemma sat_storeWord_mmio a v m mc cs md postF postA :
    pmp_gate Execute cs md Store (regToZ_unsigned a) 4 = true ->
    Memory.store_bytes 4 m.(RiscvMachine.getMem) a v = None ->
    mcomp_sat_priv (Machine.storeWord Execute a v : M _) (sP m mc cs md) postF postA <->
    (isMMIOAddr a /\ isMMIOAligned 4 a /\
     postF tt (sP (RiscvMachine.withXAddrs (invalidateWrittenXAddrs 4 a m.(RiscvMachine.getXAddrs))
                     (RiscvMachine.withLogItem (mmioStoreEvent (n := 4) a v) m)) (addMetricStores 1 mc) cs md)).
  Proof.
    intros Hg Hs.
    change (Machine.storeWord Execute a v : M _)
      with (free.act (addMetricStores 1, StoreWord Execute a v) (fun x => free.ret x) : M _).
    rewrite priv_step_gate_ok by (cbv [data_gate ld_access]; rewrite Hg; reflexivity).
    cbv [interp_action MinimalMMIO.interpret_action]. cbn. cbv [MinimalMMIO.store]. rewrite Hs.
    cbv [nonmem_store]. split; intros H; exact H.
  Qed.

  Lemma UT_sw_mmio pc regs mem xa lg h rs1 rs2 imm P :
    ufetchable h pc mem xa (IInstruction (Sw rs1 rs2 imm)) ->
    pmp_gate Execute (of_hw h) User Store (regToZ_unsigned (Utility.add (getReg regs rs1) (ZToReg imm))) 4 = true ->
    Memory.store_bytes 4 mem (Utility.add (getReg regs rs1) (ZToReg imm)) (regToInt32 (getReg regs rs2)) = None ->
    isMMIOAddr (Utility.add (getReg regs rs1) (ZToReg imm)) ->
    isMMIOAligned 4 (Utility.add (getReg regs rs1) (ZToReg imm)) ->
    UTs (USt (Zmod.add pc 4) regs mem (invalidateWrittenXAddrs 4 (Utility.add (getReg regs rs1) (ZToReg imm)) xa)
             (mmioStoreEvent (n := 4) (Utility.add (getReg regs rs1) (ZToReg imm)) (regToInt32 (getReg regs rs2)) :: lg) h) P ->
    UTs (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf Hg Hs Hm1 Hm2 Hnext.
    refine (UT_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestr m Hpc Hnp Hr Hm Hx.
    uprep. cbv [Spec.VirtualMemory.translate DefaultRiscvState]. uloop.
    rewrite sat_storeWord_mmio;
      [ split; [exact Hm1 | split; [exact Hm2 | cbn beta; uloop]]
      | exact Hg | cbn [RiscvMachine.getMem RiscvMachine.withLeakageEvent]; exact Hs ].
    ufin2.
  Qed.

  (** ** [ecall] en mode utilisateur : le trap de cause 8 *)
  Lemma sat_ecall_user m mc h postF postA :
    @hw_ok width h ->
    postA (apply_out (trap_out h User m.(RiscvMachine.getPc) 8 m.(RiscvMachine.getRegs)) m mc) ->
    mcomp_sat_priv (ExecuteCSR.execute Ecall : M unit) (sP m mc (of_hw h) User) postF postA.
  Proof.
    intros Hok H.
    cbv [ExecuteCSR.execute].
    rewrite sat_bind, sat_get_mode. cbn beta.
    cbv [raiseException raiseExceptionWithInfo].
    repeat first [ rewrite sat_bind | rewrite sat_getPC | rewrite sat_get_mtvb | rewrite sat_set_mtval
                 | rewrite sat_set_mpp | rewrite sat_set_mpie | rewrite sat_set_mepc | rewrite sat_set_mcc
                 | rewrite sat_setPC | (progress cbn beta) ].
    assert (E0 : regToZ_unsigned (ZToReg 0 : word) = 0) by (apply regToZ_ZToReg_small; rewrite Hw; lia).
    assert (E8 : regToZ_unsigned (ZToReg 8 : word) = 8) by (apply regToZ_ZToReg_small; rewrite Hw; lia).
    rewrite sat_trap. rewrite E0, E8. split.
    - cbv [trap_ok set_mcc set_mepc set_mpie set_mpp set_mtval]. cbn.
      left. split; [reflexivity|]. right; right; left; reflexivity.
    - change (trap_final User (set_mcc (set_mepc (set_mpie (set_mpp (set_mtval (of_hw h) 0) (encodePrivMode Machine)) 0)
                                        (regToZ_unsigned (RiscvMachine.getPc m))) 8))
        with (trap_final User (raise_regs (of_hw h) (regToZ_unsigned (RiscvMachine.getPc m)) 8 0)).
      rewrite (trap_final_hw_i (width := width) h User _ 8 0 ltac:(lia)).
      destruct m as [r0 p0 n0 m0 x0 l0 t0]. exact H.
  Qed.

  Lemma getPc_wle e (m: RiscvMachine) : RiscvMachine.getPc (RiscvMachine.withLeakageEvent e m) = RiscvMachine.getPc m.
  Proof. destruct m; reflexivity. Qed.
  Lemma getRegs_wle e (m: RiscvMachine) : RiscvMachine.getRegs (RiscvMachine.withLeakageEvent e m) = RiscvMachine.getRegs m.
  Proof. destruct m; reflexivity. Qed.

  (** [ecall] : l'exécution s'arrête à l'état d'arrivée du trap (mode M, cause 8) ; [P] ne porte que
      sur ces états. *)
  Lemma UT_ecall pc regs mem xa lg h P :
    ufetchable h pc mem xa (CSRInstruction Ecall) ->
    (forall m mc t, m.(RiscvMachine.getPc) = pc -> m.(RiscvMachine.getNextPc) = Zmod.add pc 4 ->
       m.(RiscvMachine.getRegs) = regs -> m.(RiscvMachine.getMem) = mem -> m.(RiscvMachine.getXAddrs) = xa ->
       m.(RiscvMachine.getLog) = lg ->
       TrapState h (sP m mc (of_hw h) User) t -> P t) ->
    UTs (USt pc regs mem xa lg h) P.
  Proof.
    intros Hf HP.
    refine (UT_tail pc regs mem xa lg h _ P P Hf _ (fun s Hs => runsToDone UStep s P Hs)).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. subst pc regs mem xa lg.
    unfold tail_of.
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage].
    uloop. cbn [Execute.execute].
    apply sat_ecall_user; [exact Hok|].
    eapply HP; [reflexivity | exact Hnp | reflexivity | reflexivity | reflexivity | reflexivity |].
    cbv [trap_out]. rewrite !getPc_wle, !getRegs_wle.
    refine (TrapState_of_out m mc h 8 0 _ Hok _ _); [lia | rewrite Hw; lia].
  Qed.
End KernelUT.
