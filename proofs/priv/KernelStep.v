(** * J4.1 : pas ordinaire sur la plateforme privilégiée (forme « élimination »).

    [run1_prefix] : après la recherche d'instruction (getPC, événement de fuite, chargement du
    mot), il reste à exécuter [tail_of ins].  Puis un lemme par instruction ordinaire. *)

From Coq Require Import ZArith List.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.Monads.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Execute.
Require Import riscv.Spec.ExecuteI.
Require Import riscv.Spec.LeakageOfInstr.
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

Local Open Scope Z_scope.

Section KernelStep.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  Lemma run1_prefix iset m mc cs md z ins postF postA :
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode iset (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = ins ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    mcomp_sat_priv (run1 iset : M unit) (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md) postF postA ->
    mcomp_sat_priv (tail_of ins)
      (mkMPrivMachine (mkMetricRiscvMachine
         (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m)
         (addMetricLoads 1 mc)) cs md) postF postA.
  Proof.
    intros Hx Hl Hd Hf H.
    destruct m as [regs pc npc mem xaddrs log trace].
    cbv [run1] in H.
    rewrite sat_bind in H. apply elim_getPC in H. cbn beta in H.
    rewrite sat_bind in H. apply elim_leakEvent in H.
    rewrite sat_bind in H.
    eapply (elim_loadWord_fetch _ z) in H; [| exact Hf | exact Hx | exact Hl]. cbn beta in H.
    match type of H with context [decode iset ?x] =>
      assert (Hd': decode iset x = ins) by exact Hd; rewrite Hd' in H end.
    exact H.
  Qed.

  Lemma step_addi m mc cs md z rd rs imm post :
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction (Addi rd rs imm) ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    mcomp_sat_priv (run1 RV32IM : M unit) (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md) (fun _ => post) post ->
    exists le, post (mkMPrivMachine (mkMetricRiscvMachine
            (MinimalMMIO.updatePc (RiscvMachine.withRegs
               (setReg rd (Utility.add (getReg m.(RiscvMachine.getRegs) rs) (ZToReg imm)) m.(RiscvMachine.getRegs))
               (RiscvMachine.withLeakageEvent le
                 (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))))
            (addMetricInstructions 1 (addMetricLoads 1 mc))) cs md).
  Proof.
    intros Hx Hl Hd Hf H.
    destruct m as [regs pc npc mem xaddrs log trace].
    pose proof (run1_prefix RV32IM (RiscvMachine.mkRiscvMachine regs pc npc mem xaddrs log trace) mc cs md z _ _ _ Hx Hl Hd Hf H) as H1.
    unfold tail_of in H1.
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I] in H1.
    repeat first [rewrite sat_bind in H1 | rewrite sat_ret in H1].
    cbn beta in H1.
    apply elim_leakEvent in H1.
    cbv [Execute.execute ExecuteI.execute] in H1.
    rewrite sat_bind in H1. rewrite sat_bind in H1. apply elim_getRegister in H1. cbn beta in H1.
    apply elim_setRegister in H1. cbn beta in H1.
    apply elim_endCycleNormal in H1.
    exists (option_map (executeInstr (IInstruction (Addi rd rs imm))) (option_map ILeakage (Some Addi_leakage))).
    exact H1.
  Qed.

  Local Notation mkM := mkMetricRiscvMachine.

  Lemma elim_loadWord_exec a z m mc cs md postF postA :
    pmp_gate Execute cs md Load (regToZ_unsigned a) 4 = true ->
    Memory.load_Z m.(RiscvMachine.getMem) a 4 = Some z ->
    mcomp_sat_priv (Machine.loadWord Execute a : M _) (mkMPrivMachine (mkM m mc) cs md) postF postA ->
    postF (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z) (mkMPrivMachine (mkM m (addMetricLoads 1 mc)) cs md).
  Proof.
    intros Hg Hl H.
    change (Machine.loadWord Execute a : M _)
      with (free.act (addMetricLoads 1, LoadWord Execute a) (fun x => free.ret x) : M _) in H.
    rewrite priv_step_gate_ok in H by (cbv [data_gate ld_access]; rewrite Hg; reflexivity).
    cbv [interp_action MinimalMMIO.interpret_action] in H. cbn in H.
    destruct H as [_ H]. cbn in H. rewrite Hl in H. exact H.
  Qed.

  Lemma elim_storeWord_exec a v m' m mc cs md postF postA :
    pmp_gate Execute cs md Store (regToZ_unsigned a) 4 = true ->
    Memory.store_bytes 4 m.(RiscvMachine.getMem) a v = Some m' ->
    mcomp_sat_priv (Machine.storeWord Execute a v : M _) (mkMPrivMachine (mkM m mc) cs md) postF postA ->
    postF tt (mkMPrivMachine (mkM (RiscvMachine.withXAddrs (invalidateWrittenXAddrs 4 a m.(RiscvMachine.getXAddrs))
                                     (RiscvMachine.withMem m' m)) (addMetricStores 1 mc)) cs md).
  Proof.
    intros Hg Hs H.
    change (Machine.storeWord Execute a v : M _)
      with (free.act (addMetricStores 1, StoreWord Execute a v) (fun x => free.ret x) : M _) in H.
    rewrite priv_step_gate_ok in H by (cbv [data_gate ld_access]; rewrite Hg; reflexivity).
    cbv [interp_action MinimalMMIO.interpret_action] in H. cbn in H.
    cbv [MinimalMMIO.store] in H. rewrite Hs in H. exact H.
  Qed.

  Lemma step_lw m mc cs md z rd rs imm zv post :
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction (Lw rd rs imm) ->
    pmp_gate Execute cs md Load
      (regToZ_unsigned (Utility.add (getReg m.(RiscvMachine.getRegs) rs) (ZToReg imm))) 4 = true ->
    Memory.load_Z m.(RiscvMachine.getMem) (Utility.add (getReg m.(RiscvMachine.getRegs) rs) (ZToReg imm)) 4 = Some zv ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    mcomp_sat_priv (run1 RV32IM : M unit) (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md) (fun _ => post) post ->
    exists le, post (mkMPrivMachine (mkMetricRiscvMachine
            (MinimalMMIO.updatePc (RiscvMachine.withRegs
               (setReg rd (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) zv)) m.(RiscvMachine.getRegs))
               (RiscvMachine.withLeakageEvent le
                 (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))))
            (addMetricInstructions 1 (addMetricLoads 1 (addMetricLoads 1 mc)))) cs md).
  Proof.
    intros Hx Hl Hd Hg Hlz Hf H.
    destruct m as [regs pc npc mem xaddrs log trace].
    pose proof (run1_prefix RV32IM (RiscvMachine.mkRiscvMachine regs pc npc mem xaddrs log trace) mc cs md z _ _ _ Hx Hl Hd Hf H) as H1.
    unfold tail_of in H1.
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I] in H1.
    rewrite sat_bind in H1. rewrite sat_bind in H1. rewrite sat_bind in H1. rewrite sat_bind in H1.
    apply elim_getRegister in H1. cbn beta in H1.
    repeat rewrite sat_ret in H1. cbn beta in H1.
    rewrite sat_bind in H1. apply elim_leakEvent in H1.
    rewrite sat_bind in H1.
    cbv [Execute.execute ExecuteI.execute] in H1.
    rewrite sat_bind in H1. apply elim_getRegister in H1. cbn beta in H1.
    cbv [Spec.VirtualMemory.translate DefaultRiscvState] in H1.
    rewrite sat_bind in H1. rewrite sat_ret in H1. cbn beta in H1.
    rewrite sat_bind in H1.
    eapply (elim_loadWord_exec _ zv) in H1; [| exact Hg | exact Hlz]. cbn beta in H1.
    apply elim_setRegister in H1. cbn beta in H1.
    apply elim_endCycleNormal in H1.
    eexists. exact H1.
  Qed.


  Lemma step_sw m mc cs md z rs1 rs2 imm m' post :
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction (Sw rs1 rs2 imm) ->
    pmp_gate Execute cs md Store
      (regToZ_unsigned (Utility.add (getReg m.(RiscvMachine.getRegs) rs1) (ZToReg imm))) 4 = true ->
    Memory.store_bytes 4 m.(RiscvMachine.getMem) (Utility.add (getReg m.(RiscvMachine.getRegs) rs1) (ZToReg imm))
                       (regToInt32 (getReg m.(RiscvMachine.getRegs) rs2)) = Some m' ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    mcomp_sat_priv (run1 RV32IM : M unit) (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md) (fun _ => post) post ->
    exists le, post (mkMPrivMachine (mkMetricRiscvMachine
            (MinimalMMIO.updatePc
               (RiscvMachine.withXAddrs
                  (invalidateWrittenXAddrs 4 (Utility.add (getReg m.(RiscvMachine.getRegs) rs1) (ZToReg imm))
                                           m.(RiscvMachine.getXAddrs))
                  (RiscvMachine.withMem m'
                    (RiscvMachine.withLeakageEvent le
                      (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m)))))
            (addMetricInstructions 1 (addMetricStores 1 (addMetricLoads 1 mc)))) cs md).
  Proof.
    intros Hx Hl Hd Hg Hs Hf H.
    destruct m as [regs pc npc mem xaddrs log trace].
    pose proof (run1_prefix RV32IM (RiscvMachine.mkRiscvMachine regs pc npc mem xaddrs log trace) mc cs md z _ _ _ Hx Hl Hd Hf H) as H1.
    unfold tail_of in H1.
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I] in H1.
    rewrite sat_bind in H1. rewrite sat_bind in H1. rewrite sat_bind in H1. rewrite sat_bind in H1.
    apply elim_getRegister in H1. cbn beta in H1.
    repeat rewrite sat_ret in H1. cbn beta in H1.
    rewrite sat_bind in H1. apply elim_leakEvent in H1.
    rewrite sat_bind in H1.
    cbv [Execute.execute ExecuteI.execute] in H1.
    rewrite sat_bind in H1. apply elim_getRegister in H1. cbn beta in H1.
    cbv [Spec.VirtualMemory.translate DefaultRiscvState] in H1.
    rewrite sat_bind in H1. rewrite sat_ret in H1. cbn beta in H1.
    rewrite sat_bind in H1. apply elim_getRegister in H1. cbn beta in H1.
    eapply (elim_storeWord_exec _ _ m') in H1; [| exact Hg | exact Hs]. cbn beta in H1.
    apply elim_endCycleNormal in H1.
    eexists. exact H1.
  Qed.


  (** Passage de [runs] (postcondition de fin anticipée = faux) à la forme des lemmes de pas
      (les deux postconditions égales). *)
  Lemma runs_to_sat (m: M unit) s (P: MPrivMachine -> Prop) :
    mcomp_sat_priv m s (fun _ s' => P s') (fun _ => False) ->
    mcomp_sat_priv m s (fun _ => P) P.
  Proof.
    cbv [mcomp_sat_priv]. intros H.
    eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [| | exact H].
    - intros r s' Hs'. exact Hs'.
    - intros s' Hf. destruct Hf.
  Qed.

  (** Un pas [addi] dans le style de [runs] ([KernelModel.v]) : le pas suivant part de l'état calculé. *)

  Lemma runs_addi k m mc cs md z rd rs imm post :
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction (Addi rd rs imm) ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    runs RV32IM (S k) (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md) post ->
    exists le, runs RV32IM k (mkMPrivMachine (mkMetricRiscvMachine
            (MinimalMMIO.updatePc (RiscvMachine.withRegs
               (setReg rd (Utility.add (getReg m.(RiscvMachine.getRegs) rs) (ZToReg imm)) m.(RiscvMachine.getRegs))
               (RiscvMachine.withLeakageEvent le
                 (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))))
            (addMetricInstructions 1 (addMetricLoads 1 mc))) cs md) post.
  Proof.
    intros Hx Hl Hd Hf H. cbn [runs] in H.
    exact (step_addi m mc cs md z rd rs imm _ Hx Hl Hd Hf (runs_to_sat _ _ _ H)).
  Qed.


  Lemma step_jal m mc cs md z rd imm post :
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction (Jal rd imm) ->
    Utility.remu (Utility.add m.(RiscvMachine.getPc) (ZToReg imm)) (ZToReg 4) = ZToReg 0 ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    mcomp_sat_priv (run1 RV32IM : M unit) (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md) (fun _ => post) post ->
    exists le, post (mkMPrivMachine (mkMetricRiscvMachine
            (MinimalMMIO.updatePc (RiscvMachine.withNextPc (Utility.add m.(RiscvMachine.getPc) (ZToReg imm))
               (RiscvMachine.withRegs
                  (setReg rd (Utility.add m.(RiscvMachine.getPc) (ZToReg 4)) m.(RiscvMachine.getRegs))
                  (RiscvMachine.withLeakageEvent le
                    (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m)))))
            (addMetricInstructions 1 (addMetricJumps 1 (addMetricLoads 1 mc)))) cs md).
  Proof.
    intros Hx Hl Hd Hal Hf H.
    destruct m as [regs pc npc mem xaddrs log trace].
    pose proof (run1_prefix RV32IM (RiscvMachine.mkRiscvMachine regs pc npc mem xaddrs log trace) mc cs md z _ _ _ Hx Hl Hd Hf H) as H1.
    unfold tail_of in H1.
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I] in H1.
    repeat first [rewrite sat_bind in H1 | rewrite sat_ret in H1].
    cbn beta in H1.
    apply elim_leakEvent in H1.
    cbv [Execute.execute ExecuteI.execute] in H1.
    rewrite sat_bind in H1. rewrite sat_bind in H1. apply elim_getPC in H1. cbn beta in H1.
    cbn [RiscvMachine.getPc RiscvMachine.withLeakageEvent] in H1.
    cbn [RiscvMachine.getPc] in Hal. rewrite Hal in H1.
    assert (Hc: negb (Utility.reg_eqb (ZToReg 0 : word) (ZToReg 0)) = false).
    { cbv [Utility.reg_eqb MkMachineWidth.MachineWidth_XLEN]. rewrite (proj2 (Zmod.eqb_eq _ _) eq_refl). reflexivity. }
    match type of H1 with context [if ?c then _ else _] => replace c with false in H1 by (symmetry; exact Hc) end.
    cbn iota in H1.
    rewrite sat_bind in H1. apply elim_setRegister in H1. cbn beta in H1.
    apply elim_setPC in H1. cbn beta in H1.
    apply elim_endCycleNormal in H1.
    eexists. exact H1.
  Qed.
End KernelStep.
