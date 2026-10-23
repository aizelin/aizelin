(** * J4.2 : les pas élémentaires dans le style [runs] (n pas sans trap).

    Chaque lemme prend « [runs (S k)] depuis l'état courant » et rend « [runs k] depuis l'état
    calculé ».  On enchaîne ainsi une suite d'instructions (voir [KernelEntry.v]). *)

From Coq Require Import ZArith List.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.CSR.
Require Import riscv.Spec.CSRSpec.
Require Import riscv.Spec.LeakageOfInstr.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelModel.
Require Import processor.KernelStep.
Require Import processor.KernelCsr.

Local Open Scope Z_scope.

Section KernelRuns.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Lemma runs_lw k m mc cs md z rd rs imm zv post :
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction (Lw rd rs imm) ->
    pmp_gate Execute cs md Load
      (regToZ_unsigned (Utility.add (getReg m.(RiscvMachine.getRegs) rs) (ZToReg imm))) 4 = true ->
    Memory.load_Z m.(RiscvMachine.getMem) (Utility.add (getReg m.(RiscvMachine.getRegs) rs) (ZToReg imm)) 4 = Some zv ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    runs RV32IM (S k) (sP m mc cs md) post ->
    exists le, runs RV32IM k (sP
            (MinimalMMIO.updatePc (RiscvMachine.withRegs
               (setReg rd (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) zv)) m.(RiscvMachine.getRegs))
               (RiscvMachine.withLeakageEvent le
                 (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))))
            (addMetricInstructions 1 (addMetricLoads 1 (addMetricLoads 1 mc))) cs md) post.
  Proof.
    intros Hx Hl Hd Hg Hlz Hf H. cbn [runs] in H.
    exact (step_lw m mc cs md z rd rs imm zv _ Hx Hl Hd Hg Hlz Hf (runs_to_sat _ _ _ H)).
  Qed.

  Lemma runs_sw k m mc cs md z rs1 rs2 imm m' post :
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction (Sw rs1 rs2 imm) ->
    pmp_gate Execute cs md Store
      (regToZ_unsigned (Utility.add (getReg m.(RiscvMachine.getRegs) rs1) (ZToReg imm))) 4 = true ->
    Memory.store_bytes 4 m.(RiscvMachine.getMem) (Utility.add (getReg m.(RiscvMachine.getRegs) rs1) (ZToReg imm))
                       (regToInt32 (getReg m.(RiscvMachine.getRegs) rs2)) = Some m' ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    runs RV32IM (S k) (sP m mc cs md) post ->
    exists le, runs RV32IM k (sP
            (MinimalMMIO.updatePc
               (RiscvMachine.withXAddrs
                  (invalidateWrittenXAddrs 4 (Utility.add (getReg m.(RiscvMachine.getRegs) rs1) (ZToReg imm))
                                           m.(RiscvMachine.getXAddrs))
                  (RiscvMachine.withMem m'
                    (RiscvMachine.withLeakageEvent le
                      (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m)))))
            (addMetricInstructions 1 (addMetricStores 1 (addMetricLoads 1 mc))) cs md) post.
  Proof.
    intros Hx Hl Hd Hg Hs Hf H. cbn [runs] in H.
    exact (step_sw m mc cs md z rs1 rs2 imm m' _ Hx Hl Hd Hg Hs Hf (runs_to_sat _ _ _ H)).
  Qed.

  Lemma runs_jal k m mc cs md z rd imm post :
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction (Jal rd imm) ->
    Utility.remu (Utility.add m.(RiscvMachine.getPc) (ZToReg imm)) (ZToReg 4) = ZToReg 0 ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    runs RV32IM (S k) (sP m mc cs md) post ->
    exists le, runs RV32IM k (sP
            (MinimalMMIO.updatePc (RiscvMachine.withNextPc (Utility.add m.(RiscvMachine.getPc) (ZToReg imm))
               (RiscvMachine.withRegs
                  (setReg rd (Utility.add m.(RiscvMachine.getPc) (ZToReg 4)) m.(RiscvMachine.getRegs))
                  (RiscvMachine.withLeakageEvent le
                    (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m)))))
            (addMetricInstructions 1 (addMetricJumps 1 (addMetricLoads 1 mc))) cs md) post.
  Proof.
    intros Hx Hl Hd Hal Hf H. cbn [runs] in H.
    exact (step_jal m mc cs md z rd imm _ Hx Hl Hd Hal Hf (runs_to_sat _ _ _ H)).
  Qed.

  Lemma runs_csrr k m mc h z rd c12 post :
    @hw_ok width h ->
    perm_trap Machine false c12 = false ->
    ccls_of (lookupCSR c12) = CFive ->
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = CSRInstruction (Csrrs rd 0 c12) ->
    runs RV32IM (S k) (sP m mc (of_hw h) Machine) post ->
    exists le,
      runs RV32IM k (apply_out (mkOut (setReg rd (ZToReg (csr_get h (lookupCSR c12))) m.(RiscvMachine.getRegs)) h Machine None false)
             (RiscvMachine.withLeakageEvent le
                (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))
             (MetricLogging.addMetricLoads 1 mc)) post.
  Proof.
    intros Hok Hp Hc Hx Hl Hd H. cbn [runs] in H.
    exact (step_csrr (Hw := Hw) m mc h z rd c12 _ Hok Hp Hc Hx Hl Hd (runs_to_sat _ _ _ H)).
  Qed.

  Lemma runs_csrrw_mscratch k m mc h z rd rs post :
    @hw_ok width h ->
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = CSRInstruction (Csrrw rd rs 832) ->
    runs RV32IM (S k) (sP m mc (of_hw h) Machine) post ->
    exists le,
      runs RV32IM k (apply_out (mkOut (if negb (Z.eqb rd 0) then setReg rd (ZToReg h.(h_mscratch)) m.(RiscvMachine.getRegs)
                                       else m.(RiscvMachine.getRegs))
                             (hs_mscratch h (regToZ_unsigned (getReg m.(RiscvMachine.getRegs) rs))) Machine None false)
             (RiscvMachine.withLeakageEvent le
                (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))
             (MetricLogging.addMetricLoads 1 mc)) post.
  Proof.
    intros Hok Hx Hl Hd H. cbn [runs] in H.
    exact (step_csrrw_mscratch (Hw := Hw) m mc h z rd rs _ Hok Hx Hl Hd (runs_to_sat _ _ _ H)).
  Qed.

  Lemma runs_csrrw k m mc h z rd rs c12 post :
    @hw_ok width h ->
    perm_trap Machine true c12 = false ->
    ccls_of (lookupCSR c12) = CFive ->
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = CSRInstruction (Csrrw rd rs c12) ->
    runs RV32IM (S k) (sP m mc (of_hw h) Machine) post ->
    exists le,
      runs RV32IM k (apply_out (mkOut (if negb (Z.eqb rd 0) then setReg rd (ZToReg (csr_get h (lookupCSR c12))) m.(RiscvMachine.getRegs)
                                       else m.(RiscvMachine.getRegs))
                             (csr_set h (lookupCSR c12) (regToZ_unsigned (getReg m.(RiscvMachine.getRegs) rs))) Machine None false)
             (RiscvMachine.withLeakageEvent le
                (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))
             (MetricLogging.addMetricLoads 1 mc)) post.
  Proof.
    intros Hok Hp Hc Hx Hl Hd H. cbn [runs] in H.
    exact (step_csrrw (Hw := Hw) m mc h z rd rs c12 _ Hok Hp Hc Hx Hl Hd (runs_to_sat _ _ _ H)).
  Qed.

  Lemma runs_mret k m mc h z post :
    @hw_ok width h ->
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = CSRInstruction Mret ->
    runs RV32IM (S k) (sP m mc (of_hw h) Machine) post ->
    exists le,
      runs RV32IM k (apply_out (mkOut m.(RiscvMachine.getRegs) (mret_hw h) (decodePrivMode h.(h_mpp))
                             (Some (ZToReg h.(h_mepc))) false)
             (RiscvMachine.withLeakageEvent le
                (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))
             (MetricLogging.addMetricLoads 1 mc)) post.
  Proof.
    intros Hok Hx Hl Hd H. cbn [runs] in H.
    exact (step_mret (Hw := Hw) m mc h z _ Hok Hx Hl Hd (runs_to_sat _ _ _ H)).
  Qed.
End KernelRuns.
