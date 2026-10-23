(** * J4.1 : le pas [csrrw] sur [mscratch] en mode M (forme « élimination »).

    Les théorèmes du projet sont de la forme « si le calcul est sûr sur la plateforme, alors... »
    (voir [run1_priv]) : on n'a pas besoin de la réciproque.  Ce fichier calcule l'effet exact de
    [csrrw rd, mscratch, rs] : [rd] reçoit l'ancien [mscratch], [mscratch] reçoit [rs]. *)

From Coq Require Import ZArith List.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.CSR.
Require Import riscv.Spec.CSRSpec.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Spec.LeakageOfInstr.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Platform.RiscvMachine.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.

Local Open Scope Z_scope.

Section KernelCsr.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.

  Lemma psem_csrrw_mscratch regs h pc rd rs :
    psem_ins (CSRInstruction (Csrrw rd rs 832)) regs h Machine pc
    = Some (mkOut (if negb (Z.eqb rd 0) then setReg rd (ZToReg h.(h_mscratch)) regs else regs)
                  (hs_mscratch h (regToZ_unsigned (getReg regs rs))) Machine None false).
  Proof.
    cbv [psem_ins psem_ci csr_out csr_nontrap csr_addr_of csr_isw perm_trap].
    assert (E: lookupCSR 832 = MScratch) by reflexivity.
    rewrite E. cbn [ccls_of cread cwrite csr_get csr_set fst snd].
    replace (bitSlice 832 8 10) with 3 by reflexivity.
    replace (bitSlice 832 10 12) with 0 by reflexivity.
    cbn. reflexivity.
  Qed.

  Context {Hw: width = 32}.

  (** Un pas [csrrw rd, mscratch, rs] en mode M : si le calcul est sûr, l'état final est connu. *)
  Lemma step_csrrw_mscratch m mc h z rd rs post :
    @hw_ok width h ->
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = CSRInstruction (Csrrw rd rs 832) ->
    mcomp_sat_priv (run1 RV32IM : free action result unit)
      (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h) Machine) (fun _ => post) post ->
    exists le,
      post (apply_out (mkOut (if negb (Z.eqb rd 0) then setReg rd (ZToReg h.(h_mscratch)) m.(RiscvMachine.getRegs)
                              else m.(RiscvMachine.getRegs))
                             (hs_mscratch h (regToZ_unsigned (getReg m.(RiscvMachine.getRegs) rs))) Machine None false)
             (RiscvMachine.withLeakageEvent le
                (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))
             (MetricLogging.addMetricLoads 1 mc)).
  Proof.
    intros Hok Hx Hl Hd Hrun.
    destruct (run1_priv (Hw := Hw) RV32IM m mc h Machine z (CSRInstruction (Csrrw rd rs 832)) post Hok I eq_refl Hx Hl Hd Hrun)
      as (out & le & Hp & Hpost).
    rewrite psem_csrrw_mscratch in Hp. injection Hp as <-.
    exists le. exact Hpost.
  Qed.


  (** Lecture d'un CSR de classe « cinq » en mode M : [csrrs rd, c12, x0] ([csrr rd, c12]). *)
  Lemma psem_csrr regs h pc rd c12 :
    perm_trap Machine false c12 = false ->
    ccls_of (lookupCSR c12) = CFive ->
    psem_ins (CSRInstruction (Csrrs rd 0 c12)) regs h Machine pc
    = Some (mkOut (setReg rd (ZToReg (csr_get h (lookupCSR c12))) regs) h Machine None false).
  Proof.
    intros Hp Hc.
    cbv [psem_ins psem_ci csr_out csr_nontrap csr_addr_of csr_isw]. cbn [negb Z.eqb Pos.eqb].
    rewrite Hp, Hc. cbn [cread cwrite fst snd]. reflexivity.
  Qed.

  Lemma step_csrr m mc h z rd c12 post :
    @hw_ok width h ->
    perm_trap Machine false c12 = false ->
    ccls_of (lookupCSR c12) = CFive ->
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = CSRInstruction (Csrrs rd 0 c12) ->
    mcomp_sat_priv (run1 RV32IM : free action result unit)
      (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h) Machine) (fun _ => post) post ->
    exists le,
      post (apply_out (mkOut (setReg rd (ZToReg (csr_get h (lookupCSR c12))) m.(RiscvMachine.getRegs)) h Machine None false)
             (RiscvMachine.withLeakageEvent le
                (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))
             (MetricLogging.addMetricLoads 1 mc)).
  Proof.
    intros Hok Hp Hc Hx Hl Hd Hrun.
    destruct (run1_priv (Hw := Hw) RV32IM m mc h Machine z (CSRInstruction (Csrrs rd 0 c12)) post Hok I eq_refl Hx Hl Hd Hrun)
      as (out & le & Hq & Hpost).
    rewrite psem_csrr in Hq by assumption. injection Hq as <-.
    exists le. exact Hpost.
  Qed.

  (** Écriture d'un CSR de classe « cinq » en mode M : [csrrw rd, c12, rs]. *)
  Lemma psem_csrrw regs h pc rd rs c12 :
    perm_trap Machine true c12 = false ->
    ccls_of (lookupCSR c12) = CFive ->
    psem_ins (CSRInstruction (Csrrw rd rs c12)) regs h Machine pc
    = Some (mkOut (if negb (Z.eqb rd 0) then setReg rd (ZToReg (csr_get h (lookupCSR c12))) regs else regs)
                  (csr_set h (lookupCSR c12) (regToZ_unsigned (getReg regs rs))) Machine None false).
  Proof.
    intros Hp Hc.
    cbv [psem_ins psem_ci csr_out csr_nontrap csr_addr_of csr_isw].
    rewrite Hp, Hc. cbn [cread cwrite fst snd]. reflexivity.
  Qed.


  Lemma step_csrrw m mc h z rd rs c12 post :
    @hw_ok width h ->
    perm_trap Machine true c12 = false ->
    ccls_of (lookupCSR c12) = CFive ->
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = CSRInstruction (Csrrw rd rs c12) ->
    mcomp_sat_priv (run1 RV32IM : free action result unit)
      (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h) Machine) (fun _ => post) post ->
    exists le,
      post (apply_out (mkOut (if negb (Z.eqb rd 0) then setReg rd (ZToReg (csr_get h (lookupCSR c12))) m.(RiscvMachine.getRegs)
                              else m.(RiscvMachine.getRegs))
                             (csr_set h (lookupCSR c12) (regToZ_unsigned (getReg m.(RiscvMachine.getRegs) rs))) Machine None false)
             (RiscvMachine.withLeakageEvent le
                (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))
             (MetricLogging.addMetricLoads 1 mc)).
  Proof.
    intros Hok Hp Hc Hx Hl Hd Hrun.
    destruct (run1_priv (Hw := Hw) RV32IM m mc h Machine z (CSRInstruction (Csrrw rd rs c12)) post Hok I eq_refl Hx Hl Hd Hrun)
      as (out & le & Hq & Hpost).
    rewrite psem_csrrw in Hq by assumption. injection Hq as <-.
    exists le. exact Hpost.
  Qed.

  (** [mret] en mode M. *)
  Lemma psem_mret regs h pc :
    psem_ins (CSRInstruction Mret) regs h Machine pc
    = Some (mkOut regs (mret_hw h) (decodePrivMode h.(h_mpp)) (Some (ZToReg h.(h_mepc))) false).
  Proof. reflexivity. Qed.

  Lemma step_mret m mc h z post :
    @hw_ok width h ->
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = CSRInstruction Mret ->
    mcomp_sat_priv (run1 RV32IM : free action result unit)
      (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h) Machine) (fun _ => post) post ->
    exists le,
      post (apply_out (mkOut m.(RiscvMachine.getRegs) (mret_hw h) (decodePrivMode h.(h_mpp))
                             (Some (ZToReg h.(h_mepc))) false)
             (RiscvMachine.withLeakageEvent le
                (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))
             (MetricLogging.addMetricLoads 1 mc)).
  Proof.
    intros Hok Hx Hl Hd Hrun.
    destruct (run1_priv (Hw := Hw) RV32IM m mc h Machine z (CSRInstruction Mret) post Hok I eq_refl Hx Hl Hd Hrun)
      as (out & le & Hq & Hpost).
    rewrite psem_mret in Hq. injection Hq as <-.
    exists le. exact Hpost.
  Qed.
End KernelCsr.
