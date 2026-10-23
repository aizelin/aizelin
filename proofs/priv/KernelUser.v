(** * J6 : le pas matériel « [ecall] en mode U » (entrée de trap depuis un programme utilisateur).

    Jusqu'ici les preuves du noyau partaient d'une machine déjà arrivée au vecteur de trap en mode M.
    Ce fichier relie cet état d'arrivée à l'instruction [ecall] exécutée en mode U sur la plateforme
    privilégiée : sous l'hypothèse que le calcul est sûr jusqu'à une postcondition [post] (la même
    pour la fin normale et pour le trap, comme dans [run1_priv]), [post] est vraie de l'état
    [trapped h m mc le], c'est-à-dire :
    - mode M, pc = base de [mtvec], nextPc = pc + 4 ;
    - registres, mémoire et [xaddrs] inchangés (le trap ne touche à aucun registre général) ;
    - CSR : [trap_hw h User pc 8] (mepc = pc, mcause = 8, mtval = 0, MPIE = 0, MPP = U) ;
      [mscratch], [mtvec] et la PMP sont inchangés. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Spec.LeakageOfInstr.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelExit.

Local Open Scope Z_scope.

Section KernelUser.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.

  Lemma psem_ecall_user regs h pc :
    psem_ins (CSRInstruction Ecall) regs h User pc = Some (trap_out h User pc 8 regs).
  Proof. reflexivity. Qed.

  (** La machine de base après le trap : registres conservés, pc = vecteur. *)
  Definition trap_mach (h: HW) (m: RiscvMachine.RiscvMachine) (le: option LeakageOfInstr.LeakageEvent)
    : RiscvMachine.RiscvMachine :=
    MinimalMMIO.updatePc (RiscvMachine.withNextPc (trap_target h)
      (RiscvMachine.withRegs m.(RiscvMachine.getRegs)
        (RiscvMachine.withLeakageEvent le
          (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m)))).

  Definition trapped (h: HW) (m: RiscvMachine.RiscvMachine) (mc: MetricLog)
             (le: option LeakageOfInstr.LeakageEvent) : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (trap_mach h m le)
                      (addMetricInstructions 1 (addMetricJumps 1 (addMetricLoads 1 mc))))
                   (of_hw (trap_hw h User (regToZ_unsigned m.(RiscvMachine.getPc)) 8)) Machine.

  Lemma trap_mach_pc h m le : (trap_mach h m le).(RiscvMachine.getPc) = trap_target h.
  Proof. destruct m; reflexivity. Qed.
  Lemma trap_mach_npc h m le :
    (trap_mach h m le).(RiscvMachine.getNextPc) = Zmod.add (trap_target h) 4.
  Proof. destruct m; reflexivity. Qed.
  Lemma trap_mach_regs h m le : (trap_mach h m le).(RiscvMachine.getRegs) = m.(RiscvMachine.getRegs).
  Proof. destruct m; reflexivity. Qed.
  Lemma trap_mach_mem h m le : (trap_mach h m le).(RiscvMachine.getMem) = m.(RiscvMachine.getMem).
  Proof. destruct m; reflexivity. Qed.
  Lemma trap_mach_xaddrs h m le : (trap_mach h m le).(RiscvMachine.getXAddrs) = m.(RiscvMachine.getXAddrs).
  Proof. destruct m; reflexivity. Qed.

  (** Un pas [ecall] en mode U : si le calcul est sûr, l'état d'arrivée du trap est connu. *)
  Lemma step_ecall_user m mc h z post :
    @hw_ok width h ->
    pmp_fetchR (of_hw h) User (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = CSRInstruction Ecall ->
    mcomp_sat_priv (run1 RV32IM : free action result unit)
      (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h) User) (fun _ => post) post ->
    exists le, post (trapped h m mc le).
  Proof.
    intros Hok Hf Hx Hl Hd Hrun.
    destruct (run1_priv (Hw := Hw) RV32IM m mc h User z (CSRInstruction Ecall) post Hok I Hf Hx Hl Hd Hrun)
      as (out & le & Hq & Hpost).
    rewrite psem_ecall_user in Hq. injection Hq as <-.
    exists le. exact Hpost.
  Qed.

  (** Les CSR de l'état d'arrivée sont valides (cause et info quelconques dans leurs bornes). *)
  Lemma hw_ok_trap_i_user h pc cause info :
    @hw_ok width h -> 0 <= pc < 2 ^ 32 -> 0 <= cause < 2 ^ 31 -> 0 <= info < 2 ^ width ->
    @hw_ok width (trap_hw_i h User pc cause info).
  Proof.
    intros Hok Hpc Hc Hi.
    pose proof (hw_ok_mepc (Hw := Hw) (Mem := Mem) (Registers := Registers) (mmio_spec := mmio_spec) h pc Hok Hpc) as H1.
    destruct H1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17).
    destruct Hok as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15 & B16 & B17).
    cbv [hw_ok trap_hw_i hs_mepc u32 encodePrivMode] in *.
    cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp
      h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3] in *.
    subst width. change (2 ^ 32) with 4294967296 in *. change (2 ^ 31) with 2147483648 in *.
    repeat split; try assumption; first [lia | left; reflexivity | right; reflexivity].
  Qed.

  Lemma hw_ok_trap_user h pc :
    @hw_ok width h -> 0 <= pc < 2 ^ 32 -> @hw_ok width (trap_hw h User pc 8).
  Proof.
    intros Hok Hpc. exact (hw_ok_trap_i_user h pc 8 0 Hok Hpc ltac:(split; [lia | change (2 ^ 31) with 2147483648; lia])
                             ltac:(split; [lia | rewrite Hw; change (2 ^ 32) with 4294967296; lia])).
  Qed.
End KernelUser.
