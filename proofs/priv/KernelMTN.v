(** * T14 lot 3c : règles de sûreté du code machine du mode M avec compte (engendré par scripts/mk-mtn.py à partir de KernelMT.v).

    [RTsN n Q P] : de tout état de [Q], toute exécution atteint [P] en au plus [n] pas.  Chaque règle [MTN_<instruction>]
    est celle de [KernelMT] avec un pas de plus au compte.  Aucun axiome. *)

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
Require Import riscv.Spec.CSR riscv.Spec.CSRField riscv.Spec.CSRSpec riscv.Spec.ExecuteCSR riscv.Spec.Machine.
Require Import processor.KernelRT.
Require Import processor.KernelUT.
Import ListNotations.

Local Open Scope Z_scope.

Require Import processor.KernelMT processor.KernelCount.
Import ListNotations.

Local Open Scope Z_scope.

Section KernelMTN.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  (** [RTsN n Q P] : de tout état de [Q], toute exécution (sûre) atteint [P] en au plus [n] pas. *)
  Definition RTsN (n: nat) (Q: MPrivMachine -> Prop) (P: MPrivMachine -> Prop) : Prop :=
    forall s, Q s -> runsToN RTstep n s P.

  Lemma RTsN_mono (n m: nat) Q P : (n <= m)%nat -> RTsN n Q P -> RTsN m Q P.
  Proof. intros H HU s Hs. exact (runsToN_mono _ n m s P H (HU s Hs)). Qed.

  Lemma RTsN_weak n (Q P P': MPrivMachine -> Prop) : RTsN n Q P -> (forall t, P t -> P' t) -> RTsN n Q P'.
  Proof. intros H Hp s Hs. exact (runsToN_weaken _ n s P P' (H s Hs) Hp). Qed.

  Lemma RTsN_RTs n Q P : RTsN n Q P -> RTs Q P.
  Proof. intros H s Hs. exact (runsToN_runsTo _ n s P (H s Hs)). Qed.

  Lemma RTsN_trans n m Q R P : RTsN n Q R -> RTsN m R P -> RTsN (n + m) Q P.
  Proof. intros H1 H2 s Hs. exact (runsToN_trans _ n m s R P (H1 s Hs) (fun t Ht => H2 t Ht)). Qed.

  Ltac mloop :=
    repeat first
      [ rewrite sat_bind | rewrite sat_ret | rewrite sat_getRegister | rewrite sat_getPC | rewrite sat_leakEvent
      | rewrite sat_setRegister | rewrite sat_setPC | rewrite sat_endCycleNormal | (progress cbn beta) ].

  (** Règle générale : une instruction lisible et exécutable dont la queue mène dans [Q] sans trap, où [P] est atteint
      en [n] pas, donne [P] en [S n] pas. *)
  Lemma MTN_tail pc regs mem xa lg h i P (Q: MPrivMachine -> Prop) {n: nat} :
    fetchable pc mem xa i ->
    (forall m mc, @hw_okM width h -> m.(RiscvMachine.getPc) = pc -> m.(RiscvMachine.getNextPc) = Zmod.add pc 4 ->
        m.(RiscvMachine.getRegs) = regs -> m.(RiscvMachine.getMem) = mem -> m.(RiscvMachine.getXAddrs) = xa ->
        m.(RiscvMachine.getLog) = lg ->
        mcomp_sat_priv (tail_of i)
          (sP (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr pc)) m) (addMetricLoads 1 mc) (of_hw h) Machine)
          (fun _ => Q) (fun _ => False)) ->
    RTsN n Q P -> RTsN (S n) (St pc regs mem xa lg h) P.
  Proof.
    intros (Hx & Hl & Hv) Htail HQ s (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa & Hlg).
    eapply rtnStep with (mid := Q); [|exact HQ].
    split; [reflexivity|].
    destruct m as [r0 p0 n0 m0 x0 l0 t0]. cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp, Hr, Hm, Hxa, Hlg. subst.
    apply (proj2 (run1_pre RV32IM (RiscvMachine.mkRiscvMachine regs pc (Zmod.add pc 4) mem xa lg t0) mc _ Machine (encode i) i _ _ eq_refl Hx Hl (decode_fetched _ _ Hv eq_refl))).
    eapply sat_weaken; [| |exact (Htail (RiscvMachine.mkRiscvMachine regs pc (Zmod.add pc 4) mem xa lg t0) mc Hok eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)].
    - intros r s' Hs'. exact Hs'.
    - intros s' H. exact H.
  Qed.

  Ltac mfin2 :=
    cbn in *; subst;
    (split; [assumption|]); eexists _, _; (split; [reflexivity|]); cbn; repeat split; reflexivity.

  Ltac mdestr m Hpc Hnp Hr Hm Hx :=
    destruct m as [?r0 ?p0 ?n0 ?m0 ?x0 ?l0 ?t0];
    cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs] in Hpc, Hnp, Hr, Hm, Hx; subst.

  Ltac mprep :=
    unfold tail_of;
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I];
    mloop; cbv [Execute.execute ExecuteI.execute]; mloop;
    cbn [RiscvMachine.getPc RiscvMachine.getRegs RiscvMachine.withLeakageEvent].

  (** [addi] *)
  Lemma MTN_addi pc regs mem xa lg h rd rs imm P {n: nat} :
    fetchable pc mem xa (IInstruction (Addi rd rs imm)) ->
    RTsN n (St (Zmod.add pc 4) (setReg rd (Utility.add (getReg regs rs) (ZToReg imm)) regs) mem xa lg h) P ->
    RTsN (S n) (St pc regs mem xa lg h) P.
  Proof.
    intros Hf Hnext.
    refine (MTN_tail pc regs mem xa lg h _ P _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. mdestr m Hpc Hnp Hr Hm Hx.
    mprep. mfin2.
  Qed.

  (** [lw] *)
  Lemma MTN_lw pc regs mem xa lg h rd rs imm z P {n: nat} :
    fetchable pc mem xa (IInstruction (Lw rd rs imm)) ->
    pmp_gate Execute (of_hw h) Machine Load (regToZ_unsigned (Utility.add (getReg regs rs) (ZToReg imm))) 4 = true ->
    Memory.load_Z mem (Utility.add (getReg regs rs) (ZToReg imm)) 4 = Some z ->
    RTsN n (St (Zmod.add pc 4) (setReg rd (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) regs) mem xa lg h) P ->
    RTsN (S n) (St pc regs mem xa lg h) P.
  Proof.
    intros Hf Hg Hlz Hnext.
    refine (MTN_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. mdestr m Hpc Hnp Hr Hm Hx.
    mprep. cbv [Spec.VirtualMemory.translate DefaultRiscvState]. mloop.
    rewrite (sat_loadWord_exec _ z);
      [ cbn beta; mloop | exact Hg | cbn [RiscvMachine.getMem RiscvMachine.withLeakageEvent]; exact Hlz ].
    mfin2.
  Qed.

  (** [sw] *)
  Lemma MTN_sw pc regs mem xa lg h rs1 rs2 imm mem' P {n: nat} :
    fetchable pc mem xa (IInstruction (Sw rs1 rs2 imm)) ->
    pmp_gate Execute (of_hw h) Machine Store (regToZ_unsigned (Utility.add (getReg regs rs1) (ZToReg imm))) 4 = true ->
    Memory.store_bytes 4 mem (Utility.add (getReg regs rs1) (ZToReg imm)) (regToInt32 (getReg regs rs2)) = Some mem' ->
    RTsN n (St (Zmod.add pc 4) regs mem' (invalidateWrittenXAddrs 4 (Utility.add (getReg regs rs1) (ZToReg imm)) xa) lg h) P ->
    RTsN (S n) (St pc regs mem xa lg h) P.
  Proof.
    intros Hf Hg Hs Hnext.
    refine (MTN_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. mdestr m Hpc Hnp Hr Hm Hx.
    mprep. cbv [Spec.VirtualMemory.translate DefaultRiscvState]. mloop.
    rewrite (sat_storeWord_exec _ _ mem');
      [ cbn beta; mloop | exact Hg | cbn [RiscvMachine.getMem RiscvMachine.withLeakageEvent]; exact Hs ].
    mfin2.
  Qed.

  (** [jal] *)
  Lemma MTN_jal pc regs mem xa lg h rd imm P {n: nat} :
    fetchable pc mem xa (IInstruction (Jal rd imm)) ->
    Utility.remu (Utility.add pc (ZToReg imm)) (ZToReg 4) = ZToReg 0 ->
    RTsN n (St (Utility.add pc (ZToReg imm)) (setReg rd (Utility.add pc (ZToReg 4)) regs) mem xa lg h) P ->
    RTsN (S n) (St pc regs mem xa lg h) P.
  Proof.
    intros Hf Hal Hnext.
    refine (MTN_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. mdestr m Hpc Hnp Hr Hm Hx.
    mprep.
    rewrite Hal.
    match goal with |- context [if ?c then _ else _] => replace c with false by (symmetry; exact (negb_reg_eqb_refl _)) end.
    cbn iota. mloop.
    mfin2.
  Qed.

  Ltac mgetloop :=
    repeat first
      [ rewrite sat_bind | rewrite sat_ret | rewrite sat_getRegister | rewrite sat_setRegister
      | rewrite sat_endCycleNormal | (progress cbn beta) ].

  (** [csrrw rd, c12, rs] avec classe « cinq » : sans trap. *)
  Lemma MTN_csrrw pc regs mem xa lg h rd rs c12 P {n: nat} :
    fetchable pc mem xa (CSRInstruction (Csrrw rd rs c12)) ->
    perm_trap Machine true c12 = false -> ccls_of (lookupCSR c12) = CFive ->
    (@hw_okM width h -> @hw_okM width (csr_set h (lookupCSR c12) (regToZ_unsigned (getReg regs rs)))) ->
    RTsN n (St (Zmod.add pc 4)
           (if negb (Z.eqb rd 0) then setReg rd (ZToReg (csr_get h (lookupCSR c12))) regs else regs) mem xa lg
           (csr_set h (lookupCSR c12) (regToZ_unsigned (getReg regs rs)))) P ->
    RTsN (S n) (St pc regs mem xa lg h) P.
  Proof.
    intros Hf Hp Hc Hok' Hnext.
    refine (MTN_tail pc regs mem xa lg h _ P _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. mdestr m Hpc Hnp Hr Hm Hx. pose proof (Hok' Hok) as Hok2.
    unfold tail_of.
    match goal with |- context [LeakageOfInstr.leakage_of_instr ?g ?i0] =>
      assert (Hleak: LeakageOfInstr.leakage_of_instr g i0 = (Return None : M (option LeakageOfInstr.LeakageEvent)))
        by reflexivity;
      rewrite Hleak
    end.
    mloop. cbn [Execute.execute]. cbv [ExecuteCSR.execute].
    rewrite sat_bind. refine (proj2 (sat_perm_ok2 true c12 _ _ h Machine _ _ Hp) _).
    mloop. rewrite (sat_getCSR_five (Hw := Hw) (lookupCSR c12) h _ _ _ _ _ (five_of_cls _ Hc) (proj1 Hok)). cbn beta.
    rewrite sat_bind, (sat_setCSR_five (lookupCSR c12) _ h _ _ _ _ _ (five_of_cls _ Hc)). cbn beta.
    rewrite sat_wrrd. mloop.
    mfin2.
  Qed.

  (** [csrrs rd, c12, x0] ([csrr rd, c12]) avec classe « cinq » : lecture seule, sans trap. *)
  Lemma MTN_csrr pc regs mem xa lg h rd c12 P {n: nat} :
    fetchable pc mem xa (CSRInstruction (Csrrs rd 0 c12)) ->
    perm_trap Machine false c12 = false -> ccls_of (lookupCSR c12) = CFive ->
    RTsN n (St (Zmod.add pc 4) (setReg rd (ZToReg (csr_get h (lookupCSR c12))) regs) mem xa lg h) P ->
    RTsN (S n) (St pc regs mem xa lg h) P.
  Proof.
    intros Hf Hp Hc Hnext.
    refine (MTN_tail pc regs mem xa lg h _ P _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. mdestr m Hpc Hnp Hr Hm Hx.
    unfold tail_of.
    match goal with |- context [LeakageOfInstr.leakage_of_instr ?g ?i0] =>
      assert (Hleak: LeakageOfInstr.leakage_of_instr g i0 = (Return None : M (option LeakageOfInstr.LeakageEvent)))
        by reflexivity;
      rewrite Hleak
    end.
    mloop. cbn [Execute.execute]. cbv [ExecuteCSR.execute].
    rewrite sat_bind. refine (proj2 (sat_perm_ok2 false c12 _ _ h Machine _ _ Hp) _).
    mloop. rewrite (sat_getCSR_five (Hw := Hw) (lookupCSR c12) h _ _ _ _ _ (five_of_cls _ Hc) (proj1 Hok)). cbn beta.
    cbv [when]. cbn [Z.eqb Pos.eqb negb]. mloop.
    mfin2.
  Qed.

  (** [mret] : passe en mode utilisateur au [mepc] (état [StRet]). *)
  Lemma MTN_mret pc regs mem xa lg h P {n: nat} :
    fetchable pc mem xa (CSRInstruction Mret) ->
    (@hw_ok width h -> @hw_ok width (mret_hw h)) ->
    RTsN n (StRet regs mem xa lg h) P ->
    RTsN (S n) (St pc regs mem xa lg h) P.
  Proof.
    intros Hf Hok' Hnext.
    refine (MTN_tail pc regs mem xa lg h _ P _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. mdestr m Hpc Hnp Hr Hm Hx. pose proof (Hok' (proj1 Hok)) as Hok2.
    unfold tail_of.
    match goal with |- context [LeakageOfInstr.leakage_of_instr ?g ?i0] =>
      assert (Hleak: LeakageOfInstr.leakage_of_instr g i0 = (Return None : M (option LeakageOfInstr.LeakageEvent)))
        by reflexivity;
      rewrite Hleak
    end.
    mloop. cbn [Execute.execute]. cbv [ExecuteCSR.execute].
    rewrite sat_bind, sat_get_mode. cbn beta.
    rewrite sat_bind. change (PrivMode_ltb Machine Machine) with false. cbv [when]. cbn iota. rewrite sat_ret. cbn beta.
    (* isa-conf2 lot C : MPRV remis à 0 quand MPP ≠ M (patches/riscv-coq/0006) *)
    rewrite sat_bind, sat_get_mpp. cbn beta. change (r_mpp (of_hw h)) with (h_mpp h).
    rewrite sat_bind. cbv [when].
    destruct (Z.eqb (h_mpp h) 3) eqn:E3; cbn [negb]; [rewrite sat_ret | rewrite sat_set_mprv]; cbn beta.
    all: repeat first [ rewrite sat_bind | rewrite sat_ret | rewrite sat_get_mpp | rewrite sat_set_mpp | rewrite sat_set_mode
                 | rewrite sat_get_mpie | rewrite sat_set_mpie | rewrite sat_set_mie | rewrite sat_get_mepc
                 | rewrite sat_setPC | rewrite sat_endCycleNormal | (progress cbn beta) ].
    all: split; [exact Hok2|]. all: eexists _, _. all: split; [cbv [mret_hw mret_mprv]; rewrite E3; reflexivity|].
    all: cbn; repeat split; reflexivity.
  Qed.
End KernelMTN.
