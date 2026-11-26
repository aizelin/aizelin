(** * C4c : les routines de réglage PMP des deux processus, et les pas simples du mode M.

    Le stub de sortie ([KernelExit]) appelle, par [jalr ra, 0(t0)] avec [t0] = mot 0 du contexte, la routine de son
    processus : [snip_prog cfgP0] (à [snip_addr cfgP0] = 0x60) ou [snip_prog cfgP1] (à 0x9C).  Chacune écrit les
    quatre registres d'adresses et [pmpcfg0] du processus ([KernelPmpProc]) puis revient par [jalr x0, 0(ra)].
    [Trip_snip] : la routine, en 15 pas, mène au retour avec les CSR [hs_pmp h c] ; seul [t0] a changé.

    Ce fichier reçoit aussi les pas simples ([lui], [addi], [csrrw] de classe « cinq », suites [exec_list]) qui
    étaient dans [KernelBoot], et [jalr] en mode M. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import coqutil.Z.bitblast.
Require Import coqutil.Z.Lia.
Require Import riscv.Utility.Utility riscv.Utility.MkMachineWidth.
Require Import riscv.Utility.Monads.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.CSR.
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
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.PrivPlatform.
Require Import processor.PmpSpec.
Require Import processor.CsrSpec.
Require Import processor.KernelModel.
Require Import processor.KernelProg.
Require Import processor.KernelStep.
Require Import processor.KernelMem.
Require Import processor.KernelRuns.
Require Import processor.KernelRT.
Require Import processor.KernelTrip.
Require Import processor.KernelSaves.
Require Import processor.KernelEntry.
Require Import processor.KernelPmpProc processor.KernelConf2 processor.KernelPhase processor.KernelUT processor.KernelMT.
Import ListNotations.

Local Open Scope Z_scope.

Ltac exact_m H := match type of H with runs _ _ (mkMPrivMachine (mkMetricRiscvMachine ?mm _) _ _) _ => exact mm end.

Section KernelSimple.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Lemma land_m4 v : 0 <= v -> Z.land v (-4) = 4 * (v / 4).
  Proof.
    intros H. change (-4) with (Z.lnot (Z.ones 2)). rewrite <-Z.ldiff_land.
    rewrite Z.ldiff_ones_r by lia.
    rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 2) with 4. lia.
  Qed.

  Lemma hw_ok_mepc h v : @hw_ok width h -> 0 <= v < 2 ^ 32 -> @hw_ok width (hs_mepc h (Z.land v (-4))).
  Proof.
    intros Hok Hv.
    destruct Hok as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20).
    cbv [hw_ok hs_mepc u32]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp
      h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3].
    rewrite (land_m4 v) by lia. subst width. change (2 ^ 32) with 4294967296 in *. cbv [u32] in *. change (2 ^ 32) with 4294967296 in *.
    repeat match goal with H: _ /\ _ |- _ => destruct H end.
    repeat split. all: try assumption.
    - Z.div_mod_to_equations; lia.
    - Z.div_mod_to_equations; lia.
    - assert (E: Z.land (4 * (v / 4)) 3 = (4 * (v / 4)) mod 4).
      { change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. }
      rewrite E. rewrite Z.mul_comm. apply Z.mod_mul. lia.
  Qed.

  (** isa-conf : [mtvec] reçoit l'adresse écrite alignée sur 4 (mode direct seul). *)
  Lemma hw_ok_mtvec h v : @hw_ok width h -> 0 <= v < 2 ^ 32 -> @hw_ok width (hs_mtvec h (Z.land v (-4))).
  Proof.
    intros Hok Hv.
    destruct Hok as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20).
    cbv [hw_ok hs_mtvec u32]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp
      h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3].
    rewrite (land_m4 v) by lia. subst width. change (2 ^ 32) with 4294967296 in *. cbv [u32] in *. change (2 ^ 32) with 4294967296 in *.
    repeat match goal with H: _ /\ _ |- _ => destruct H end.
    repeat split. all: try assumption.
    all: Z.div_mod_to_equations; lia.
  Qed.

  (** ** [lui] et [addi] : un pas *)
  Lemma step_lui m mc cs md z rd imm post :
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction (Lui rd imm) ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    mcomp_sat_priv (run1 RV32IM : M unit) (sP m mc cs md) (fun _ => post) post ->
    exists le, post (sP (MinimalMMIO.updatePc (RiscvMachine.withRegs
               (setReg rd (ZToReg imm) m.(RiscvMachine.getRegs))
               (RiscvMachine.withLeakageEvent le
                 (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))))
            (addMetricInstructions 1 (addMetricLoads 1 mc)) cs md).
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
    apply elim_setRegister in H1. cbn beta in H1.
    apply elim_endCycleNormal in H1.
    eexists. exact H1.
  Qed.

  Lemma runs_lui k m mc cs md z rd imm post :
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction (Lui rd imm) ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    runs RV32IM (S k) (sP m mc cs md) post ->
    exists le, runs RV32IM k (sP (MinimalMMIO.updatePc (RiscvMachine.withRegs
               (setReg rd (ZToReg imm) m.(RiscvMachine.getRegs))
               (RiscvMachine.withLeakageEvent le
                 (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr m.(RiscvMachine.getPc))) m))))
            (addMetricInstructions 1 (addMetricLoads 1 mc)) cs md) post.
  Proof.
    intros Hx Hl Hd Hf H. cbn [runs] in H.
    exact (step_lui m mc cs md z rd imm _ Hx Hl Hd Hf (runs_to_sat _ _ _ H)).
  Qed.

End KernelSimple.

Section KernelSimple2.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Lemma TripE_addi pc regs mem xa lg h rd rs imm :
    fetchable pc mem xa (IInstruction (Addi rd rs imm)) ->
    TripE 1 (St pc regs mem xa lg h)
           (St (Zmod.add pc 4) (setReg rd (Utility.add (getReg regs rs) (ZToReg imm)) regs) mem xa lg h).
  Proof.
    intros (Hx & Hl & Hv) k s post (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa & Hlg) H.
    cbn [Nat.add] in H.
    destruct m as [r0 p0 n0 m0 x0 l0 t0]; cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp, Hr, Hm, Hxa, Hlg; subst.
    destruct (runs_addi k ltac:(exact_m H) mc (of_hw h) Machine _ rd rs imm post Hx Hl
               (decode_fetched _ _ Hv eq_refl) eq_refl H) as (le & H').
    eexists. split; [|exact H'].
    split; [exact Hok|]. eexists _, _. split; [reflexivity|].
    cbn. repeat split; reflexivity.
  Qed.

  Lemma TripE_lui pc regs mem xa lg h rd imm :
    fetchable pc mem xa (IInstruction (Lui rd imm)) ->
    TripE 1 (St pc regs mem xa lg h)
           (St (Zmod.add pc 4) (setReg rd (ZToReg imm) regs) mem xa lg h).
  Proof.
    intros (Hx & Hl & Hv) k s post (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa & Hlg) H.
    cbn [Nat.add] in H.
    destruct m as [r0 p0 n0 m0 x0 l0 t0]; cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp, Hr, Hm, Hxa, Hlg; subst.
    destruct (runs_lui k ltac:(exact_m H) mc (of_hw h) Machine _ rd imm post Hx Hl
               (decode_fetched _ _ Hv eq_refl) eq_refl H) as (le & H').
    eexists. split; [|exact H'].
    split; [exact Hok|]. eexists _, _. split; [reflexivity|].
    cbn. repeat split; reflexivity.
  Qed.

  Lemma Trip_addi pc regs mem xa lg h rd rs imm :
    fetchable pc mem xa (IInstruction (Addi rd rs imm)) ->
    Trip 1 (St pc regs mem xa lg h)
           (St (Zmod.add pc 4) (setReg rd (Utility.add (getReg regs rs) (ZToReg imm)) regs) mem xa lg h).
  Proof.
    intros. apply Trip_of_E; [eapply TripE_addi; eassumption | intros s Hs; exact (St_mode _ _ _ _ _ _ _ Hs)].
  Qed.

  Lemma Trip_lui pc regs mem xa lg h rd imm :
    fetchable pc mem xa (IInstruction (Lui rd imm)) ->
    Trip 1 (St pc regs mem xa lg h) (St (Zmod.add pc 4) (setReg rd (ZToReg imm) regs) mem xa lg h).
  Proof.
    intros. apply Trip_of_E; [eapply TripE_lui; eassumption | intros s Hs; exact (St_mode _ _ _ _ _ _ _ Hs)].
  Qed.

  (** ** Une suite d'instructions simples *)
  Definition exec1 (i: Instruction) (regs: Registers) (h: HW) : Registers * HW :=
    match i with
    | IInstruction (Addi rd rs imm) => (setReg rd (Utility.add (getReg regs rs) (ZToReg imm)) regs, h)
    | IInstruction (Lui rd imm) => (setReg rd (ZToReg imm) regs, h)
    | CSRInstruction (Csrrw rd rs c12) =>
        ((if negb (Z.eqb rd 0) then setReg rd (ZToReg (csr_get h (lookupCSR c12))) regs else regs),
         csr_set h (lookupCSR c12) (regToZ_unsigned (getReg regs rs)))
    | _ => (regs, h)
    end.

  Fixpoint exec_list (L: list Instruction) (regs: Registers) (h: HW) : Registers * HW :=
    match L with
    | nil => (regs, h)
    | i :: L' => exec_list L' (fst (exec1 i regs h)) (snd (exec1 i regs h))
    end.

  Definition simple_ok (i: Instruction) (regs: Registers) (h: HW) : Prop :=
    match i with
    | IInstruction (Addi _ _ _) | IInstruction (Lui _ _) => True
    | CSRInstruction (Csrrw rd rs c12) =>
        perm_trap Machine true c12 = false /\ ccls_of (lookupCSR c12) = CFive /\
        (@hw_okM width h -> @hw_okM width (csr_set h (lookupCSR c12) (regToZ_unsigned (getReg regs rs))))
    | _ => False
    end.

  Fixpoint simple_all (L: list Instruction) (regs: Registers) (h: HW) : Prop :=
    match L with
    | nil => True
    | i :: L' => simple_ok i regs h /\ simple_all L' (fst (exec1 i regs h)) (snd (exec1 i regs h))
    end.

  Lemma Trip_simple L : forall pc regs mem xa lg h,
    CodeAt mem pc L -> XAt xa pc (length L) -> simple_all L regs h ->
    Trip (length L) (St pc regs mem xa lg h)
         (St (adv pc (length L)) (fst (exec_list L regs h)) mem xa lg (snd (exec_list L regs h))).
  Proof.
    induction L as [|i L IH]; intros pc regs mem xa lg h HC HX HS.
    - intros s Post HPost HP HR. exists s. split; [exact HP | exact HR].
    - cbn [CodeAt] in HC. destruct HC as (Hl & Hv & HC').
      cbn [XAt length] in HX. destruct HX as (Hx & HX').
      cbn [simple_all] in HS. destruct HS as (Hok & HS').
      assert (Hf: fetchable pc mem xa i) by exact (conj Hx (conj Hl Hv)).
      assert (T1: Trip 1 (St pc regs mem xa lg h)
                    (St (Zmod.add pc 4) (fst (exec1 i regs h)) mem xa lg (snd (exec1 i regs h)))).
      { destruct i as [ii | ? | ? | ? | ? | ? | ? | ? | ci | ?]; cbn [simple_ok] in Hok; try contradiction Hok.
        - destruct ii; try contradiction Hok.
          + exact (Trip_addi _ _ _ _ _ _ _ _ _ Hf).
          + exact (Trip_lui _ _ _ _ _ _ _ _ Hf).
        - destruct ci; try contradiction Hok.
          destruct Hok as (Hp & Hc & Hh).
          exact (Trip_csrrw (Hw := Hw) _ _ _ _ _ _ _ _ _ Hp Hc Hh Hf). }
      exact (Trip_seq _ _ _ _ _ T1 (IH (Zmod.add pc 4) _ mem xa lg _ HC' HX' HS')).
  Qed.

  (** ** Validité des CSR après une écriture *)
  Lemma bit01 v i j : 0 <= i -> j = i + 1 -> bitSlice v i j = 0 \/ bitSlice v i j = 1.
  Proof.
    intros Hi Hj. subst j. rewrite bitSlice_alt by lia.
    replace (i + 1 - i) with 1 by lia. rewrite Z.pow_1_r.
    pose proof (Z.mod_pos_bound (v / 2 ^ i) 2 ltac:(lia)). lia.
  Qed.

  Lemma mpp_filter_ok cur p : (cur = 0 \/ cur = 3) -> mpp_filter cur p = 0 \/ mpp_filter cur p = 3.
  Proof.
    intros H. unfold mpp_filter.
    destruct (Z.eqb p 0) eqn:E0; [apply Z.eqb_eq in E0; left; exact E0|].
    destruct (Z.eqb p 3) eqn:E3; [apply Z.eqb_eq in E3; right; exact E3|].
    exact H.
  Qed.

  (** isa-conf2 lot C : [mstatus] et [pmpcfg0] par une forme explicite ([change] vers le [mkHW], puis [conj]) ; une
      recherche ([first], [assumption]) fait déplier [bitSlice v _ _] ou [pmp_legal v] par la conversion et sature la
      mémoire, à la tactique comme au [Qed]. *)
  Lemma hw_ok_mstatus_set h v : @hw_ok width h -> @hw_ok width (csr_set h riscv.Spec.CSR.MStatus v).
  Proof.
    intros (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20).
    change (csr_set h riscv.Spec.CSR.MStatus v) with
      (mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) (bitSlice v 3 4) (bitSlice v 7 8)
            (mpp_filter h.(h_mpp) (bitSlice v 11 13)) h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
            h.(h_pmpcfg0) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) (bitSlice v 21 22) (bitSlice v 17 18)).
    exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj (bit01 v 3 4 ltac:(lia) eq_refl)
          (conj (bit01 v 7 8 ltac:(lia) eq_refl) (conj (mpp_filter_ok _ _ A9) (conj A10 (conj A11
          (conj A12 (conj A13 (conj A14 (conj A15 (conj A16 (conj A17 (conj A18
          (conj (bit01 v 21 22 ltac:(lia) eq_refl) (bit01 v 17 18 ltac:(lia) eq_refl)))))))))))))))))))).
  Qed.

  Lemma hw_ok_pmpcfg0_set h v : @hw_ok width h -> @hw_ok width (csr_set h riscv.Spec.CSR.PMPCfg0 v).
  Proof.
    intros (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20).
    change (csr_set h riscv.Spec.CSR.PMPCfg0 v) with
      (mkHW h.(h_mscratch) h.(h_mtvec) h.(h_mepc) h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp)
            h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
            (pmp_legal v) h.(h_pmpaddr0) h.(h_pmpaddr1) h.(h_pmpaddr2) h.(h_pmpaddr3) h.(h_tw) h.(h_mprv)).
    assert (P: @u32 width (pmp_legal v)).
    { cbv [u32]. split; [exact (proj1 (pmp_legal_range v)) |].
      rewrite Hw; change (2 ^ 32) with 4294967296; exact (proj2 (pmp_legal_range v)). }
    exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A8 (conj A9 (conj A10 (conj A11
          (conj A12 (conj A13 (conj P (conj A15 (conj A16 (conj A17 (conj A18 (conj A19 A20))))))))))))))))))).
  Qed.

  Lemma hw_ok_csr_set h c v :
    @hw_ok width h -> 0 <= v < 2 ^ width -> ccls_of c = CFive -> @hw_ok width (csr_set h c v).
  Proof.
    intros Hok Hv Hc.
    pose proof Hok as Hok0.
    assert (Hl: 0 <= v < 2 ^ 32) by (rewrite Hw in Hv; exact Hv).
    destruct Hok as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17 & A18 & A19 & A20).
    destruct c; cbn in Hc; try discriminate Hc; cbn [csr_set].
    (* isa-conf2 lot C : choisir l'alternative d'après le but ; un [exact] essayé sur le cas de [mstatus] fait déplier
       [bitSlice v 17 18] par la conversion et sature la mémoire. *)
    all: lazymatch goal with
      | |- context [hs_mscratch] => exact (hw_ok_hs_mscratch h v Hok0 Hv)
      | |- context [hs_mepc] => exact (hw_ok_mepc (Hw := Hw) h v Hok0 Hl)
      | |- context [hs_mtvec] => exact (hw_ok_mtvec (Hw := Hw) h v Hok0 Hl)
      | |- context [hs_mprv] => exact (hw_ok_mstatus_set h v Hok0)
      | |- context [hs_pmpcfg0] => exact (hw_ok_pmpcfg0_set h v Hok0)
      | |- _ =>
        ( cbv [hw_ok hs_mtvec hs_mcause hs_mtval hs_mie hs_mpie hs_mpp hs_msie hs_mtie hs_meie hs_msip hs_pmpcfg0
               hs_pmpaddr0 hs_pmpaddr1 hs_pmpaddr2 hs_pmpaddr3 hs_tw hs_mprv u32] in *;
          cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie
               h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3 h_tw h_mprv] in *;
          repeat split;
          first
            [ assumption
            | (destruct A17; assumption)
            | (apply bit01; lia)
            | exact (mpp_filter_ok _ _ A9)
            | (apply Z.land_nonneg; right; lia)
            | exact (proj1 (pmp_legal_range v))
            | (rewrite Hw; change (2 ^ 32) with 4294967296; exact (proj2 (pmp_legal_range v)))
            | lia ] )
      end.
  Qed.

  (** ** Les registres et les CSR après [boot_head] *)
  Lemma getReg_x0 (regs: Registers) : getReg regs 0 = ZToReg 0.
  Proof. cbv [getReg]. reflexivity. Qed.

  Lemma add_ZToReg (a b: Z) : Utility.add (ZToReg a : word) (ZToReg b) = ZToReg (a + b).
  Proof. exact (eq_sym (Zmod.of_Z_add a b)). Qed.

  Lemma regToZ_ZToReg (z: Z) : 0 <= z < 2 ^ width -> regToZ_unsigned (ZToReg z : word) = z.
  Proof. intros H. exact (Zmod.unsigned_of_Z_small z H). Qed.

  (** isa-conf2 lot C : [MPRV] reste à 0 après l'écriture d'une CSR autre que [mstatus], ou de [mstatus] avec 0 (la
      seule écriture de [mstatus] du noyau est [csrw mstatus, x0] dans [boot.s]). *)
  Definition is_mst (c: CSR) : bool := match c with riscv.Spec.CSR.MStatus => true | _ => false end.

  Lemma csr_set_mprv0 h c v :
    h.(h_mprv) = 0 -> (is_mst c = false \/ v = 0) -> (csr_set h c v).(h_mprv) = 0.
  Proof.
    intros H0 Hc. destruct (is_mst c) eqn:E.
    - destruct c; try discriminate E. destruct Hc as [Hc | ->]; [discriminate Hc | reflexivity].
    - destruct c; try discriminate E; cbv [csr_set]; exact H0.
  Qed.

  (** Une instruction « uniformément simple » l'est quels que soient les registres et les CSR. *)
  Definition uni_ok (i: Instruction) : Prop :=
    match i with
    | IInstruction (Addi _ _ _) | IInstruction (Lui _ _) => True
    | CSRInstruction (Csrrw _ rs c12) => perm_trap Machine true c12 = false /\ ccls_of (lookupCSR c12) = CFive /\
                                         orb (negb (is_mst (lookupCSR c12))) (Z.eqb rs 0) = true
    | _ => False
    end.

  Lemma simple_all_uni L : (forall i, In i L -> uni_ok i) -> forall regs h, simple_all L regs h.
  Proof.
    assert (Hpos: 0 <= width) by (rewrite Hw; lia).
    induction L as [|i L IH]; intros Hu regs h; [exact I|].
    cbn [simple_all]. split.
    - pose proof (Hu i (or_introl eq_refl)) as Hi.
      destruct i as [ii | ? | ? | ? | ? | ? | ? | ? | ci | ?]; cbn [uni_ok] in Hi; try contradiction Hi.
      + destruct ii; try contradiction Hi; exact I.
      + destruct ci; try contradiction Hi.
        destruct Hi as (Hp & Hc & Hm). cbv [simple_ok]. refine (conj Hp (conj Hc _)).
        intros Hok. split; [exact (hw_ok_csr_set _ _ _ (proj1 Hok) (bits.unsigned_range _ Hpos) Hc) |].
        apply csr_set_mprv0; [exact (proj2 Hok) |].
        destruct (is_mst (lookupCSR _)) eqn:Em; [right | left; reflexivity].
        cbn [negb orb] in Hm. apply Z.eqb_eq in Hm. subst. rewrite getReg_x0.
        apply regToZ_ZToReg. split; [lia | rewrite Hw; reflexivity].
    - apply IH. intros j Hj. exact (Hu j (or_intror Hj)).
  Qed.

  (** ** [jalr] en mode M *)
  Lemma step_jalr m mc cs md z rd rs imm post :
    isXAddr4 m.(RiscvMachine.getPc) m.(RiscvMachine.getXAddrs) ->
    Memory.load_Z m.(RiscvMachine.getMem) m.(RiscvMachine.getPc) 4 = Some z ->
    decode RV32IM (Zmod.unsigned (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) = IInstruction (Jalr rd rs imm) ->
    Utility.remu (Utility.and (Utility.add (getReg m.(RiscvMachine.getRegs) rs) (ZToReg imm)) (Utility.lnot (ZToReg 1)))
                 (ZToReg 4) = ZToReg 0 ->
    pmp_fetchR cs md (regToZ_unsigned m.(RiscvMachine.getPc)) = true ->
    mcomp_sat_priv (run1 RV32IM : M unit) (sP m mc cs md) (fun _ => post) post ->
    exists m' mc', post (sP m' mc' cs md) /\
      m'.(RiscvMachine.getPc) = Utility.and (Utility.add (getReg m.(RiscvMachine.getRegs) rs) (ZToReg imm)) (Utility.lnot (ZToReg 1)) /\
      m'.(RiscvMachine.getNextPc) =
        Zmod.add (Utility.and (Utility.add (getReg m.(RiscvMachine.getRegs) rs) (ZToReg imm)) (Utility.lnot (ZToReg 1))) 4 /\
      m'.(RiscvMachine.getRegs) = setReg rd (Utility.add m.(RiscvMachine.getPc) (ZToReg 4)) m.(RiscvMachine.getRegs) /\
      m'.(RiscvMachine.getMem) = m.(RiscvMachine.getMem) /\ m'.(RiscvMachine.getXAddrs) = m.(RiscvMachine.getXAddrs) /\
      m'.(RiscvMachine.getLog) = m.(RiscvMachine.getLog).
  Proof.
    intros Hx Hl Hd Hal Hf H.
    destruct m as [regs pc npc mem xaddrs log trace].
    pose proof (run1_prefix RV32IM (RiscvMachine.mkRiscvMachine regs pc npc mem xaddrs log trace) mc cs md z _ _ _ Hx Hl Hd Hf H) as H1.
    unfold tail_of in H1.
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I] in H1.
    repeat first
      [ rewrite sat_bind in H1 | rewrite sat_ret in H1 | rewrite sat_getRegister in H1 | rewrite sat_getPC in H1
      | rewrite sat_leakEvent in H1 | rewrite sat_setRegister in H1 | rewrite sat_setPC in H1
      | rewrite sat_endCycleNormal in H1 | progress cbn beta in H1 ].
    cbv [Execute.execute ExecuteI.execute] in H1.
    repeat first
      [ rewrite sat_bind in H1 | rewrite sat_ret in H1 | rewrite sat_getRegister in H1 | rewrite sat_getPC in H1
      | rewrite sat_leakEvent in H1 | rewrite sat_setRegister in H1 | rewrite sat_setPC in H1
      | rewrite sat_endCycleNormal in H1 | progress cbn beta in H1 ].
    cbn [RiscvMachine.getPc RiscvMachine.getRegs RiscvMachine.withLeakageEvent] in H1, Hal.
    rewrite Hal in H1.
    match type of H1 with context [if ?c then _ else _] => replace c with false in H1 by (symmetry; exact (negb_reg_eqb_refl _)) end.
    cbn iota in H1.
    repeat first
      [ rewrite sat_bind in H1 | rewrite sat_ret in H1 | rewrite sat_getRegister in H1 | rewrite sat_getPC in H1
      | rewrite sat_leakEvent in H1 | rewrite sat_setRegister in H1 | rewrite sat_setPC in H1
      | rewrite sat_endCycleNormal in H1 | progress cbn beta in H1 ].
    eexists _, _. split; [exact H1|]. cbn. repeat split; reflexivity.
  Qed.

End KernelSimple2.

Section KernelSimple3.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Lemma TripE_jalr pc regs mem xa lg h rd rs imm :
    fetchable pc mem xa (IInstruction (Jalr rd rs imm)) ->
    Utility.remu (Utility.and (Utility.add (getReg regs rs) (ZToReg imm)) (Utility.lnot (ZToReg 1))) (ZToReg 4) = ZToReg 0 ->
    TripE 1 (St pc regs mem xa lg h)
           (St (Utility.and (Utility.add (getReg regs rs) (ZToReg imm)) (Utility.lnot (ZToReg 1)))
               (setReg rd (Utility.add pc (ZToReg 4)) regs) mem xa lg h).
  Proof.
    intros (Hx & Hl & Hv) Hal k s post (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa & Hlg) H.
    cbn [Nat.add runs] in H.
    destruct m as [r0 p0 n0 m0 x0 l0 t0]; cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp, Hr, Hm, Hxa, Hlg; subst.
    destruct (step_jalr (RiscvMachine.mkRiscvMachine regs pc (Zmod.add pc 4) mem xa lg t0) mc (of_hw h) Machine _ rd rs imm _
                Hx Hl (decode_fetched _ _ Hv eq_refl) Hal eq_refl (runs_to_sat _ _ _ H))
      as (m' & mc' & H' & E1 & E2 & E3 & E4 & E5 & E6).
    eexists. split; [|exact H'].
    split; [exact Hok|]. exists m', mc'. split; [reflexivity|].
    cbn [RiscvMachine.getRegs RiscvMachine.getPc RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in E3, E4, E5, E6.
    exact (conj E1 (conj E2 (conj E3 (conj E4 (conj E5 E6))))).
  Qed.

  Lemma Trip_jalr pc regs mem xa lg h rd rs imm :
    fetchable pc mem xa (IInstruction (Jalr rd rs imm)) ->
    Utility.remu (Utility.and (Utility.add (getReg regs rs) (ZToReg imm)) (Utility.lnot (ZToReg 1))) (ZToReg 4) = ZToReg 0 ->
    Trip 1 (St pc regs mem xa lg h)
           (St (Utility.and (Utility.add (getReg regs rs) (ZToReg imm)) (Utility.lnot (ZToReg 1)))
               (setReg rd (Utility.add pc (ZToReg 4)) regs) mem xa lg h).
  Proof.
    intros. apply Trip_of_E; [eapply TripE_jalr; eassumption | intros s Hs; exact (St_mode _ _ _ _ _ _ _ Hs)].
  Qed.
End KernelSimple3.

(** ** Les routines de réglage PMP *)
Definition snip_head0 : list Instruction :=
  [ IInstruction (Lui 5 0x1000); IInstruction (Addi 5 5 (-2048)); CSRInstruction (Csrrw 0 5 0x3b0);
    IInstruction (Lui 5 0x1000); IInstruction (Addi 5 5 (-1024)); CSRInstruction (Csrrw 0 5 0x3b1);
    IInstruction (Lui 5 0x1000); CSRInstruction (Csrrw 0 5 0x3b2);
    IInstruction (Lui 5 0x2000); IInstruction (Addi 5 5 (-2048)); CSRInstruction (Csrrw 0 5 0x3b3);
    IInstruction (Lui 5 0xB001000); IInstruction (Addi 5 5 (-768)); CSRInstruction (Csrrw 0 5 0x3a0) ].

Definition snip_head1 : list Instruction :=
  [ IInstruction (Lui 5 0x1000); IInstruction (Addi 5 5 (-1024)); CSRInstruction (Csrrw 0 5 0x3b0);
    IInstruction (Lui 5 0x1000); CSRInstruction (Csrrw 0 5 0x3b1);
    IInstruction (Lui 5 0x2000); IInstruction (Addi 5 5 (-2048)); CSRInstruction (Csrrw 0 5 0x3b2);
    IInstruction (Lui 5 0x4005000); IInstruction (Addi 5 5 (-1024)); CSRInstruction (Csrrw 0 5 0x3b3);
    IInstruction (Lui 5 0xB001000); IInstruction (Addi 5 5 (-760)); CSRInstruction (Csrrw 0 5 0x3a0) ].

(** Processus 2 : [pmpaddr0 = 0x700], [pmpaddr1..3 = 0x780] (code R+X [0x1C00, 0x1E00)), [pmpcfg0 = cfgP2] ; trois écritures
    répétées de [pmpaddr3] complètent la routine à 14 instructions, comme les deux autres. *)
Definition snip_head2 : list Instruction :=
  [ IInstruction (Lui 5 0); IInstruction (Addi 5 5 1792); CSRInstruction (Csrrw 0 5 0x3b0);
    IInstruction (Lui 5 0); IInstruction (Addi 5 5 1920); CSRInstruction (Csrrw 0 5 0x3b1);
    CSRInstruction (Csrrw 0 5 0x3b2); CSRInstruction (Csrrw 0 5 0x3b3);
    CSRInstruction (Csrrw 0 5 0x3b3); CSRInstruction (Csrrw 0 5 0x3b3); CSRInstruction (Csrrw 0 5 0x3b3);
    IInstruction (Lui 5 0x1000); IInstruction (Addi 5 5 (-768)); CSRInstruction (Csrrw 0 5 0x3a0) ].

Definition snip_head (c: Z) : list Instruction :=
  if Z.eqb c cfgP0 then snip_head0 else if Z.eqb c cfgP2 then snip_head2 else snip_head1.

Lemma snip_head_0 : snip_head cfgP0 = snip_head0. Proof. reflexivity. Qed.
Lemma snip_head_1 : snip_head cfgP1 = snip_head1. Proof. reflexivity. Qed.
Lemma snip_head_2 : snip_head cfgP2 = snip_head2. Proof. reflexivity. Qed.
Definition snip_prog (c: Z) : list Instruction := snip_head c ++ [IInstruction (Jalr 0 1 0)].

(** Adresse de la routine du processus [c] (mot 0 de son contexte), et configuration désignée par une adresse. *)
Definition snip_addr (c: Z) : Z := if Z.eqb c cfgP0 then 0x60 else if Z.eqb c cfgP2 then 0x7C0 else 0x9C.
Definition cfg_of_snip (a: Z) : Z := if Z.eqb a 0x60 then cfgP0 else if Z.eqb a 0x7C0 then cfgP2 else cfgP1.

Lemma snip_addr_cfg c : c = cfgP0 \/ c = cfgP1 \/ c = cfgP2 -> cfg_of_snip (snip_addr c) = c.
Proof. intros [-> | [-> | ->]]; reflexivity. Qed.

(** Les CSR après la routine du processus [c]. *)
Definition hs_pmp (h: HW) (c: Z) : HW :=
  hs_pmpcfg0 (hs_pmpaddr3 (hs_pmpaddr2 (hs_pmpaddr1 (hs_pmpaddr0 h (adr0 c)) (adr1 c)) (adr2 c)) (adr3 c)) c.

Lemma land_m2 v : 0 <= v -> Z.land v (-2) = 2 * (v / 2).
Proof.
  intros H. change (-2) with (Z.lnot (Z.ones 1)). rewrite <-Z.ldiff_land.
  rewrite Z.ldiff_ones_r by lia.
  rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. lia.
Qed.

Section KernelSnip.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  (** Un retour par [jalr x0, 0(ra)] vers une adresse alignée. *)
  Lemma jalr_target_aligned (x: word) : Zmod.unsigned x mod 4 = 0 ->
    Utility.and (Utility.add x (ZToReg 0)) (Utility.lnot (ZToReg 1)) = x /\ Utility.remu x (ZToReg 4) = ZToReg 0.
  Proof.
    intros H. subst width.
    cbv [Utility.and Utility.add Utility.lnot Utility.remu ZToReg MkMachineWidth.MachineWidth_XLEN].
    split; apply Zmod.unsigned_inj.
    - rewrite Zmod.unsigned_and, Zmod.unsigned_add.
      lazymatch goal with |- context [Z.land _ (Zmod.unsigned ?t)] =>
        replace (Zmod.unsigned t) with (Z.land 4294967295 (-2)) by (vm_compute; reflexivity) end.
      replace (Zmod.unsigned (Zmod.of_Z (2 ^ 32) 0)) with 0 by reflexivity.
      pose proof (Zmod.unsigned_range x) as R.
      remember (Zmod.unsigned x) as ux eqn:Eux. clear Eux.
      change (2 ^ 32) with 4294967296 in *.
      rewrite Z.add_0_r, (Z.mod_small ux) by lia.
      rewrite Z.land_assoc.
      replace (Z.land ux 4294967295) with ux
        by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; symmetry; apply Z.mod_small; lia).
      rewrite land_m2 by lia. Z.div_mod_to_equations. lia.
    - rewrite Zmod.unsigned_umod.
      replace (Zmod.unsigned (Zmod.of_Z (2 ^ 32) 0)) with 0 by reflexivity.
      match goal with |- context [Zmod.unsigned ?f] => assert_fails (constr_eq f x); replace (Zmod.unsigned f) with 4 by reflexivity end.
      exact H.
  Qed.

  Lemma snip_len c : (c = cfgP0 \/ c = cfgP1 \/ c = cfgP2) -> length (snip_head c) = 14%nat.
  Proof. intros [-> | [-> | ->]]; reflexivity. Qed.

  Lemma snip_simple c regs h : simple_all (snip_head c) regs h.
  Proof.
    apply (simple_all_uni (Hw := Hw)). intros i Hi. unfold snip_head in Hi.
    destruct (Z.eqb c cfgP0); [|destruct (Z.eqb c cfgP2)]; cbv [snip_head0 snip_head1 snip_head2] in Hi; cbn in Hi;
      repeat (destruct Hi as [<-|Hi]; [vm_compute; first [exact I | (split; [reflexivity | split; reflexivity])] | ]); try contradiction Hi.
  Qed.

  Lemma snip_hw c regs h : (c = cfgP0 \/ c = cfgP1 \/ c = cfgP2) -> snd (exec_list (snip_head c) regs h) = hs_pmp h c.
  Proof.
    assert (Hp: 2 ^ width = 4294967296) by (rewrite Hw; reflexivity).
    intros [-> | [-> | ->]];
      [ rewrite snip_head_0; unfold snip_head0 | rewrite snip_head_1; unfold snip_head1 | rewrite snip_head_2; unfold snip_head2 ];
      cbv [exec_list exec1 fst snd negb Z.eqb];
      repeat first
        [ rewrite getReg_setReg_same by lia
        | rewrite getReg_x0
        | rewrite add_ZToReg
        | rewrite regToZ_ZToReg by (rewrite Hp; lia) ];
      cbv; reflexivity.
  Qed.

  Lemma snip_regs c regs h r : (c = cfgP0 \/ c = cfgP1 \/ c = cfgP2) -> r <> 5 ->
    getReg (fst (exec_list (snip_head c) regs h)) r = getReg regs r.
  Proof.
    intros Hc Hr. destruct Hc as [-> | [-> | ->]];
      [ rewrite snip_head_0; unfold snip_head0 | rewrite snip_head_1; unfold snip_head1 | rewrite snip_head_2; unfold snip_head2 ];
      cbv [exec_list exec1 fst snd negb Z.eqb];
      repeat rewrite getReg_setReg_diff by lia; reflexivity.
  Qed.

  (** Le code des trois routines est en mémoire et exécutable ; le mot 0 d'un contexte désigne l'une d'elles. *)
  Definition Snips (mem: Mem) (xa: XAddrs) : Prop :=
    CodeAt mem (ZToReg 0x60) (snip_prog cfgP0) /\ XAt xa (ZToReg 0x60) 15 /\
    CodeAt mem (ZToReg 0x9C) (snip_prog cfgP1) /\ XAt xa (ZToReg 0x9C) 15 /\
    CodeAt mem (ZToReg 0x7C0) (snip_prog cfgP2) /\ XAt xa (ZToReg 0x7C0) 15.

  Definition SnipZ (z: Z) : Prop := z = 0x60 \/ z = 0x9C \/ z = 0x7C0.

  Lemma snip_of_z mem xa z : Snips mem xa -> SnipZ z ->
    CodeAt mem (ZToReg z) (snip_prog (cfg_of_snip z)) /\ XAt xa (ZToReg z) 15 /\
    (cfg_of_snip z = cfgP0 \/ cfg_of_snip z = cfgP1 \/ cfg_of_snip z = cfgP2).
  Proof.
    intros (A & B & C & D & E & F) [-> | [-> | ->]].
    - exact (conj A (conj B (or_introl eq_refl))).
    - exact (conj C (conj D (or_intror (or_introl eq_refl)))).
    - exact (conj E (conj F (or_intror (or_intror eq_refl)))).
  Qed.

  Lemma unsigned_ZToReg_w (z: Z) : 0 <= z < 2 ^ 32 -> Zmod.unsigned (ZToReg z : word) = z.
  Proof. subst width. intros H. exact (Zmod.unsigned_of_Z_small z H). Qed.

  Lemma adv_aligned n : forall (pc: word), Zmod.unsigned pc mod 4 = 0 -> Zmod.unsigned (adv pc n) mod 4 = 0.
  Proof.
    induction n as [|n IH]; intros pc H; [exact H|]. cbn [adv]. apply IH.
    subst width. rewrite Zmod.unsigned_add. change (Zmod.unsigned (4 : bits 32)) with 4.
    pose proof (Zmod.unsigned_range pc) as R. remember (Zmod.unsigned pc) as u eqn:Eu. clear Eu.
    change (2 ^ 32) with 4294967296 in *. Z.div_mod_to_equations. lia.
  Qed.

  (** La routine du processus [c] : 15 pas, retour à [ra] avec les registres PMP de [c]. *)
  Lemma Trip_snip c pc0 regs mem xa lg h :
    (c = cfgP0 \/ c = cfgP1 \/ c = cfgP2) -> CodeAt mem pc0 (snip_prog c) -> XAt xa pc0 15 ->
    Zmod.unsigned (getReg regs 1) mod 4 = 0 ->
    Trip 15 (St pc0 regs mem xa lg h) (St (getReg regs 1) (fst (exec_list (snip_head c) regs h)) mem xa lg (hs_pmp h c)).
  Proof.
    intros Hc HC HX Hal.
    unfold snip_prog in HC. apply CodeAt_app in HC as [HC1 HC2].
    pose proof (snip_len c Hc) as Hlen.
    replace 15%nat with (length (snip_head c) + 1)%nat in HX |- * by (rewrite Hlen; reflexivity).
    apply XAt_add in HX as [HX1 HX2].
    pose proof (Trip_simple (Hw := Hw) (snip_head c) pc0 regs mem xa lg h HC1 HX1 (snip_simple c regs h)) as T1.
    rewrite (snip_hw c regs h Hc) in T1.
    cbn [CodeAt XAt] in HC2, HX2. destruct HC2 as (Hl & Hv & _). destruct HX2 as (Hx & _).
    set (regs1 := fst (exec_list (snip_head c) regs h)) in *.
    assert (Hr1: getReg regs1 1 = getReg regs 1) by (apply snip_regs; [exact Hc | lia]).
    destruct (jalr_target_aligned (getReg regs 1) Hal) as [Et Ea].
    pose proof (Trip_jalr (Hw := Hw) (adv pc0 (length (snip_head c))) regs1 mem xa lg (hs_pmp h c) 0 1 0
                  (conj Hx (conj Hl Hv))) as T2.
    rewrite Hr1, Et in T2. specialize (T2 Ea).
    lazymatch type of T2 with Trip _ _ (St _ (setReg 0 ?v regs1) _ _ lg _) =>
      replace (setReg 0 v regs1) with regs1 in T2 by reflexivity end.
    exact (Trip_seq _ _ _ _ _ T1 T2).
  Qed.
End KernelSnip.

(** ** Les mêmes pas dans la forme introduction ([RT], [KernelMT]) *)
Section KernelSnipRT.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  (* Les tactiques de [KernelMT.v] sont locales à sa section : on les recopie. *)
  Ltac mloop :=
    repeat first
      [ rewrite sat_bind | rewrite sat_ret | rewrite sat_getRegister | rewrite sat_getPC | rewrite sat_leakEvent
      | rewrite sat_setRegister | rewrite sat_setPC | rewrite sat_endCycleNormal | (progress cbn beta) ].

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

  (** [lui] *)
  Lemma MT_lui pc regs mem xa lg h rd imm P :
    fetchable pc mem xa (IInstruction (Lui rd imm)) ->
    RTs (St (Zmod.add pc 4) (setReg rd (ZToReg imm) regs) mem xa lg h) P ->
    RTs (St pc regs mem xa lg h) P.
  Proof.
    intros Hf Hnext.
    refine (MT_tail pc regs mem xa lg h _ P _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. mdestr m Hpc Hnp Hr Hm Hx.
    mprep. mfin2.
  Qed.

  (** [jalr] *)
  Lemma MT_jalr pc regs mem xa lg h rd rs imm P :
    fetchable pc mem xa (IInstruction (Jalr rd rs imm)) ->
    Utility.remu (Utility.and (Utility.add (getReg regs rs) (ZToReg imm)) (Utility.lnot (ZToReg 1))) (ZToReg 4) = ZToReg 0 ->
    RTs (St (Utility.and (Utility.add (getReg regs rs) (ZToReg imm)) (Utility.lnot (ZToReg 1)))
            (setReg rd (Utility.add pc (ZToReg 4)) regs) mem xa lg h) P ->
    RTs (St pc regs mem xa lg h) P.
  Proof.
    intros Hf Hal Hnext.
    refine (MT_tail _ _ _ _ _ _ _ _ _ Hf _ Hnext).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. mdestr m Hpc Hnp Hr Hm Hx.
    mprep.
    rewrite Hal.
    match goal with |- context [if ?c then _ else _] => replace c with false by (symmetry; exact (negb_reg_eqb_refl _)) end.
    cbn iota. mloop.
    mfin2.
  Qed.

  (** Une suite d'instructions simples ([addi], [lui], [csrrw] de classe « cinq ») : pendant de [Trip_simple]. *)
  Lemma MT_simple L : forall pc regs mem xa lg h P,
    CodeAt mem pc L -> XAt xa pc (length L) -> simple_all L regs h ->
    RTs (St (adv pc (length L)) (fst (exec_list L regs h)) mem xa lg (snd (exec_list L regs h))) P ->
    RTs (St pc regs mem xa lg h) P.
  Proof.
    induction L as [|i L IH]; intros pc regs mem xa lg h P HC HX HS Hnext.
    - exact Hnext.
    - cbn [CodeAt] in HC. destruct HC as (Hl & Hv & HC').
      cbn [XAt length] in HX. destruct HX as (Hx & HX').
      cbn [simple_all] in HS. destruct HS as (Hok & HS').
      assert (Hf: fetchable pc mem xa i) by exact (conj Hx (conj Hl Hv)).
      cbn [length adv exec_list] in Hnext.
      pose proof (IH (Zmod.add pc 4) (fst (exec1 i regs h)) mem xa lg (snd (exec1 i regs h)) P HC' HX' HS' Hnext) as Hrest.
      destruct i as [ii | ? | ? | ? | ? | ? | ? | ? | ci | ?]; cbn [simple_ok] in Hok; try contradiction Hok.
      + destruct ii; try contradiction Hok.
        * exact (MT_addi _ _ _ _ _ _ _ _ _ P Hf Hrest).
        * exact (MT_lui _ _ _ _ _ _ _ _ P Hf Hrest).
      + destruct ci; try contradiction Hok.
        destruct Hok as (Hp & Hc & Hh).
        exact (MT_csrrw (Hw := Hw) _ _ _ _ _ _ _ _ _ P Hf Hp Hc Hh Hrest).
  Qed.

  (** La routine du processus [c], forme introduction. *)
  Lemma MT_snip c pc0 regs mem xa lg h P :
    (c = cfgP0 \/ c = cfgP1 \/ c = cfgP2) -> CodeAt mem pc0 (snip_prog c) -> XAt xa pc0 15 ->
    Zmod.unsigned (getReg regs 1) mod 4 = 0 ->
    RTs (St (getReg regs 1) (fst (exec_list (snip_head c) regs h)) mem xa lg (hs_pmp h c)) P ->
    RTs (St pc0 regs mem xa lg h) P.
  Proof.
    intros Hc HC HX Hal Hnext.
    unfold snip_prog in HC. apply CodeAt_app in HC as [HC1 HC2].
    pose proof (snip_len c Hc) as Hlen.
    replace 15%nat with (length (snip_head c) + 1)%nat in HX by (rewrite Hlen; reflexivity).
    apply XAt_add in HX as [HX1 HX2].
    apply (MT_simple (snip_head c) pc0 regs mem xa lg h P HC1 HX1 (snip_simple (Hw := Hw) c regs h)).
    rewrite (snip_hw (Hw := Hw) c regs h Hc).
    cbn [CodeAt XAt] in HC2, HX2. destruct HC2 as (Hl & Hv & _). destruct HX2 as (Hx & _).
    set (regs1 := fst (exec_list (snip_head c) regs h)) in *.
    assert (Hr1: getReg regs1 1 = getReg regs 1) by (apply (snip_regs (Hw := Hw)); [exact Hc | lia]).
    destruct (jalr_target_aligned (Hw := Hw) (getReg regs 1) Hal) as [Et Ea].
    refine (MT_jalr (adv pc0 (length (snip_head c))) regs1 mem xa lg (hs_pmp h c) 0 1 0 P (conj Hx (conj Hl Hv)) _ _);
      rewrite Hr1, Et; [exact Ea |].
    exact Hnext.
  Qed.
End KernelSnipRT.

Lemma cfg_of_snip_ok z : SnipZ z -> cfg_of_snip z = cfgP0 \/ cfg_of_snip z = cfgP1 \/ cfg_of_snip z = cfgP2.
Proof. intros [-> | [-> | ->]]; [left | right; left | right; right]; reflexivity. Qed.

(** Les champs que la routine ne touche pas. *)
Lemma h_mpp_hs_pmp h c : h_mpp (hs_pmp h c) = h_mpp h. Proof. reflexivity. Qed.
Lemma h_mtvec_hs_pmp h c : h_mtvec (hs_pmp h c) = h_mtvec h. Proof. reflexivity. Qed.
Lemma h_mscratch_hs_pmp h c : h_mscratch (hs_pmp h c) = h_mscratch h. Proof. reflexivity. Qed.
Lemma h_mepc_hs_pmp h c : h_mepc (hs_pmp h c) = h_mepc h. Proof. reflexivity. Qed.

(** Une adresse de routine est déterminée par la configuration qu'elle désigne. *)
Lemma snip_of_cfg0 w : SnipZ w -> cfg_of_snip w = cfgP0 -> w = 0x60.
Proof. intros [-> | [-> | ->]] H; [reflexivity | vm_compute in H; discriminate H | vm_compute in H; discriminate H]. Qed.
Lemma snip_of_cfg1 w : SnipZ w -> cfg_of_snip w = cfgP1 -> w = 0x9C.
Proof. intros [-> | [-> | ->]] H; [vm_compute in H; discriminate H | reflexivity | vm_compute in H; discriminate H]. Qed.
Lemma snip_of_cfg2 w : SnipZ w -> cfg_of_snip w = cfgP2 -> w = 0x7C0.
Proof. intros [-> | [-> | ->]] H; [vm_compute in H; discriminate H | vm_compute in H; discriminate H | reflexivity]. Qed.
