(** * J6 : preuve de [sw/boot/boot.s] (initialisation en mode M).

    Le programme d'initialisation (23 instructions : [addi], [lui], [csrrw]) installe le vecteur de
    trap, [mscratch], le point d'entrée [mepc], la configuration de la PMP et un [mstatus] qui fait
    retomber [mret] en mode utilisateur, puis exécute [mret].

    - [Trip_simple] : une suite d'instructions « simples » ([addi], [lui], [csrrw] sur un CSR de classe
      [CFive] autorisé en mode M) s'exécute comme le calcule [exec_list] ;
    - [boot_correct] (dans la suite du fichier) : l'état après [mret] est en mode U, au pc 0x2000, avec les CSR
      voulus. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import coqutil.Z.bitblast.
Require Import coqutil.Z.Lia.
Require Import riscv.Utility.Utility.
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
Require Import processor.KernelExit.
Require Import processor.KernelProt processor.KernelPmpProc.
Import ListNotations.

Local Open Scope Z_scope.

Ltac exact_m H := match type of H with runs _ _ (mkMPrivMachine (mkMetricRiscvMachine ?mm _) _ _) _ => exact mm end.

Lemma land_mask_lt (v: Z) : 0 <= v -> Z.land v 252645135 < 4294967296.
Proof.
  intros Hv. destruct (Z.eq_dec (Z.land v 252645135) 0) as [E|N]; [rewrite E; lia|].
  assert (Hn: 0 <= Z.land v 252645135) by (apply Z.land_nonneg; left; exact Hv).
  assert (Hp: 0 < Z.land v 252645135) by lia.
  pose proof (Z.log2_land v 252645135 Hv ltac:(lia)) as L.
  assert (Hm: Z.log2 252645135 = 27) by (vm_compute; reflexivity).
  pose proof (Z.le_min_r (Z.log2 v) (Z.log2 252645135)) as L2.
  assert (Hlt: Z.log2 (Z.land v 252645135) < 32) by lia.
  pose proof (proj2 (Z.log2_lt_pow2 _ 32 Hp) Hlt) as R. change (2 ^ 32) with 4294967296 in R. exact R.
Qed.

(** * Le programme [sw/boot/boot.s], instruction par instruction

    [li t0, v] se développe en [addi] ou [lui] (+ [addi]) ; [csrw c, t0] est [csrrw x0, c, t0].
    [boot_words] doit être la sortie de l'assembleur : [scripts/check-boot.sh] réassemble [boot.s] et
    compare mot à mot ; [boot_encodes] montre que [encode] redonne exactement ces mots. *)
Definition boot_head : list Instruction :=
  [ IInstruction (Addi 5 0 0x100);
    CSRInstruction (Csrrw 0 5 0x305);
    IInstruction (Lui 5 0x1000); IInstruction (Addi 5 5 (-1984));
    CSRInstruction (Csrrw 0 5 0x340);
    IInstruction (Lui 5 0x2000);
    CSRInstruction (Csrrw 0 5 0x341);
    IInstruction (Lui 5 0x1000); IInstruction (Addi 5 5 (-2048));
    CSRInstruction (Csrrw 0 5 0x3b0);
    IInstruction (Lui 5 0x1000);
    CSRInstruction (Csrrw 0 5 0x3b1);
    IInstruction (Lui 5 0x2000); IInstruction (Addi 5 5 (-2048));
    CSRInstruction (Csrrw 0 5 0x3b2);
    IInstruction (Lui 5 0x4005000); IInstruction (Addi 5 5 (-1024));
    CSRInstruction (Csrrw 0 5 0x3b3);
    IInstruction (Lui 5 0x80b1000); IInstruction (Addi 5 5 (-760));
    CSRInstruction (Csrrw 0 5 0x3a0);
    CSRInstruction (Csrrw 0 0 0x300) ].

Definition boot_prog : list Instruction := boot_head ++ [CSRInstruction Mret].

Definition boot_words : list Z :=
  [0x10000293;
   0x30529073;
   0x000012b7;
   0x84028293;
   0x34029073;
   0x000022b7;
   0x34129073;
   0x000012b7;
   0x80028293;
   0x3b029073;
   0x000012b7;
   0x3b129073;
   0x000022b7;
   0x80028293;
   0x3b229073;
   0x040052b7;
   0xc0028293;
   0x3b329073;
   0x080b12b7;
   0xd0828293;
   0x3a029073;
   0x30001073;
   0x30200073].

Lemma boot_encodes : map encode boot_prog = boot_words.
Proof. vm_compute. reflexivity. Qed.

Section KernelBoot.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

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

End KernelBoot.

Section KernelBoot2.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  Lemma TripE_addi pc regs mem xa h rd rs imm :
    fetchable pc mem xa (IInstruction (Addi rd rs imm)) ->
    TripE 1 (St pc regs mem xa h)
           (St (Zmod.add pc 4) (setReg rd (Utility.add (getReg regs rs) (ZToReg imm)) regs) mem xa h).
  Proof.
    intros (Hx & Hl & Hv) k s post (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa) H.
    cbn [Nat.add] in H.
    destruct m as [r0 p0 n0 m0 x0 l0 t0]; cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs] in Hpc, Hnp, Hr, Hm, Hxa; subst.
    destruct (runs_addi k ltac:(exact_m H) mc (of_hw h) Machine _ rd rs imm post Hx Hl
               (decode_fetched _ _ Hv eq_refl) eq_refl H) as (le & H').
    eexists. split; [|exact H'].
    split; [exact Hok|]. eexists _, _. split; [reflexivity|].
    cbn. repeat split; reflexivity.
  Qed.

  Lemma TripE_lui pc regs mem xa h rd imm :
    fetchable pc mem xa (IInstruction (Lui rd imm)) ->
    TripE 1 (St pc regs mem xa h)
           (St (Zmod.add pc 4) (setReg rd (ZToReg imm) regs) mem xa h).
  Proof.
    intros (Hx & Hl & Hv) k s post (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa) H.
    cbn [Nat.add] in H.
    destruct m as [r0 p0 n0 m0 x0 l0 t0]; cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs] in Hpc, Hnp, Hr, Hm, Hxa; subst.
    destruct (runs_lui k ltac:(exact_m H) mc (of_hw h) Machine _ rd imm post Hx Hl
               (decode_fetched _ _ Hv eq_refl) eq_refl H) as (le & H').
    eexists. split; [|exact H'].
    split; [exact Hok|]. eexists _, _. split; [reflexivity|].
    cbn. repeat split; reflexivity.
  Qed.

  Lemma Trip_addi pc regs mem xa h rd rs imm :
    fetchable pc mem xa (IInstruction (Addi rd rs imm)) ->
    Trip 1 (St pc regs mem xa h)
           (St (Zmod.add pc 4) (setReg rd (Utility.add (getReg regs rs) (ZToReg imm)) regs) mem xa h).
  Proof.
    intros. apply Trip_of_E; [eapply TripE_addi; eassumption | intros s Hs; exact (St_mode _ _ _ _ _ _ Hs)].
  Qed.

  Lemma Trip_lui pc regs mem xa h rd imm :
    fetchable pc mem xa (IInstruction (Lui rd imm)) ->
    Trip 1 (St pc regs mem xa h) (St (Zmod.add pc 4) (setReg rd (ZToReg imm) regs) mem xa h).
  Proof.
    intros. apply Trip_of_E; [eapply TripE_lui; eassumption | intros s Hs; exact (St_mode _ _ _ _ _ _ Hs)].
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
        (@hw_ok width h -> @hw_ok width (csr_set h (lookupCSR c12) (regToZ_unsigned (getReg regs rs))))
    | _ => False
    end.

  Fixpoint simple_all (L: list Instruction) (regs: Registers) (h: HW) : Prop :=
    match L with
    | nil => True
    | i :: L' => simple_ok i regs h /\ simple_all L' (fst (exec1 i regs h)) (snd (exec1 i regs h))
    end.

  Lemma Trip_simple L : forall pc regs mem xa h,
    CodeAt mem pc L -> XAt xa pc (length L) -> simple_all L regs h ->
    Trip (length L) (St pc regs mem xa h)
         (St (adv pc (length L)) (fst (exec_list L regs h)) mem xa (snd (exec_list L regs h))).
  Proof.
    induction L as [|i L IH]; intros pc regs mem xa h HC HX HS.
    - intros s Post HPost HP HR. exists s. split; [exact HP | exact HR].
    - cbn [CodeAt] in HC. destruct HC as (Hl & Hv & HC').
      cbn [XAt length] in HX. destruct HX as (Hx & HX').
      cbn [simple_all] in HS. destruct HS as (Hok & HS').
      assert (Hf: fetchable pc mem xa i) by exact (conj Hx (conj Hl Hv)).
      assert (T1: Trip 1 (St pc regs mem xa h)
                    (St (Zmod.add pc 4) (fst (exec1 i regs h)) mem xa (snd (exec1 i regs h)))).
      { destruct i as [ii | ? | ? | ? | ? | ? | ? | ? | ci | ?]; cbn [simple_ok] in Hok; try contradiction Hok.
        - destruct ii; try contradiction Hok.
          + exact (Trip_addi _ _ _ _ _ _ _ _ Hf).
          + exact (Trip_lui _ _ _ _ _ _ _ Hf).
        - destruct ci; try contradiction Hok.
          destruct Hok as (Hp & Hc & Hh).
          exact (Trip_csrrw (Hw := Hw) _ _ _ _ _ _ _ _ Hp Hc Hh Hf). }
      exact (Trip_seq _ _ _ _ _ T1 (IH (Zmod.add pc 4) _ mem xa _ HC' HX' HS')).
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

  Lemma hw_ok_csr_set h c v :
    @hw_ok width h -> 0 <= v < 2 ^ width -> ccls_of c = CFive -> @hw_ok width (csr_set h c v).
  Proof.
    intros Hok Hv Hc.
    pose proof Hok as Hok0.
    assert (Hl: 0 <= v < 2 ^ 32) by (rewrite Hw in Hv; exact Hv).
    destruct Hok as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10 & A11 & A12 & A13 & A14 & A15 & A16 & A17).
    destruct c; cbn in Hc; try discriminate Hc; cbn [csr_set].
    all: first
      [ exact (hw_ok_hs_mscratch h v Hok0 Hv)
      | exact (hw_ok_mepc (Hw := Hw) h v Hok0 Hl)
      | ( cbv [hw_ok hs_mtvec hs_mcause hs_mtval hs_mie hs_mpie hs_mpp hs_msie hs_mtie hs_meie hs_msip hs_pmpcfg0
               hs_pmpaddr0 hs_pmpaddr1 hs_pmpaddr2 hs_pmpaddr3 u32] in *;
          cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp h_mtie h_msie
               h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3] in *;
          repeat split;
          first
            [ assumption
            | (destruct A17; assumption)
            | (apply bit01; lia)
            | exact (mpp_filter_ok _ _ A9)
            | (apply Z.land_nonneg; right; lia)
            | (rewrite Hw; change (2 ^ 32) with 4294967296; exact (land_mask_lt v ltac:(lia)))
            | lia ] ) ].
  Qed.

  (** ** Les registres et les CSR après [boot_head] *)
  Lemma getReg_x0 (regs: Registers) : getReg regs 0 = ZToReg 0.
  Proof. cbv [getReg]. reflexivity. Qed.

  Lemma add_ZToReg (a b: Z) : Utility.add (ZToReg a : word) (ZToReg b) = ZToReg (a + b).
  Proof. exact (eq_sym (Zmod.of_Z_add a b)). Qed.

  Lemma regToZ_ZToReg (z: Z) : 0 <= z < 2 ^ width -> regToZ_unsigned (ZToReg z : word) = z.
  Proof. intros H. exact (Zmod.unsigned_of_Z_small z H). Qed.

  (** Les CSR après l'initialisation : [mscratch = 0x840], [mtvec = 0x100], [mepc = 0x2000],
      [mstatus = 0] (MIE = MPIE = 0, MPP = U), la PMP de [boot.s] ; [mcause], [mtval] et les bits
      de [mie]/[mip] gardent leur valeur de reset. *)
  Definition hboot (h: HW) : HW :=
    mkHW 0x840 0x100 0x2000 h.(h_mcause) h.(h_mtval) 0 0 0 h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
         0x080B0D08 0x800 0x1000 0x1800 0x4004C00.

  Lemma boot_head_len : length boot_head = 22%nat.
  Proof. reflexivity. Qed.

  (** Une instruction « uniformément simple » l'est quels que soient les registres et les CSR. *)
  Definition uni_ok (i: Instruction) : Prop :=
    match i with
    | IInstruction (Addi _ _ _) | IInstruction (Lui _ _) => True
    | CSRInstruction (Csrrw _ _ c12) => perm_trap Machine true c12 = false /\ ccls_of (lookupCSR c12) = CFive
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
        destruct Hi as (Hp & Hc). cbv [simple_ok]. refine (conj Hp (conj Hc _)).
        intros Hok. exact (hw_ok_csr_set _ _ _ Hok (bits.unsigned_range _ Hpos) Hc).
    - apply IH. intros j Hj. exact (Hu j (or_intror Hj)).
  Qed.

  Lemma boot_simple regs h : simple_all boot_head regs h.
  Proof.
    apply simple_all_uni. intros i Hi. unfold boot_head in Hi. cbn in Hi.
    repeat (destruct Hi as [<-|Hi]; [vm_compute; first [exact I | (split; reflexivity)] | ]).
    try contradiction Hi.
  Qed.

  Lemma boot_hw_final regs h : snd (exec_list boot_head regs h) = hboot h.
  Proof.
    assert (Hp: 2 ^ width = 4294967296) by (rewrite Hw; reflexivity).
    unfold boot_head.
    cbv [exec_list exec1 fst snd negb Z.eqb].
    repeat first
      [ rewrite getReg_setReg_same by lia
      | rewrite getReg_x0
      | rewrite add_ZToReg
      | rewrite regToZ_ZToReg by (rewrite Hp; lia) ].
    cbv. reflexivity.
  Qed.

  Theorem boot_correct (pc: word) (regs: Registers) (mem: Mem) (xa: XAddrs) (h: HW) :
    @hw_ok width h -> CodeAt mem pc boot_prog -> XAt xa pc 23 ->
    Trip 23 (St pc regs mem xa h) (StRet (fst (exec_list boot_head regs h)) mem xa (hboot h)).
  Proof.
    intros Hok HC HX.
    unfold boot_prog in HC. apply CodeAt_app in HC. destruct HC as [HC1 HC2].
    replace 23%nat with (length boot_head + 1)%nat in HX by reflexivity.
    apply XAt_add in HX. destruct HX as [HX1 HX2].
    pose proof (Trip_simple boot_head pc regs mem xa h HC1 HX1 (boot_simple regs h)) as T1.
    rewrite boot_hw_final in T1.
    cbn [length CodeAt XAt] in HC2, HX2.
    destruct HC2 as (Hl & Hv & _). destruct HX2 as (Hx & _).
    pose proof (Trip_mret (Hw := Hw) (adv pc (length boot_head)) (fst (exec_list boot_head regs h)) mem xa (hboot h)
                  (hw_ok_mret (hboot h)) (conj Hx (conj Hl Hv))) as T2.
    exact (Trip_seq _ _ _ _ _ T1 T2).
  Qed.

  (** ** Le premier état utilisateur

      Les CSR du premier état utilisateur sont ceux de [mret_hw (hboot h)] : le vecteur de trap vaut
      [0x100] (donc [trap_target = 0x100]), [mscratch = 0x840] (le contexte du processus 0),
      interruptions masquées ([MIE = 0]), et la PMP de [boot.s] n'autorise l'écriture qu'à partir de
      [0x4000]. *)
  Definition hfirst (h: HW) : HW := mret_hw (hboot h).

  Lemma boot_first (h: HW) :
    h_mscratch (hfirst h) = 0x840 /\ trap_target (hfirst h) = (ZToReg 0x100 : word) /\
    h_mepc (hboot h) = 0x2000 /\ decodePrivMode (h_mpp (hboot h)) = User /\
    h_mie (hfirst h) = 0 /\ h_mpp (hfirst h) = 0.
  Proof. repeat split; reflexivity. Qed.

  Lemma boot_first_pmp (h: HW) : pmp_writable_from (of_hw (hfirst h)) 0x4000.
  Proof. exact (pmp_writable_P (width := width) (of_hw (hfirst h)) (or_introl eq_refl) eq_refl eq_refl eq_refl eq_refl). Qed.
End KernelBoot2.
