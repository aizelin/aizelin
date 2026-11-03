(** * J4.2 : triplets d'exécution « état exact → état exact ».

    [St pc regs mem xa lg h] décrit exactement un état de la plateforme privilégiée en mode M : compteur
    de programme, registres, mémoire, [xaddrs] et CSR matériels [h] (les journaux et les métriques
    ne sont pas contraints).  [TripE n P Q] : n pas depuis un état de [P] sont sûrs et arrivent dans
    un état de [Q] d'où la suite [runs k] tient.  [TripE_seq] enchaîne deux triplets ; les triplets
    élémentaires viennent de [KernelRuns.v]. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.CSR.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PmpSpec.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelModel.
Require Import processor.KernelProg.
Require Import processor.KernelRuns.
Require Import processor.KernelRT.

Local Open Scope Z_scope.

(** isa-conf2 lot C : CSR valides et [MPRV] = 0, ce que le noyau garde partout (il n'écrit jamais le bit 17 de
    [mstatus]) ; les accès aux données du mode M passent alors par la PMP avec le mode M ([data_mode_0]). *)
Definition hw_okM {width: Z} (h: HW) : Prop := @hw_ok width h /\ h.(h_mprv) = 0.

Section KernelTrip.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).
  Ltac exact_m H := match type of H with runs _ _ (mkMPrivMachine (mkMetricRiscvMachine ?mm _) _ _) _ => exact mm end.

  Definition TripE (n: nat) (P Q: MPrivMachine -> Prop) : Prop :=
    forall k s post, P s -> runs RV32IM (n + k) s post ->
      exists s', Q s' /\ runs RV32IM k s' post.

  Lemma TripE_seq n m P Q R : TripE n P Q -> TripE m Q R -> TripE (n + m) P R.
  Proof.
    intros T1 T2 k s post Hs H.
    replace (n + m + k)%nat with (n + (m + k))%nat in H by lia.
    destruct (T1 _ _ _ Hs H) as (s1 & Hq & H1).
    destruct (T2 _ _ _ Hq H1) as (s2 & Hr & H2).
    exists s2. split; assumption.
  Qed.

  Lemma TripE_weak n P P' Q Q' : (forall s, P' s -> P s) -> (forall s, Q s -> Q' s) -> TripE n P Q -> TripE n P' Q'.
  Proof.
    intros HP HQ T k s post Hs H.
    destruct (T _ _ _ (HP _ Hs) H) as (s' & Hq & H'). exists s'. split; [apply HQ; exact Hq|exact H'].
  Qed.

  (** État exact : pc, registres, mémoire, xaddrs, CSR matériels, mode M. *)
  Definition St (pc: word) (regs: Registers) (mem: Mem) (xa: XAddrs) (lg: list LogItem) (h: HW) : MPrivMachine -> Prop :=
    fun s => @hw_okM width h /\ exists m mc, s = sP m mc (of_hw h) Machine /\
      m.(RiscvMachine.getPc) = pc /\ m.(RiscvMachine.getNextPc) = Zmod.add pc 4 /\
      m.(RiscvMachine.getRegs) = regs /\ m.(RiscvMachine.getMem) = mem /\ m.(RiscvMachine.getXAddrs) = xa /\
      m.(RiscvMachine.getLog) = lg.

  (** Garde PMP : en mode M tout accès de 4 octets aligné est permis. *)
  Lemma gate_machine h at_ (a: word) :
    Zmod.unsigned a mod 4 = 0 -> h.(h_mprv) = 0 ->
    pmp_gate Execute (of_hw h) Machine at_ (regToZ_unsigned a) 4 = true.
  Proof.
    intros Hal Hv0. cbv [pmp_gate]. rewrite (data_mode_0 (of_hw h) Machine Hv0). cbv [pmp_okR of_hw].
    cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3].
    apply pmp_ok_machine; [|lia|exact Hal].
    apply (bits.unsigned_range a). lia.
  Qed.

  (** Conditions de lecture de l'instruction [i] à [pc]. *)
  Definition fetchable (pc: word) (mem: Mem) (xa: XAddrs) (i: Instruction) : Prop :=
    isXAddr4 pc xa /\ Memory.load_Z mem pc 4 = Some (encode i) /\ verify i RV32IM.

  Lemma hw_ok_hs_mscratch h v : @hw_ok width h -> 0 <= v < 2 ^ width -> @hw_ok width (hs_mscratch h v).
  Proof.
    cbv [hw_ok hs_mscratch u32]. cbn [h_mscratch h_mtvec h_mepc h_mcause h_mtval h_mie h_mpie h_mpp
      h_mtie h_msie h_meie h_msip h_pmpcfg0 h_pmpaddr0 h_pmpaddr1 h_pmpaddr2 h_pmpaddr3].
    intros (_ & R). intros Hv. split; [exact Hv|exact R].
  Qed.

  Lemma TripE_lw pc regs mem xa lg h rd rs imm zv :
    fetchable pc mem xa (IInstruction (Lw rd rs imm)) ->
    Zmod.unsigned (Utility.add (getReg regs rs) (ZToReg imm)) mod 4 = 0 ->
    Memory.load_Z mem (Utility.add (getReg regs rs) (ZToReg imm)) 4 = Some zv ->
    TripE 1 (St pc regs mem xa lg h)
           (St (Zmod.add pc 4)
               (setReg rd (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) zv)) regs) mem xa lg h).
  Proof.
    intros (Hx & Hl & Hv) Hal Hlz k s post (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa & Hlg) H.
    cbn [Nat.add] in H.
    destruct m as [r0 p0 n0 m0 x0 l0 t0]; cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp, Hr, Hm, Hxa, Hlg; subst.
    destruct (runs_lw k ltac:(exact_m H) mc (of_hw h) Machine _ rd rs imm zv post Hx Hl
               (decode_fetched _ _ Hv eq_refl) (gate_machine h Load _ Hal (proj2 Hok)) Hlz eq_refl H) as (le & H').
    eexists. split; [|exact H'].
    split; [exact Hok|]. eexists _, _. split; [reflexivity|].
    cbn. repeat split; reflexivity.
  Qed.

  Lemma TripE_sw pc regs mem xa lg h rs1 rs2 imm mem' :
    fetchable pc mem xa (IInstruction (Sw rs1 rs2 imm)) ->
    Zmod.unsigned (Utility.add (getReg regs rs1) (ZToReg imm)) mod 4 = 0 ->
    Memory.store_bytes 4 mem (Utility.add (getReg regs rs1) (ZToReg imm))
                       (regToInt32 (getReg regs rs2)) = Some mem' ->
    TripE 1 (St pc regs mem xa lg h)
           (St (Zmod.add pc 4) regs mem'
               (invalidateWrittenXAddrs 4 (Utility.add (getReg regs rs1) (ZToReg imm)) xa) lg h).
  Proof.
    intros (Hx & Hl & Hv) Hal Hs k s post (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa & Hlg) H.
    cbn [Nat.add] in H.
    destruct m as [r0 p0 n0 m0 x0 l0 t0]; cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp, Hr, Hm, Hxa, Hlg; subst.
    destruct (runs_sw k ltac:(exact_m H) mc (of_hw h) Machine _ rs1 rs2 imm mem' post Hx Hl
               (decode_fetched _ _ Hv eq_refl) (gate_machine h Store _ Hal (proj2 Hok)) Hs eq_refl H) as (le & H').
    eexists. split; [|exact H'].
    split; [exact Hok|]. eexists _, _. split; [reflexivity|].
    cbn. repeat split; reflexivity.
  Qed.

  Lemma TripE_jal pc regs mem xa lg h rd imm :
    fetchable pc mem xa (IInstruction (Jal rd imm)) ->
    Utility.remu (Utility.add pc (ZToReg imm)) (ZToReg 4) = ZToReg 0 ->
    TripE 1 (St pc regs mem xa lg h)
           (St (Utility.add pc (ZToReg imm)) (setReg rd (Utility.add pc (ZToReg 4)) regs) mem xa lg h).
  Proof.
    intros (Hx & Hl & Hv) Hal k s post (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa & Hlg) H.
    cbn [Nat.add] in H.
    destruct m as [r0 p0 n0 m0 x0 l0 t0]; cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp, Hr, Hm, Hxa, Hlg; subst.
    destruct (runs_jal k ltac:(exact_m H) mc (of_hw h) Machine _ rd imm post Hx Hl
               (decode_fetched _ _ Hv eq_refl) Hal eq_refl H) as (le & H').
    eexists. split; [|exact H'].
    split; [exact Hok|]. eexists _, _. split; [reflexivity|].
    cbn. repeat split; reflexivity.
  Qed.

  Lemma TripE_csrr pc regs mem xa lg h rd c12 :
    perm_trap Machine false c12 = false ->
    ccls_of (lookupCSR c12) = CFive ->
    fetchable pc mem xa (CSRInstruction (Csrrs rd 0 c12)) ->
    TripE 1 (St pc regs mem xa lg h)
           (St (Zmod.add pc 4) (setReg rd (ZToReg (csr_get h (lookupCSR c12))) regs) mem xa lg h).
  Proof.
    intros Hp Hc (Hx & Hl & Hv) k s post (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa & Hlg) H.
    cbn [Nat.add] in H.
    destruct m as [r0 p0 n0 m0 x0 l0 t0]; cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp, Hr, Hm, Hxa, Hlg; subst.
    destruct (runs_csrr (Hw := Hw) k ltac:(exact_m H) mc h _ rd c12 post (proj1 Hok) Hp Hc Hx Hl
               (decode_fetched _ _ Hv eq_refl) H) as (le & H').
    eexists. split; [|exact H'].
    split; [exact Hok|]. eexists _, _. split; [reflexivity|].
    cbn. repeat split; reflexivity.
  Qed.

  Lemma TripE_csrrw_mscratch pc regs mem xa lg h rd rs :
    fetchable pc mem xa (CSRInstruction (Csrrw rd rs 832)) ->
    TripE 1 (St pc regs mem xa lg h)
           (St (Zmod.add pc 4)
               (if negb (Z.eqb rd 0) then setReg rd (ZToReg h.(h_mscratch)) regs else regs) mem xa lg
               (hs_mscratch h (regToZ_unsigned (getReg regs rs)))).
  Proof.
    intros (Hx & Hl & Hv) k s post (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa & Hlg) H.
    cbn [Nat.add] in H.
    destruct m as [r0 p0 n0 m0 x0 l0 t0]; cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp, Hr, Hm, Hxa, Hlg; subst.
    destruct (runs_csrrw_mscratch (Hw := Hw) k ltac:(exact_m H) mc h _ rd rs post (proj1 Hok) Hx Hl
               (decode_fetched _ _ Hv eq_refl) H) as (le & H').
    eexists. split; [|exact H'].
    split.
    { split; [|exact (proj2 Hok)]. apply hw_ok_hs_mscratch; [exact (proj1 Hok)|]. subst width.
      apply (bits.unsigned_range (getReg regs rs)). lia. }
    eexists _, _. split; [reflexivity|].
    cbn. repeat split; reflexivity.
  Qed.

  Lemma TripE_csrrw pc regs mem xa lg h rd rs c12 :
    perm_trap Machine true c12 = false ->
    ccls_of (lookupCSR c12) = CFive ->
    (@hw_okM width h -> @hw_okM width (csr_set h (lookupCSR c12) (regToZ_unsigned (getReg regs rs)))) ->
    fetchable pc mem xa (CSRInstruction (Csrrw rd rs c12)) ->
    TripE 1 (St pc regs mem xa lg h)
           (St (Zmod.add pc 4)
               (if negb (Z.eqb rd 0) then setReg rd (ZToReg (csr_get h (lookupCSR c12))) regs else regs) mem xa lg
               (csr_set h (lookupCSR c12) (regToZ_unsigned (getReg regs rs)))).
  Proof.
    intros Hp Hc Hok' (Hx & Hl & Hv) k s post (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa & Hlg) H.
    cbn [Nat.add] in H.
    destruct m as [r0 p0 n0 m0 x0 l0 t0]; cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp, Hr, Hm, Hxa, Hlg; subst.
    destruct (runs_csrrw (Hw := Hw) k ltac:(exact_m H) mc h _ rd rs c12 post (proj1 Hok) Hp Hc Hx Hl
               (decode_fetched _ _ Hv eq_refl) H) as (le & H').
    eexists. split; [|exact H'].
    split; [exact (Hok' Hok)|]. eexists _, _. split; [reflexivity|].
    cbn. repeat split; reflexivity.
  Qed.

  (** État après [mret] : pc = mepc, mode = MPP, CSR = [mret_hw]. *)
  Definition StRet (regs: Registers) (mem: Mem) (xa: XAddrs) (lg: list LogItem) (h: HW) : MPrivMachine -> Prop :=
    fun s => @hw_ok width (mret_hw h) /\ exists m mc,
      s = sP m mc (of_hw (mret_hw h)) (decodePrivMode h.(h_mpp)) /\
      m.(RiscvMachine.getPc) = ZToReg h.(h_mepc) /\
      m.(RiscvMachine.getNextPc) = Zmod.add (ZToReg h.(h_mepc)) 4 /\
      m.(RiscvMachine.getRegs) = regs /\ m.(RiscvMachine.getMem) = mem /\ m.(RiscvMachine.getXAddrs) = xa /\
      m.(RiscvMachine.getLog) = lg.

  Lemma TripE_mret pc regs mem xa lg h :
    (@hw_ok width h -> @hw_ok width (mret_hw h)) ->
    fetchable pc mem xa (CSRInstruction Mret) ->
    TripE 1 (St pc regs mem xa lg h) (StRet regs mem xa lg h).
  Proof.
    intros Hok' (Hx & Hl & Hv) k s post (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa & Hlg) H.
    cbn [Nat.add] in H.
    destruct m as [r0 p0 n0 m0 x0 l0 t0]; cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp, Hr, Hm, Hxa, Hlg; subst.
    destruct (runs_mret (Hw := Hw) k ltac:(exact_m H) mc h _ post (proj1 Hok) Hx Hl
               (decode_fetched _ _ Hv eq_refl) H) as (le & H').
    eexists. split; [|exact H'].
    split; [exact (Hok' (proj1 Hok))|]. eexists _, _. split; [reflexivity|].
    cbn. repeat split; reflexivity.
  Qed.

  (** * Triplets pour l'atteignabilité [RT]

      [Trip n P Q] : depuis un état de [P], si toute exécution est sûre et atteint [Post] (un
      ensemble d'états qui ne sont jamais en mode Machine), alors après n pas on est dans [Q] et
      toute la suite est encore sûre et atteint [Post].  C'est la forme utilisée pour composer
      avec le noyau compilé ([KernelRT.v]). *)
  Definition Trip (n: nat) (P Q: MPrivMachine -> Prop) : Prop :=
    forall s (Post: MPrivMachine -> Prop), (forall s', Post s' -> mpmode s' <> Machine) ->
      P s -> RT s Post -> exists s', Q s' /\ RT s' Post.

  Lemma Trip_seq n m P Q R : Trip n P Q -> Trip m Q R -> Trip (n + m) P R.
  Proof.
    intros T1 T2 s Post HP Hs HR.
    destruct (T1 _ _ HP Hs HR) as (s1 & Hq & H1).
    destruct (T2 _ _ HP Hq H1) as (s2 & Hr & H2).
    exists s2. split; assumption.
  Qed.

  Lemma Trip_of_E P Q : TripE 1 P Q -> (forall s, P s -> mpmode s = Machine) -> Trip 1 P Q.
  Proof.
    intros T Hm s Post HPost HP HR.
    assert (Hn: ~ Post s) by (intros H; exact (HPost s H (Hm s HP))).
    pose proof (RT_step_inv s Post HR Hn) as A.
    destruct (T 0%nat s (fun s' => RT s' Post) HP A) as (s' & Hq & H0).
    exists s'. split; [exact Hq | exact H0].
  Qed.

  Lemma St_mode pc regs mem xa lg h s : St pc regs mem xa lg h s -> mpmode s = Machine.
  Proof. intros (_ & m & mc & -> & _). reflexivity. Qed.

  Lemma Trip_lw pc regs mem xa lg h rd rs imm zv :
    fetchable pc mem xa (IInstruction (Lw rd rs imm)) ->
    Zmod.unsigned (Utility.add (getReg regs rs) (ZToReg imm)) mod 4 = 0 ->
    Memory.load_Z mem (Utility.add (getReg regs rs) (ZToReg imm)) 4 = Some zv ->
    Trip 1 (St pc regs mem xa lg h)
           (St (Zmod.add pc 4)
               (setReg rd (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) zv)) regs) mem xa lg h).
  Proof.
    intros. apply Trip_of_E; [eapply TripE_lw; eassumption | intros s Hs; exact (St_mode _ _ _ _ _ _ _ Hs)].
  Qed.

  Lemma Trip_sw pc regs mem xa lg h rs1 rs2 imm mem' :
    fetchable pc mem xa (IInstruction (Sw rs1 rs2 imm)) ->
    Zmod.unsigned (Utility.add (getReg regs rs1) (ZToReg imm)) mod 4 = 0 ->
    Memory.store_bytes 4 mem (Utility.add (getReg regs rs1) (ZToReg imm))
                       (regToInt32 (getReg regs rs2)) = Some mem' ->
    Trip 1 (St pc regs mem xa lg h)
           (St (Zmod.add pc 4) regs mem'
               (invalidateWrittenXAddrs 4 (Utility.add (getReg regs rs1) (ZToReg imm)) xa) lg h).
  Proof.
    intros. apply Trip_of_E; [eapply TripE_sw; eassumption | intros s Hs; exact (St_mode _ _ _ _ _ _ _ Hs)].
  Qed.

  Lemma Trip_jal pc regs mem xa lg h rd imm :
    fetchable pc mem xa (IInstruction (Jal rd imm)) ->
    Utility.remu (Utility.add pc (ZToReg imm)) (ZToReg 4) = ZToReg 0 ->
    Trip 1 (St pc regs mem xa lg h)
           (St (Utility.add pc (ZToReg imm)) (setReg rd (Utility.add pc (ZToReg 4)) regs) mem xa lg h).
  Proof.
    intros. apply Trip_of_E; [eapply TripE_jal; eassumption | intros s Hs; exact (St_mode _ _ _ _ _ _ _ Hs)].
  Qed.

  Lemma Trip_csrr pc regs mem xa lg h rd c12 :
    perm_trap Machine false c12 = false ->
    ccls_of (lookupCSR c12) = CFive ->
    fetchable pc mem xa (CSRInstruction (Csrrs rd 0 c12)) ->
    Trip 1 (St pc regs mem xa lg h)
           (St (Zmod.add pc 4) (setReg rd (ZToReg (csr_get h (lookupCSR c12))) regs) mem xa lg h).
  Proof.
    intros. apply Trip_of_E; [eapply TripE_csrr; eassumption | intros s Hs; exact (St_mode _ _ _ _ _ _ _ Hs)].
  Qed.

  Lemma Trip_csrrw_mscratch pc regs mem xa lg h rd rs :
    fetchable pc mem xa (CSRInstruction (Csrrw rd rs 832)) ->
    Trip 1 (St pc regs mem xa lg h)
           (St (Zmod.add pc 4)
               (if negb (Z.eqb rd 0) then setReg rd (ZToReg h.(h_mscratch)) regs else regs) mem xa lg
               (hs_mscratch h (regToZ_unsigned (getReg regs rs)))).
  Proof.
    intros. apply Trip_of_E; [eapply TripE_csrrw_mscratch; eassumption | intros s Hs; exact (St_mode _ _ _ _ _ _ _ Hs)].
  Qed.

  Lemma Trip_csrrw pc regs mem xa lg h rd rs c12 :
    perm_trap Machine true c12 = false ->
    ccls_of (lookupCSR c12) = CFive ->
    (@hw_okM width h -> @hw_okM width (csr_set h (lookupCSR c12) (regToZ_unsigned (getReg regs rs)))) ->
    fetchable pc mem xa (CSRInstruction (Csrrw rd rs c12)) ->
    Trip 1 (St pc regs mem xa lg h)
           (St (Zmod.add pc 4)
               (if negb (Z.eqb rd 0) then setReg rd (ZToReg (csr_get h (lookupCSR c12))) regs else regs) mem xa lg
               (csr_set h (lookupCSR c12) (regToZ_unsigned (getReg regs rs)))).
  Proof.
    intros. apply Trip_of_E; [eapply TripE_csrrw; eassumption | intros s Hs; exact (St_mode _ _ _ _ _ _ _ Hs)].
  Qed.

  Lemma Trip_mret pc regs mem xa lg h :
    (@hw_ok width h -> @hw_ok width (mret_hw h)) ->
    fetchable pc mem xa (CSRInstruction Mret) ->
    Trip 1 (St pc regs mem xa lg h) (StRet regs mem xa lg h).
  Proof.
    intros. apply Trip_of_E; [eapply TripE_mret; eassumption | intros s Hs; exact (St_mode _ _ _ _ _ _ _ Hs)].
  Qed.
End KernelTrip.
