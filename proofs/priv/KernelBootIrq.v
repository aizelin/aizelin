(** * Interruptions, palier 2 : [boot.s] qui arme le minuteur (option (a), tir unique).

    Variante additive de [KernelBoot] (rien n'est modifié ailleurs).  Même initialisation, sauf la fin : au lieu de
    [csrw mstatus, zero ; mret] (mots 21 et 22), [boot.s] saute dans le vide laissé après les routines PMP
    (adresse [pc2], 0xd8 dans l'image) vers

      [li t0, 0x80 ; csrw mie, t0 ; csrw mstatus, t0 ; mret]

    c'est-à-dire [MTIE = 1] (CSR [mie]) et [MPIE = 1], [MPP = U] (CSR [mstatus]) : le [mret] retombe en mode U
    avec [MIE = 1] (copie de [MPIE]).  Le jeu d'instructions du bloc de tête est celui de [boot_head] moins son
    dernier mot ; l'état final est exprimé par [exec_list] et [csr_set], sans normalisation. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Spec.CSR.
Require Import riscv.Spec.Primitives.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelMem.
Require Import processor.KernelTrip.
Require Import processor.KernelSaves.
Require Import processor.KernelEntry.
Require Import processor.KernelExit.
Require Import processor.KernelPmpSnip.
Require Import processor.KernelBoot.
Import ListNotations.

Local Open Scope Z_scope.

(** Bloc de tête : [boot_head] sans [csrw mstatus, zero] (21 mots), puis le saut vers le bloc final. *)
Definition boot_irq_a : list Instruction := removelast boot_head.
Definition boot_irq_stub1 : list Instruction :=
  [IInstruction (Addi 5 0 0x80); CSRInstruction (Csrrw 0 5 0x304)].
Definition boot_irq_stub2 : list Instruction :=
  [CSRInstruction (Csrrw 0 5 0x300); CSRInstruction Mret].
Definition boot_irq_jal : Instruction := IInstruction (Jal 0 132).

Lemma boot_irq_a_len : length boot_irq_a = 21%nat. Proof. reflexivity. Qed.

Section KernelBootIrq.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.

  Lemma boot_irq_a_simple regs h : simple_all boot_irq_a regs h.
  Proof.
    apply (simple_all_uni (Hw := Hw)). intros i Hi. unfold boot_irq_a, boot_head in Hi. cbn in Hi.
    repeat (destruct Hi as [<-|Hi]; [vm_compute; first [exact I | (split; [reflexivity | split; reflexivity])] | ]).
    try contradiction Hi.
  Qed.

  Lemma boot_irq_stub1_simple regs h : simple_all boot_irq_stub1 regs h.
  Proof.
    apply (simple_all_uni (Hw := Hw)). intros i Hi. unfold boot_irq_stub1 in Hi. cbn in Hi.
    repeat (destruct Hi as [<-|Hi]; [vm_compute; first [exact I | (split; [reflexivity | split; reflexivity])] | ]).
    try contradiction Hi.
  Qed.

  Lemma stub1_x5 regs h : getReg (fst (exec_list boot_irq_stub1 regs h)) 5 = (ZToReg 0x80 : word).
  Proof.
    assert (Hp: 2 ^ width = 4294967296) by (rewrite Hw; reflexivity).
    unfold boot_irq_stub1.
    cbv [exec_list exec1 fst snd negb Z.eqb].
    repeat first
      [ rewrite getReg_setReg_same by lia
      | rewrite getReg_x0
      | rewrite add_ZToReg
      | rewrite regToZ_ZToReg by (rewrite Hp; lia) ].
    reflexivity.
  Qed.

  Lemma mstatus_perm : perm_trap Machine true 0x300 = false. Proof. reflexivity. Qed.
  Lemma mstatus_ccls : ccls_of (lookupCSR 0x300) = CFive. Proof. reflexivity. Qed.

  Lemma hw_okM_mstatus_80 (h: HW) :
    @hw_okM width h -> @hw_okM width (csr_set h (lookupCSR 0x300) 0x80).
  Proof.
    intros Hok. split.
    - apply (hw_ok_csr_set (Hw := Hw)); [exact (proj1 Hok) | | exact mstatus_ccls].
      rewrite Hw. split; [lia | reflexivity].
    - reflexivity.
  Qed.

  (** Noyau de la preuve : les états intermédiaires sont des variables liées à leur définition par des égalités
      (aucun calcul de [exec_list] dans les conversions du noyau). *)
  Lemma boot_irq_core (pc pc2: word) (regs: Registers) (mem: Mem) (xa: XAddrs) (lg: list LogItem) (h: HW)
        (r1 r2: Registers) (h1 h2: HW) :
    CodeAt mem pc (boot_irq_a ++ [boot_irq_jal]) -> XAt xa pc 22 ->
    CodeAt mem pc2 (boot_irq_stub1 ++ boot_irq_stub2) -> XAt xa pc2 4 ->
    Utility.add (adv pc 21) (ZToReg 132) = pc2 ->
    Utility.remu pc2 (ZToReg 4) = ZToReg 0 ->
    r1 = fst (exec_list boot_irq_a regs h) -> h1 = snd (exec_list boot_irq_a regs h) ->
    r2 = fst (exec_list boot_irq_stub1 r1 h1) -> h2 = snd (exec_list boot_irq_stub1 r1 h1) ->
    Trip 26 (St pc regs mem xa lg h)
         (StRet r2 mem xa lg (csr_set h2 (lookupCSR 0x300) 0x80)).
  Proof.
    intros HC1 HX1 HC2 HX2 Hpc2 Hal Hr1 Hh1 Hr2 Hh2.
    apply CodeAt_app in HC1 as [HCa HCj]. rewrite boot_irq_a_len in HCj.
    change 22%nat with (21 + 1)%nat in HX1. apply XAt_add in HX1 as [HXa HXj].
    apply CodeAt_app in HC2 as [HCs1 HCs2].
    change 4%nat with (length boot_irq_stub1 + 2)%nat in HX2. apply XAt_add in HX2 as [HXs1 HXs2].
    cbn [CodeAt] in HCj. destruct HCj as (Hlj & Hvj & _).
    cbn [XAt] in HXj. destruct HXj as (Hxj & _).
    pose proof (Trip_simple (Hw := Hw) boot_irq_a pc regs mem xa lg h HCa HXa (boot_irq_a_simple regs h)) as T1.
    rewrite boot_irq_a_len in T1. rewrite <- Hr1, <- Hh1 in T1.
    pose proof (Trip_jal (adv pc 21) r1 mem xa lg h1 0 132 (conj Hxj (conj Hlj Hvj))
                  (ltac:(rewrite Hpc2; exact Hal))) as T2.
    rewrite setReg_zero in T2. rewrite Hpc2 in T2.
    pose proof (Trip_simple (Hw := Hw) boot_irq_stub1 pc2 r1 mem xa lg h1 HCs1 HXs1 (boot_irq_stub1_simple r1 h1)) as T3.
    rewrite <- Hr2, <- Hh2 in T3.
    change (length boot_irq_stub1) with 2%nat in T3.
    cbn [CodeAt] in HCs2. destruct HCs2 as (Hlm & Hvm & HCs2). destruct HCs2 as (Hlr & Hvr & _).
    cbn [XAt] in HXs2. destruct HXs2 as (Hxm & Hxr & _).
    assert (Hx5: regToZ_unsigned (getReg r2 5) = 0x80).
    { rewrite Hr2, stub1_x5. apply regToZ_ZToReg. rewrite Hw. split; [lia | reflexivity]. }
    pose proof (Trip_csrrw (Hw := Hw) (adv pc2 2) r2 mem xa lg h2 0 5 0x300 mstatus_perm mstatus_ccls
                  (ltac:(intros Hk; rewrite Hx5; exact (hw_okM_mstatus_80 h2 Hk))) (conj Hxm (conj Hlm Hvm))) as T4.
    cbn [negb Z.eqb] in T4. rewrite Hx5 in T4.
    pose proof (Trip_mret (Hw := Hw) (adv (adv pc2 2) 1) r2 mem xa lg (csr_set h2 (lookupCSR 0x300) 0x80)
                  (hw_ok_mret _) (conj Hxr (conj Hlr Hvr))) as T5.
    change (Zmod.add (adv pc2 2) 4) with (adv (adv pc2 2) 1) in T4.
    exact (Trip_seq _ _ _ _ _ T1 (Trip_seq _ _ _ _ _ T2 (Trip_seq _ _ _ _ _ T3 (Trip_seq _ _ _ _ _ T4 T5)))).
  Qed.

  Theorem boot_irq_correct (pc pc2: word) (regs: Registers) (mem: Mem) (xa: XAddrs) (lg: list LogItem) (h: HW) :
    CodeAt mem pc (boot_irq_a ++ [boot_irq_jal]) -> XAt xa pc 22 ->
    CodeAt mem pc2 (boot_irq_stub1 ++ boot_irq_stub2) -> XAt xa pc2 4 ->
    Utility.add (adv pc 21) (ZToReg 132) = pc2 ->
    Utility.remu pc2 (ZToReg 4) = ZToReg 0 ->
    let r1 := fst (exec_list boot_irq_a regs h) in
    let h1 := snd (exec_list boot_irq_a regs h) in
    let r2 := fst (exec_list boot_irq_stub1 r1 h1) in
    let h2 := snd (exec_list boot_irq_stub1 r1 h1) in
    Trip 26 (St pc regs mem xa lg h)
         (StRet r2 mem xa lg (csr_set h2 (lookupCSR 0x300) 0x80)).
  Proof.
    intros HC1 HX1 HC2 HX2 Hpc2 Hal r1 h1 r2 h2.
    exact (boot_irq_core pc pc2 regs mem xa lg h r1 r2 h1 h2 HC1 HX1 HC2 HX2 Hpc2 Hal eq_refl eq_refl eq_refl eq_refl).
  Qed.
End KernelBootIrq.
