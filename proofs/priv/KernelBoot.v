(** * J6 : preuve de [sw/boot/boot.s] (initialisation en mode M).

    Le programme d'initialisation (22 instructions : [addi], [lui], [csrrw], [jal]) installe le vecteur de trap,
    [mscratch], le point d'entrée [mepc] et la configuration de la PMP, puis saute (adresse [pc2], 0xd8 dans l'image,
    dans le vide laissé après les routines de réglage PMP) au bloc final de quatre instructions
    [li t0, 0x80 ; csrw mie, t0 ; csrw mstatus, t0 ; mret] : [MTIE = 1] (minuteur armé, interruptions, option (a),
    tir unique), [MPIE = 1] et [MPP = U], de sorte que [mret] retombe en mode utilisateur avec [MIE = 1].

    - [Trip_simple] : une suite d'instructions « simples » ([addi], [lui], [csrrw] sur un CSR de classe
      [CFive] autorisé en mode M) s'exécute comme le calcule [exec_list] ;
    - [boot_correct] (dans la suite du fichier) : l'état après [mret] est en mode U, au pc 0x2000, avec les CSR
      voulus ([hboot]). *)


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
Require Export processor.KernelPmpSnip.
Import ListNotations.

Local Open Scope Z_scope.


(** * Le programme [sw/boot/boot.s], instruction par instruction

    [li t0, v] se développe en [addi] ou [lui] (+ [addi]) ; [csrw c, t0] est [csrrw x0, c, t0].
    [boot_words] et [boot_stub_words] doivent être la sortie de l'assembleur : [scripts/check-boot.sh] réassemble
    [boot.s] et compare mot à mot ; [boot_encodes] et [boot_stub_encodes] montrent que [encode] redonne exactement
    ces mots. *)
Definition boot_head : list Instruction :=
  [ IInstruction (Addi 5 0 0x100);
    CSRInstruction (Csrrw 0 5 0x305);
    IInstruction (Lui 5 0x1000); IInstruction (Addi 5 5 (-1984));
    CSRInstruction (Csrrw 0 5 0x340);
    IInstruction (Lui 5 0x2000);
    CSRInstruction (Csrrw 0 5 0x341);
    IInstruction (Lui 5 0x1000); IInstruction (Addi 5 5 (-2048));
    CSRInstruction (Csrrw 0 5 0x3b0);
    IInstruction (Lui 5 0x1000); IInstruction (Addi 5 5 (-1024));
    CSRInstruction (Csrrw 0 5 0x3b1);
    IInstruction (Lui 5 0x1000);
    CSRInstruction (Csrrw 0 5 0x3b2);
    IInstruction (Lui 5 0x2000); IInstruction (Addi 5 5 (-2048));
    CSRInstruction (Csrrw 0 5 0x3b3);
    IInstruction (Lui 5 0xB001000); IInstruction (Addi 5 5 (-768));
    CSRInstruction (Csrrw 0 5 0x3a0) ].

(** Saut au bloc final : [jal x0, 132] depuis le mot 21 (0x54) vers 0xd8. *)
Definition boot_jal : Instruction := IInstruction (Jal 0 132).

Definition boot_prog : list Instruction := boot_head ++ [boot_jal].

(** Bloc final, à 0xd8. *)
Definition boot_stub1 : list Instruction :=
  [IInstruction (Addi 5 0 0x80); CSRInstruction (Csrrw 0 5 0x304)].
Definition boot_stub2 : list Instruction :=
  [CSRInstruction (Csrrw 0 5 0x300); CSRInstruction Mret].
Definition boot_stub : list Instruction := boot_stub1 ++ boot_stub2.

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
   0xc0028293;
   0x3b129073;
   0x000012b7;
   0x3b229073;
   0x000022b7;
   0x80028293;
   0x3b329073;
   0x0b0012b7;
   0xd0028293;
   0x3a029073;
   0x0840006f].

Definition boot_stub_words : list Z :=
  [0x08000293;
   0x30429073;
   0x30029073;
   0x30200073].

Lemma boot_encodes : map encode boot_prog = boot_words.
Proof. vm_compute. reflexivity. Qed.

Lemma boot_stub_encodes : map encode boot_stub = boot_stub_words.
Proof. vm_compute. reflexivity. Qed.


Section KernelBoot2.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  (** Les CSR après l'initialisation : [mscratch = 0x840], [mtvec = 0x100], [mepc = 0x2000], la PMP de [boot.s],
      [mie = 0x80] ([mtie = 1], [msie = meie = 0]), [mstatus = 0x80] ([MIE = 0], [MPIE = 1], [MPP = U], [TW = 0],
      [MPRV = 0]) ; [mcause], [mtval] et [msip] gardent leur valeur de reset. *)
  Definition hboot (h: HW) : HW :=
    mkHW 0x840 0x100 0x2000 h.(h_mcause) h.(h_mtval) 0 1 0 1 0 0 h.(h_msip)
         0x0B000D00 0x800 0xC00 0x1000 0x1800 0 0.

  (** Les CSR après le bloc de tête (avant le bloc final). *)
  Definition hpre (h: HW) : HW :=
    mkHW 0x840 0x100 0x2000 h.(h_mcause) h.(h_mtval) h.(h_mie) h.(h_mpie) h.(h_mpp) h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
         0x0B000D00 0x800 0xC00 0x1000 0x1800 h.(h_tw) h.(h_mprv).

  Lemma boot_head_len : length boot_head = 21%nat.
  Proof. reflexivity. Qed.

  Lemma boot_simple regs h : simple_all boot_head regs h.
  Proof.
    apply (simple_all_uni (Hw := Hw)). intros i Hi. unfold boot_head in Hi. cbn in Hi.
    repeat (destruct Hi as [<-|Hi]; [vm_compute; first [exact I | (split; [reflexivity | split; reflexivity])] | ]).
    try contradiction Hi.
  Qed.

  Lemma boot_stub1_simple regs h : simple_all boot_stub1 regs h.
  Proof.
    apply (simple_all_uni (Hw := Hw)). intros i Hi. unfold boot_stub1 in Hi. cbn in Hi.
    repeat (destruct Hi as [<-|Hi]; [vm_compute; first [exact I | (split; [reflexivity | split; reflexivity])] | ]).
    try contradiction Hi.
  Qed.

  Lemma boot_hw_pre regs h : snd (exec_list boot_head regs h) = hpre h.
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

  (** Registres et CSR après la tête, puis après le début du bloc final. *)
  Definition boot_regs1 (regs: Registers) (h: HW) : Registers := fst (exec_list boot_head regs h).
  Definition boot_hw1 (regs: Registers) (h: HW) : HW := snd (exec_list boot_head regs h).
  Definition boot_regs (regs: Registers) (h: HW) : Registers :=
    fst (exec_list boot_stub1 (boot_regs1 regs h) (boot_hw1 regs h)).
  Definition boot_hw2 (regs: Registers) (h: HW) : HW :=
    snd (exec_list boot_stub1 (boot_regs1 regs h) (boot_hw1 regs h)).

  Lemma stub1_x5 regs h : getReg (boot_regs regs h) 5 = (ZToReg 0x80 : word).
  Proof.
    assert (Hp: 2 ^ width = 4294967296) by (rewrite Hw; reflexivity).
    unfold boot_regs, boot_stub1.
    cbv [exec_list exec1 fst snd negb Z.eqb].
    repeat first
      [ rewrite getReg_setReg_same by lia
      | rewrite getReg_x0
      | rewrite add_ZToReg
      | rewrite regToZ_ZToReg by (rewrite Hp; lia) ].
    reflexivity.
  Qed.

  Lemma boot_hw_final regs h : csr_set (boot_hw2 regs h) (lookupCSR 0x300) 0x80 = hboot h.
  Proof.
    assert (Hp: 2 ^ width = 4294967296) by (rewrite Hw; reflexivity).
    unfold boot_hw2, boot_regs1, boot_hw1.
    pose proof (boot_hw_pre regs h) as Hpre.
    rewrite Hpre. cbv [boot_stub1 exec_list exec1 fst snd negb Z.eqb].
    repeat first
      [ rewrite getReg_setReg_same by lia
      | rewrite getReg_x0
      | rewrite add_ZToReg
      | rewrite regToZ_ZToReg by (rewrite Hp; lia) ].
    cbv. reflexivity.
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

  (** Noyau de la preuve : les états intermédiaires sont des variables liées par des égalités. *)
  Lemma boot_core (pc pc2: word) (regs: Registers) (mem: Mem) (xa: XAddrs) (lg: list LogItem) (h: HW)
        (r1 r2: Registers) (h1 h2: HW) :
    CodeAt mem pc boot_prog -> XAt xa pc 22 ->
    CodeAt mem pc2 boot_stub -> XAt xa pc2 4 ->
    Utility.add (adv pc 21) (ZToReg 132) = pc2 ->
    Utility.remu pc2 (ZToReg 4) = ZToReg 0 ->
    r1 = boot_regs1 regs h -> h1 = boot_hw1 regs h ->
    r2 = fst (exec_list boot_stub1 r1 h1) -> h2 = snd (exec_list boot_stub1 r1 h1) ->
    Trip 26 (St pc regs mem xa lg h)
         (StRet r2 mem xa lg (csr_set h2 (lookupCSR 0x300) 0x80)).
  Proof.
    intros HC1 HX1 HC2 HX2 Hpc2 Hal Hr1 Hh1 Hr2 Hh2.
    unfold boot_prog in HC1. apply CodeAt_app in HC1 as [HCa HCj].
    rewrite boot_head_len in HCj.
    change 22%nat with (21 + 1)%nat in HX1. apply XAt_add in HX1 as [HXa HXj].
    unfold boot_stub in HC2. apply CodeAt_app in HC2 as [HCs1 HCs2].
    change 4%nat with (length boot_stub1 + 2)%nat in HX2. apply XAt_add in HX2 as [HXs1 HXs2].
    cbn [CodeAt] in HCj. destruct HCj as (Hlj & Hvj & _).
    cbn [XAt] in HXj. destruct HXj as (Hxj & _).
    pose proof (Trip_simple (Hw := Hw) boot_head pc regs mem xa lg h HCa HXa (boot_simple regs h)) as T1.
    rewrite boot_head_len in T1. unfold boot_regs1, boot_hw1 in Hr1, Hh1. rewrite <- Hr1, <- Hh1 in T1.
    pose proof (Trip_jal (adv pc 21) r1 mem xa lg h1 0 132 (conj Hxj (conj Hlj Hvj))
                  (ltac:(rewrite Hpc2; exact Hal))) as T2.
    rewrite setReg_zero in T2. rewrite Hpc2 in T2.
    pose proof (Trip_simple (Hw := Hw) boot_stub1 pc2 r1 mem xa lg h1 HCs1 HXs1 (boot_stub1_simple r1 h1)) as T3.
    rewrite <- Hr2, <- Hh2 in T3.
    change (length boot_stub1) with 2%nat in T3.
    cbn [CodeAt] in HCs2. destruct HCs2 as (Hlm & Hvm & HCs2). destruct HCs2 as (Hlr & Hvr & _).
    cbn [XAt] in HXs2. destruct HXs2 as (Hxm & Hxr & _).
    assert (Hx5: regToZ_unsigned (getReg r2 5) = 0x80).
    { pose proof (stub1_x5 regs h) as E. unfold boot_regs, boot_regs1, boot_hw1 in E.
      rewrite <- Hr1, <- Hh1, <- Hr2 in E. rewrite E.
      apply regToZ_ZToReg. rewrite Hw. split; [lia | reflexivity]. }
    pose proof (Trip_csrrw (Hw := Hw) (adv pc2 2) r2 mem xa lg h2 0 5 0x300 mstatus_perm mstatus_ccls
                  (ltac:(intros Hk; rewrite Hx5; exact (hw_okM_mstatus_80 h2 Hk))) (conj Hxm (conj Hlm Hvm))) as T4.
    cbn [negb Z.eqb] in T4. rewrite Hx5 in T4.
    pose proof (Trip_mret (Hw := Hw) (adv (adv pc2 2) 1) r2 mem xa lg (csr_set h2 (lookupCSR 0x300) 0x80)
                  (hw_ok_mret _) (conj Hxr (conj Hlr Hvr))) as T5.
    change (Zmod.add (adv pc2 2) 4) with (adv (adv pc2 2) 1) in T4.
    exact (Trip_seq _ _ _ _ _ T1 (Trip_seq _ _ _ _ _ T2 (Trip_seq _ _ _ _ _ T3 (Trip_seq _ _ _ _ _ T4 T5)))).
  Qed.

  Theorem boot_correct (pc pc2: word) (regs: Registers) (mem: Mem) (xa: XAddrs) (lg: list LogItem) (h: HW) :
    @hw_ok width h -> CodeAt mem pc boot_prog -> XAt xa pc 22 ->
    CodeAt mem pc2 boot_stub -> XAt xa pc2 4 ->
    Utility.add (adv pc 21) (ZToReg 132) = pc2 ->
    Utility.remu pc2 (ZToReg 4) = ZToReg 0 ->
    Trip 26 (St pc regs mem xa lg h) (StRet (boot_regs regs h) mem xa lg (hboot h)).
  Proof.
    intros _ HC1 HX1 HC2 HX2 Hpc2 Hal.
    rewrite <- (boot_hw_final regs h).
    exact (boot_core pc pc2 regs mem xa lg h (boot_regs1 regs h) (boot_regs regs h) (boot_hw1 regs h) (boot_hw2 regs h)
             HC1 HX1 HC2 HX2 Hpc2 Hal eq_refl eq_refl eq_refl eq_refl).
  Qed.

  (** ** Le premier état utilisateur

      Les CSR du premier état utilisateur sont ceux de [mret_hw (hboot h)] : le vecteur de trap vaut
      [0x100] (donc [trap_target = 0x100]), [mscratch = 0x840] (le contexte du processus 0),
      interruptions du minuteur armées ([mtie = 1]) et [MIE = 1] (copie de [MPIE]), et la PMP de [boot.s]
      n'autorise l'écriture qu'à partir de [0x4000]. *)
  Definition hfirst (h: HW) : HW := mret_hw (hboot h).

  Lemma boot_first (h: HW) :
    h_mscratch (hfirst h) = 0x840 /\ trap_target (hfirst h) = (ZToReg 0x100 : word) /\
    h_mepc (hboot h) = 0x2000 /\ decodePrivMode (h_mpp (hboot h)) = User /\
    h_mie (hfirst h) = 1 /\ h_mpp (hfirst h) = 0.
  Proof. repeat split; reflexivity. Qed.

  Lemma boot_first_pmp (h: HW) : pmp_writable_from (of_hw (hfirst h)) 0x4000.
  Proof. exact (pmp_writable_P (width := width) (of_hw (hfirst h)) (or_introl eq_refl) eq_refl eq_refl eq_refl eq_refl). Qed.
End KernelBoot2.
