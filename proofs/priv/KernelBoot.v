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
Require Export processor.KernelPmpSnip.
Import ListNotations.

Local Open Scope Z_scope.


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
    IInstruction (Lui 5 0x1000); IInstruction (Addi 5 5 (-1024));
    CSRInstruction (Csrrw 0 5 0x3b1);
    IInstruction (Lui 5 0x1000);
    CSRInstruction (Csrrw 0 5 0x3b2);
    IInstruction (Lui 5 0x2000); IInstruction (Addi 5 5 (-2048));
    CSRInstruction (Csrrw 0 5 0x3b3);
    IInstruction (Lui 5 0xB001000); IInstruction (Addi 5 5 (-768));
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
   0x30001073;
   0x30200073].

Lemma boot_encodes : map encode boot_prog = boot_words.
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


  (** Les CSR après l'initialisation : [mscratch = 0x840], [mtvec = 0x100], [mepc = 0x2000],
      [mstatus = 0] (MIE = MPIE = 0, MPP = U, TW = 0), la PMP de [boot.s] ; [mcause], [mtval], les bits
      de [mie]/[mip] et MPRV (figé, isa-conf2) gardent leur valeur de reset. *)
  Definition hboot (h: HW) : HW :=
    mkHW 0x840 0x100 0x2000 h.(h_mcause) h.(h_mtval) 0 0 0 h.(h_mtie) h.(h_msie) h.(h_meie) h.(h_msip)
         0x0B000D00 0x800 0xC00 0x1000 0x1800 0 h.(h_mprv).

  Lemma boot_head_len : length boot_head = 22%nat.
  Proof. reflexivity. Qed.


  Lemma boot_simple regs h : simple_all boot_head regs h.
  Proof.
    apply (simple_all_uni (Hw := Hw)). intros i Hi. unfold boot_head in Hi. cbn in Hi.
    repeat (destruct Hi as [<-|Hi]; [vm_compute; first [exact I | (split; [reflexivity | split; reflexivity])] | ]).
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

  Theorem boot_correct (pc: word) (regs: Registers) (mem: Mem) (xa: XAddrs) (lg: list LogItem) (h: HW) :
    @hw_ok width h -> CodeAt mem pc boot_prog -> XAt xa pc 23 ->
    Trip 23 (St pc regs mem xa lg h) (StRet (fst (exec_list boot_head regs h)) mem xa lg (hboot h)).
  Proof.
    intros Hok HC HX.
    unfold boot_prog in HC. apply CodeAt_app in HC. destruct HC as [HC1 HC2].
    replace 23%nat with (length boot_head + 1)%nat in HX by reflexivity.
    apply XAt_add in HX. destruct HX as [HX1 HX2].
    pose proof (Trip_simple (Hw := Hw) boot_head pc regs mem xa lg h HC1 HX1 (boot_simple regs h)) as T1.
    rewrite boot_hw_final in T1.
    cbn [length CodeAt XAt] in HC2, HX2.
    destruct HC2 as (Hl & Hv & _). destruct HX2 as (Hx & _).
    pose proof (Trip_mret (Hw := Hw) (adv pc (length boot_head)) (fst (exec_list boot_head regs h)) mem xa lg (hboot h)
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
