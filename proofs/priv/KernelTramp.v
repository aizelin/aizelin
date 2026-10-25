(** * J6 : le tremplin d'arguments entre [trap_entry] et le noyau compilé.

    À la sortie de [trap_entry] (voir [trap_entry_correct]) [sp] est la pile du noyau et a0..a7
    contiennent encore les registres de l'utilisateur, alors que [kernel_trap] attend ses huit
    arguments dans a0..a7.  Le tremplin charge a0..a7 depuis les huit mots rangés au sommet de la pile
    du noyau ([sp], [sp+4], ..., [sp+28]) puis saute au noyau sans toucher à [ra] (saut [jal x0]) :
    [ra] reste l'adresse de [trap_exit]. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelMem.
Require Import processor.KernelTrip.
Require Import processor.KernelSaves.
Require Import processor.KernelLoads.
Require Import processor.KernelEntry.
Import ListNotations.

Local Open Scope Z_scope.

Section KernelTramp.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.

  Definition tramp_loads : list (Z * Z) :=
    List.map (fun i => (10 + Z.of_nat i, 4 * Z.of_nat i)) (List.seq 0 8).

  Definition tramp_prog (jal_imm: Z) : list Instruction :=
    List.map (fun p => IInstruction (Lw (fst p) 2 (snd p))) tramp_loads ++ [IInstruction (Jal 0 jal_imm)].

  Lemma length_tramp_loads : length tramp_loads = 8%nat. Proof. reflexivity. Qed.

  Lemma nodup_tramp_loads : NoDup (map fst tramp_loads).
  Proof. cbv [tramp_loads]. cbn. repeat (constructor; [cbn [In]; intros H; repeat (destruct H as [H|H]; [lia|]); exact H|]). constructor. Qed.

  Lemma tramp_loads_range : forall p, In p tramp_loads -> 0 < fst p < 32 /\ fst p <> 2.
  Proof.
    intros p Hp. cbv [tramp_loads] in Hp. apply in_map_iff in Hp as [i [<- Hi]]. cbn [fst].
    apply in_seq in Hi. lia.
  Qed.

  Lemma tramp_loads_zone : forall p, In p tramp_loads -> zone_p (snd p).
  Proof.
    intros p Hp. cbv [tramp_loads] in Hp. apply in_map_iff in Hp as [i [<- Hi]]. cbn [snd].
    apply in_seq in Hi. split; [split; lia|]. Z.div_mod_to_equations. lia.
  Qed.

  Lemma setReg_zero (regs: Registers) v : setReg 0 v regs = regs.
  Proof. reflexivity. Qed.

  Theorem tramp_correct (pc ksp: word) (regs: Registers) (mem: Mem) (xa: XAddrs) (lg: list LogItem) (h: HW) (jal_imm: Z) :
    Zmod.unsigned ksp mod 4 = 0 -> Zmod.unsigned ksp + 144 <= 2 ^ 32 ->
    getReg regs 2 = ksp ->
    (forall p, In p tramp_loads -> exists z, Memory.load_Z mem (slot ksp (snd p)) 4 = Some z) ->
    CodeAt mem pc (tramp_prog jal_imm) -> XAt xa pc 9 ->
    Utility.remu (Utility.add (adv pc 8) (ZToReg jal_imm)) (ZToReg 4) = ZToReg 0 ->
    exists regs',
      Trip 9 (St pc regs mem xa lg h) (St (Utility.add (adv pc 8) (ZToReg jal_imm)) regs' mem xa lg h) /\
      getReg regs' 2 = ksp /\
      (forall r z i, (i < 8)%nat -> r = 10 + Z.of_nat i ->
         Memory.load_Z mem (slot ksp (4 * Z.of_nat i)) 4 = Some z ->
         getReg regs' r = int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z)) /\
      (forall r, (r < 10 \/ 18 <= r) -> getReg regs' r = getReg regs r) /\
      (forall r z i, (i < 8)%nat -> r = 10 + Z.of_nat i ->
         Memory.load_Z mem (slot ksp (4 * Z.of_nat i)) 4 = Some z ->
         map.get regs' r = Some (int32ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) z))) /\
      (forall r, (r < 10 \/ 18 <= r) -> map.get regs' r = map.get regs r).
  Proof.
    intros Hca Hcr Hr2 Hrd Hcode Hxa Hal.
    destruct (zone_slot (Hw := Hw) ksp Hca Hcr) as [Hzal _].
    unfold tramp_prog in Hcode. apply CodeAt_app in Hcode as [Hlds Hjal].
    rewrite length_map, length_tramp_loads in Hjal.
    change (adv pc 8) with (adv pc (length tramp_loads)) in Hal |- *.
    change 9%nat with (length tramp_loads + 1)%nat in Hxa. apply XAt_add in Hxa as [Hxl Hxj].
    cbn [CodeAt] in Hjal. destruct Hjal as (Hlj & Hvj & _).
    cbn [XAt] in Hxj. destruct Hxj as (Hxj & _).
    destruct (Trip_loads (Hw := Hw) 2 ksp zone_p tramp_loads pc regs mem xa lg h Hr2 nodup_tramp_loads
                tramp_loads_range tramp_loads_zone Hzal Hrd Hlds Hxl)
      as (regs1 & T1 & Hb & Hother & Hval & Hmap & Hset).
    pose proof (Trip_jal (adv pc (length tramp_loads)) regs1 mem xa lg h 0 jal_imm
                  (conj Hxj (conj Hlj Hvj)) Hal) as T2.
    rewrite setReg_zero in T2.
    exists regs1. refine (conj _ (conj Hb (conj _ (conj _ (conj _ _))))).
    - exact (Trip_seq _ _ _ _ _ T1 T2).
    - intros r z i Hi -> Hz. apply (Hval (10 + Z.of_nat i) (4 * Z.of_nat i) z); [|exact Hz].
      cbv [tramp_loads]. apply in_map_iff. exists i. split; [reflexivity|]. apply in_seq. lia.
    - intros r Hr. apply Hother. intros p Hp. cbv [tramp_loads] in Hp. apply in_map_iff in Hp as [i [<- Hi]].
      cbn [fst]. apply in_seq in Hi. lia.
    - intros r z i Hi -> Hz. apply (Hset (10 + Z.of_nat i) (4 * Z.of_nat i) z); [|exact Hz].
      cbv [tramp_loads]. apply in_map_iff. exists i. split; [reflexivity|]. apply in_seq. lia.
    - intros r Hr. apply Hmap. intros p Hp. cbv [tramp_loads] in Hp. apply in_map_iff in Hp as [i [<- Hi]].
      cbn [fst]. apply in_seq in Hi. lia.
  Qed.
End KernelTramp.
