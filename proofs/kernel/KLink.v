(** * J5.4b : lien entre le noyau compilé ([KCompile]) et [trap_exit] ([KernelRoundtrip]).

    Lemmes de pont entre le [machine_ok] du compilateur (le code est un [program] en logique de
    séparation, [xaddrs] contient son empreinte) et les hypothèses de [trap_exit] ([CodeAt], [XAt]). *)

From Stdlib Require Import ZArith List Lia.
Import ListNotations.
Require Import coqutil.Map.Interface coqutil.Map.Memory coqutil.Word.LittleEndianList.
Require Import coqutil.Map.SeparationMemory.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.footpr.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Utility.Encode.
Require Import riscv.Platform.Memory riscv.Platform.RiscvMachine riscv.Proofs.EncodeBound.
Require Import bedrock2.Array bedrock2.Scalars coqutil.Sorting.Permutation coqutil.Datatypes.PropSet.
Import PropSet.
Require compiler.SeparationLogic compiler.GoFlatToRiscv.
Require Import riscv.Spec.Primitives riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform processor.KernelTrip processor.KernelSaves.

Local Open Scope Z_scope.

Section Link.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation prog := (compiler.SeparationLogic.program (width := width) (mem := Mem) RV32IM).

  Lemma program_CodeAt (l : list Instruction) :
    (forall i, In i l -> GoFlatToRiscv.not_InvalidInstruction i) ->
    forall pc R m,
      (prog pc l * R)%sep m -> CodeAt m pc l.
  Proof.
    induction l as [|i l IH]; intros Hni pc R m H; [exact I|].
    unfold compiler.SeparationLogic.program in H. cbn [array] in H.
    cbn [CodeAt].
    eassert (Hp: (compiler.SeparationLogic.ptsto_instr RV32IM pc i * (array (compiler.SeparationLogic.ptsto_instr RV32IM) 4 (pc + 4) l * R))%sep m) by ecancel_assumption.
    destruct (compiler.SeparationLogic.invert_ptsto_instr RV32IM Hp) as [Hv Hal].
    assert (Hver: verify i RV32IM).
    { destruct Hv as [Hv|(n & _ & ->)]; [exact Hv|]. exfalso. exact (Hni _ (or_introl eq_refl)). }
    split; [|split; [exact Hver|]].
    - unfold compiler.SeparationLogic.ptsto_instr in Hp.
      eassert (Hs: (sep (le_split 4 (encode i) $@ pc) _) m) by ecancel_assumption.
      assert (Hwp: 0 < width) by (subst width; lia).
      assert (Hw4: Z.of_nat 4 <= 2 ^ width) by (subst width; cbv; discriminate).
      rewrite (SeparationMemory.load_Z_of_sep Hwp (le_split 4 (encode i)) pc 4 _ m Hs (length_le_split 4 _) Hw4).
      rewrite le_combine_split, Z.mod_small by (apply encode_range). reflexivity.
    - eapply (IH (fun j Hj => Hni j (or_intror Hj)) (Zmod.add pc 4) (sep (compiler.SeparationLogic.ptsto_instr (width := width) (mem := Mem) RV32IM pc i) R) m).
      unfold compiler.SeparationLogic.program. ecancel_assumption.
  Qed.

  Lemma program_XAt (l : list Instruction) :
    forall pc (xa : XAddrs),
      subset (footpr (prog pc l)) (of_list xa) -> XAt xa pc (length l).
  Proof.
    induction l as [|i l IH]; intros pc xa H; [exact I|].
    cbn [length XAt]. unfold compiler.SeparationLogic.program in H. cbn [array] in H.
    split.
    - eapply GoFlatToRiscv.ptsto_instr_subset_to_isXAddr4. eapply footpr_sep_subset_l. exact H.
    - apply IH. eapply footpr_sep_subset_r. exact H.
  Qed.
End Link.
