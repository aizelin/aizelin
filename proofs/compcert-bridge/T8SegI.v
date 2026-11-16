(** * T8 : segments d'instructions sans appel externe : la chaîne [stepsSegsCZ] est un pli de [redS]

    [toSegs LL] : la liste de segments [(m, w, map IInstruction l)] d'une liste [LL] de triplets [(m, w, l)] d'instructions.
    [stepsSegsCZ_I_app] : [stepsSegsCZ addr (toSegs LL ++ R) s P] est [stepsSegsCZ addr R s' P] avec
    [s' = fold_left redS (concat (map snd LL)) s] (par [T8StepsRed.steps_redS]) tant que [okL] (alignement des [jal]).
    [pc_fold_redS] : le [pc] après une suite d'instructions sans saut avance de 4 par instruction.
    [LI0] : les développements des 11 premières instructions de [main] du producteur (jusqu'au [jal sys_send]) ;
    [okL_LI0] : [okL LI0 s] dès que [pc s = 0x2018]. *)
From Coq Require Import ZArith List Lia Bool FunctionalExtensionality.
From Stdlib Require Import Zmod.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode.
Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8LinkCrt0 t8.T8LinkSegMain6 t8.T8LinkSegMain9 t8.T8StepsRed t8.T8ExtConf t8.T8RzRun2.
Require Import compcert.lib.Integers compcert.common.Memory.
Import ListNotations.
Local Open Scope Z_scope.

Definition toSegs (LL : list (Memory.Mem.mem * W * list InstructionI)) : list segc :=
  map (fun x => (fst (fst x), snd (fst x), map IInstruction (snd x))) LL.

Definition fredS (l : list InstructionI) (s : st) : st := fold_left (fun s i => redS i s) l s.

Fixpoint okL (LL : list (list InstructionI)) (s : st) : Prop :=
  match LL with [] => True | l :: r => ok_redS l s /\ okL r (fredS l s) end.

Lemma stepsEcZ_I addr m w (l : list InstructionI) : forall s P,
  stepsEcZ addr m w (map IInstruction l) s P = steps (map IInstruction l) s P.
Proof.
  induction l as [|i r IH]; intros s P; [reflexivity|].
  cbn [map stepsEcZ steps]. f_equal. apply functional_extensionality. intro s1. apply IH.
Qed.

Lemma stepsSegsCZ_I_app addr (LL : list (Memory.Mem.mem * W * list InstructionI)) (R : list segc) :
  forall s P, okL (map snd LL) s ->
  stepsSegsCZ addr (toSegs LL ++ R) s P = stepsSegsCZ addr R (fredS (concat (map snd LL)) s) P.
Proof.
  induction LL as [|[[m w] l] r IH]; intros s P Hok; [reflexivity|].
  cbn [map concat toSegs app stepsSegsCZ fst snd] in *. destruct Hok as (Hl & Hr).
  rewrite stepsEcZ_I, (steps_redS l s _ Hl). cbv beta.
  change (fold_left (fun s i => redS i s) l s) with (fredS l s).
  unfold toSegs in IH.
  rewrite (IH (fredS l s) P Hr). unfold fredS at 2 3. rewrite fold_left_app. reflexivity.
Qed.

(** Le [pc] après des instructions sans saut. *)
Definition okpc (i : InstructionI) : Prop :=
  match i with
  | Addi _ _ _ | Decode.Add _ _ _ | Auipc _ _ => rf i
  | Sw _ _ _ | Lbu _ _ _ => True
  | _ => False
  end.

Fixpoint all_okpc (l : list InstructionI) : Prop :=
  match l with [] => True | i :: r => okpc i /\ all_okpc r end.

Lemma pc_redS i s a : okpc i -> pc s = ZToReg a -> pc (redS i s) = ZToReg (a + 4).
Proof.
  intros H Hpc. destruct i; try contradiction; cbn [redS].
  - unfold lbst. rewrite pc_adv, pc_setr, Hpc. apply zadd_zreg.
  - exact (red_pc _ _ _ H Hpc).
  - exact (red_pc _ _ _ H Hpc).
  - exact (swst_pc _ _ _ _ _ Hpc).
  - exact (red_pc _ _ _ H Hpc).
Qed.

Lemma pc_fold_redS (l : list InstructionI) : forall s a, all_okpc l -> pc s = ZToReg a ->
  pc (fredS l s) = ZToReg (a + 4 * Z.of_nat (length l)).
Proof.
  induction l as [|i r IH]; intros s a H Hpc.
  - cbn. rewrite Z.add_0_r. exact Hpc.
  - cbn [all_okpc] in H. destruct H as (Hi & Hr).
    unfold fredS. cbn [fold_left]. fold (fredS r (redS i s)).
    rewrite (IH _ _ Hr (pc_redS i s a Hi Hpc)). cbn [length]. f_equal. lia.
Qed.

Lemma ok_nj (l : list InstructionI) s : (forall i, In i l -> match i with Jal _ _ => False | Addi _ _ _ | Decode.Add _ _ _ | Auipc _ _ | Sw _ _ _ | Lbu _ _ _ => True | _ => False end) ->
  ok_redS l s.
Proof.
  revert s. induction l as [|i r IH]; intros s H; [exact I|].
  cbn [ok_redS]. split.
  - assert (Hi := H i (or_introl eq_refl)). destruct i; cbn [okI]; try exact I; contradiction.
  - apply IH. intros j Hj. exact (H j (or_intror Hj)).
Qed.

Definition LIa : list (list InstructionI) :=
  [[Addi 30 2 0; Addi 2 2 (-16); Sw 2 30 0]; [Sw 2 1 4]; []; [Sw 2 8 8]; [Addi 8 0 0]; []; [Addi 10 0 0];
   [Auipc 11 0; Addi 11 11 108]; [Add 13 11 8]; [Lbu 11 13 0]].

Definition LI0 : list (list InstructionI) := LIa ++ [[Jal 1 44]].

Lemma okL_app A B s : okL (A ++ B) s <-> okL A s /\ okL B (fredS (concat A) s).
Proof.
  revert s. induction A as [|l r IH]; intros s; cbn [okL app concat].
  - split; [intros H; exact (conj I H) | intros (_ & H); exact H].
  - rewrite IH. unfold fredS. rewrite fold_left_app. tauto.
Qed.

Lemma okL_LI0 s : pc s = ZToReg 0x2018 -> okL LI0 s.
Proof.
  intros Hpc. unfold LI0. apply okL_app. split.
  - unfold LIa. cbn [okL]. repeat (split; [apply ok_nj; intros i Hi; cbn [In] in Hi; repeat (destruct Hi as [<-|Hi]; [exact I|]); contradiction|]). exact I.
  - cbn [okL]. split; [|exact I]. cbn [ok_redS]. split; [|exact I].
    cbn [okI].
    assert (Hp : pc (fredS (concat LIa) s) = ZToReg (0x2018 + 4 * Z.of_nat (length (concat LIa)))).
    { apply pc_fold_redS; [|exact Hpc]. unfold LIa. cbn [concat app all_okpc okpc rf]. repeat split; lia. }
    cbn [length concat app] in Hp. rewrite Hp.
    unfold fredS in *. rewrite zadd_zreg, unsigned_zreg.
    cbn [length concat app Z.of_nat].
    vm_compute. reflexivity.
Qed.

Print Assumptions stepsSegsCZ_I_app.
Print Assumptions pc_fold_redS.
Print Assumptions okL_LI0.
