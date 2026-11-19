(** * T8 (point (c) d'EcallLink) : un segment d'instructions entières est déterministe sur la machine réelle

    Récurrence sur la liste [l] d'instructions de [T8Link.steps] à partir de [T8LinkDetR.det_run1].
    [runN n] : [n] cycles [run1] à la suite.  [segOK Dom l s b P] : les hypothèses de [det_run1] à chaque pas, rédigées
    par continuation (l'état réel intermédiaire est l'unique résultat [b1] du [run1] précédent) :
    - [CodeAt b i] : le mot au [pc] de la machine réelle est l'encodage d'une instruction entière décodée en [i], et son
      adresse est exécutable ;
    - [LeakOK Dom i (start s)] : le programme de fuite ne lit que des registres ;
    - [stepG Dom i s ...] : le pas réduit sous gardes, dont la postcondition est la suite du segment.

    DÉMONTRÉ : [det_seg] : sous [Rc Dom s b] et [segOK Dom l s b P], [runN (length l)] est déterministe sur la machine réelle
    (au sens de [det_run]) et son unique résultat [b'] est en relation [Rc] avec un état réduit qui vérifie [P] ;
    [seg_interpret_unique] : toute postcondition atteinte par [interpret (runN n) b] est celle de ce résultat. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Memory.
Require Import riscv.Utility.Utility riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import riscv.Spec.Decode riscv.Spec.Machine riscv.Spec.ExecuteI riscv.Spec.Primitives.
Require Import riscv.Spec.LeakageOfInstr riscv.Platform.Run.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO riscv.Platform.Memory.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Link t8.T8Real t8.T8LinkDet t8.T8LinkDetM t8.T8LinkDetR.
Import ListNotations.
Local Open Scope Z_scope.

Section DetS.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation RM := (@RiscvMachine 32 Regs Mem _).

  Fixpoint runN (n: nat) : M unit :=
    match n with
    | O => free.ret tt
    | S k => free.bind (riscv.Platform.Run.run1 RV32IM : M unit) (fun _ => runN k)
    end.

  Definition CodeAt (b: RM) (i: InstructionI) : Prop :=
    exists w: W, decode RV32IM (Zmod.unsigned w) = IInstruction i /\
      coqutil.Map.Memory.load_Z (getMem b) (getPc b) 4 = Some (Zmod.unsigned w) /\
      isXAddr4 (getPc b) (getXAddrs b).

  Fixpoint segOK (Dom: W -> Prop) (l: list Instruction) (s: st) (b: RM) (P: st -> Prop) {struct l} : Prop :=
    match l with
    | [] => P s
    | IInstruction i :: r =>
        CodeAt b i /\ LeakOK Dom i (start s) /\
        stepG Dom i s (fun s1 => forall b1, det_run (fun a s => interpret_action a s) (riscv.Platform.Run.run1 RV32IM : M unit) b tt b1 ->
                                  Rc Dom s1 b1 -> segOK Dom r s1 b1 P)
    | _ :: _ => False
    end.

  Theorem det_seg Dom l :
    forall s (b: RM) P, Rc Dom s b -> segOK Dom l s b P ->
    exists b', det_run (fun a s => interpret_action a s) (runN (length l)) b tt b' /\
      exists s', Rc Dom s' b' /\ P s'.
  Proof.
    induction l as [|ins r IH]; intros s b P R H.
    - exists b. split; [cbn; split; reflexivity | exists s; split; [exact R | exact H]].
    - destruct ins as [i| | | | | | | | | ]; try (cbn [segOK] in H; contradiction).
      cbn [segOK] in H. destruct H as ((w & Hdec & HL & HX) & Hleak & Hstep).
      destruct (det_run1 Dom i w s b _ R Hdec HL HX Hleak Hstep) as (b1 & Hd & s1 & R1 & Hnext).
      destruct (IH s1 b1 P R1 (Hnext b1 Hd R1)) as (b' & Hd' & s' & R' & HP).
      exists b'. split; [|exists s'; split; assumption].
      cbn [length runN]. apply det_run_bind. exists tt, b1. split; assumption.
  Qed.

  Corollary seg_interpret_unique Dom l s (b: RM) P :
    Rc Dom s b -> segOK Dom l s b P ->
    exists b', (forall postF postA, free.interpret (fun a s => interpret_action a s) (runN (length l)) b postF postA <-> postF tt b') /\
      exists s', Rc Dom s' b' /\ P s'.
  Proof.
    intros R H. destruct (det_seg Dom l s b P R H) as (b' & Hd & Hs).
    exists b'. split; [|exact Hs]. intros postF postA. exact (det_interpret _ _ b tt b' Hd postF postA).
  Qed.
End DetS.

Print Assumptions det_seg.
Print Assumptions seg_interpret_unique.
