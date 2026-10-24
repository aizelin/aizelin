(** * A5 (ii) : un pas [run1] dont l'instruction lue n'écrit pas [mie] garde [mtie]/[msie].

    [FetchOK s] : si le pc de [s] est une adresse exécutable, les quatre octets à cette adresse sont en mémoire et
    ne décodent pas en une écriture du CSR [mie] ([MieW]).  [run1_irq] : alors toute issue du pas (normale ou trap,
    faute PMP du fetch comprise) a les mêmes [mtie]/[msie] que [s]. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Tactics.Tactics.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.LeakageOfInstr.
Require Import riscv.Utility.Monads. Import MonadNotations.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelIrq.
Import ListNotations.

Local Open Scope Z_scope.

Section IrqRun.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation M := (free action result).

  Definition FetchOK (s: MPrivMachine) : Prop :=
    let m := getMachine (mpbase s) in
    isXAddr4 (RiscvMachine.getPc m) (RiscvMachine.getXAddrs m) ->
    exists v, Memory.load_bytes 4 (RiscvMachine.getMem m) (RiscvMachine.getPc m) = Some v /\
              ~ MieW (decode RV32IM (Zmod.unsigned v)).

  Lemma sat_act {A} a (k: _ -> M A) s PF PA :
    mcomp_sat_priv (free.act a k) s PF PA = interp_action_priv a s (fun r s' => mcomp_sat_priv (k r) s' PF PA) PA.
  Proof. reflexivity. Qed.

  Lemma NoF_rest (v: bits (8 * Z.of_nat 4)) :
    ~ MieW (decode RV32IM (Zmod.unsigned v)) ->
    NoF (leakage_event <- leakage_of_instr getRegister (decode RV32IM (Zmod.unsigned v));
         leakEvent leakage_event;; execute (decode RV32IM (Zmod.unsigned v));; endCycleNormal : M unit).
  Proof.
    intros Hm. apply NoF_Bind; [apply NoF_leakage | intros le].
    apply NoF_Bind; [ cbv [leakEvent MetricMaterializeWithLeakage]; cbn [NoF fst snd okP]; split; [exact I | intros; exact I] | intros _ ].
    apply NoF_Bind; [ exact (NoF_execute _ Hm) | intros _ ].
    cbv [endCycleNormal MetricMaterialize]. cbn [NoF fst snd okP]. split; [exact I | intros; exact I].
  Qed.

  Theorem run1_irq (s: MPrivMachine) (P: MPrivMachine -> Prop) :
    FetchOK s -> sat_step (run1 RV32IM : M unit) s P -> sat_step (run1 RV32IM : M unit) s (fun s' => P s' /\ Same s s').
  Proof.
    intros Hf H. destruct s as [ [ [regs pc npc mem xa lg tr] mc] cs md].
    cbv [FetchOK] in Hf. cbn [mpbase getMachine RiscvMachine.getPc RiscvMachine.getXAddrs RiscvMachine.getMem] in Hf.
    unfold sat_step in *. cbv [run1] in H |- *.
    cbv [Bind free.Monad_free getPC leakEvent loadWord MetricMaterialize MetricMaterializeWithLeakage RVP] in H |- *.
    cbn [free.bind] in H |- *.
    rewrite sat_act in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv interpret_action snd pbase] in H |- *.
    rewrite sat_act in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv interpret_action snd pbase] in H |- *.
    cbv [Machine.loadWord MetricMaterialize] in H |- *. cbn [free.bind getPc getMachine mpbase] in H |- *.
    rewrite sat_act in H |- *. cbv [interp_action_priv] in H |- *. cbn [interpret_priv snd pbase pcsrs pmode] in H |- *.
    destruct (pmp_gate _ _ _ _ _ _).
    - cbn [interpret_action] in H |- *. destruct H as [Hx Hl].
      cbn [rewrap mpbase getMachine getMetrics withBase pbase RiscvMachine.withLeakageEvent RiscvMachine.getXAddrs
           RiscvMachine.getMem RiscvMachine.getPc] in Hx, Hl |- *.
      split; [exact Hx|].
      destruct (Hf (Hx eq_refl)) as (v & Hv & Hm).
      rewrite Hv in Hl |- *.
      pose proof (sat_irq _ _ _ _ (NoF_rest v Hm) Hl) as Hs.
      exact Hs.
    - split; [exact H|]. split; reflexivity.
  Qed.
End IrqRun.
