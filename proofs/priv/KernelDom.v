(** * T14 lot 5.4 : le domaine de la mémoire ne change jamais.

    [DomB mem0 b] : la mémoire de [b] a le même domaine que [mem0].  Aucune action de la spécification ne le change :
    un rangement n'écrit que des octets déjà présents ([Memory.store_bytes_preserves_domain]), un accès à une adresse
    hors mémoire est un accès MMIO (il ajoute un événement au journal) ou une faute.  [sat_dom] : conservé par tout pas
    de la spécification privilégiée (même schéma que [KernelUnch.sat_unch]). *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Tactics.Tactics.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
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
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelConf.
Import ListNotations.

Local Open Scope Z_scope.


Section Dom.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem} {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  Definition DomB (mem0: Mem) (b: RiscvMachine) : Prop := map.same_domain mem0 (getMem b).

  Lemma store_dom mem0 n c a v (mach: RiscvMachine) Q :
    DomB mem0 mach -> MinimalMMIO.store n c a v mach Q ->
    MinimalMMIO.store n c a v mach (fun m => Q m /\ DomB mem0 m).
  Proof.
    intros Hu H. unfold MinimalMMIO.store in *.
    destruct (Memory.store_bytes n (getMem mach) a v) as [m'|] eqn:E.
    - split; [exact H|]. destruct mach as [regs pc npc mem xa lg tr]. cbn in *.
      exact (map.same_domain_trans _ _ _ Hu (Memory.store_bytes_preserves_domain n _ _ _ _ E)).
    - unfold MinimalMMIO.nonmem_store in *. destruct H as (A & B & C). refine (conj A (conj B (conj C _))).
      destruct mach as [regs pc npc mem xa lg tr]. cbn in *. exact Hu.
  Qed.

  Lemma interpret_action_dom mem0 a (b: RiscvMachine) postF postA :
    DomB mem0 b -> MinimalMMIO.interpret_action a b postF postA ->
    MinimalMMIO.interpret_action a b (fun r b' => postF r b' /\ DomB mem0 b') (fun b' => postA b' /\ DomB mem0 b').
  Proof.
    intros Hu H. destruct a; cbn [MinimalMMIO.interpret_action] in H |- *;
      try solve [ exact (store_dom mem0 _ _ _ _ b _ Hu H) ];
      try solve [ destruct b; exact (conj H Hu) ];
      try solve [ destruct H as [Hx H]; split; [exact Hx|]; destruct (Memory.load_Z _ _ _);
                  [ destruct b; exact (conj H Hu)
                  | cbv [MinimalMMIO.nonmem_load] in H |- *; destruct H as (A & B & C & D);
                    refine (conj A (conj B (conj C _))); intros v' Hv; destruct b; exact (conj (D v' Hv) Hu) ] ];
      try solve [ contradiction ].
  Qed.

  Definition Dom (mem0: Mem) (s: MPrivMachine) : Prop := DomB mem0 (getMachine (mpbase s)).

  Lemma interpret_priv_dom mem0 a (s: PrivMachine) postF postA :
    DomB mem0 (pbase s) -> interpret_priv a s postF postA ->
    interpret_priv a s (fun r s' => postF r s' /\ DomB mem0 (pbase s')) (fun s' => postA s' /\ DomB mem0 (pbase s')).
  Proof.
    intros Hu H. destruct s as [b cs md]. cbn [pbase] in Hu.
    destruct a; cbn [interpret_priv pcsrs pmode pbase] in H |- *;
      try first
        [ (destruct (regs_get cs _); [ exact (conj H Hu) | contradiction ])
        | (destruct (regs_set cs _ _); [ exact (conj H Hu) | contradiction ])
        | (destruct H as [Hok H]; refine (conj Hok (conj H _)); destruct b; exact Hu)
        | (destruct (pmp_gate _ cs md _ _ _);
           [ (eapply interpret_action_weaken_post; [ | | exact (interpret_action_dom mem0 _ _ _ _ Hu H) ];
              [ intros r b' [Hp Hb]; exact (conj Hp Hb) | intros b' [Hp Hb]; exact (conj Hp Hb) ])
           | (refine (conj H _); destruct b; exact Hu) ])
        | exact (conj H Hu)
        | (eapply interpret_action_weaken_post; [ | | exact (interpret_action_dom mem0 _ _ _ _ Hu H) ];
           [ intros r b' [Hp Hb]; exact (conj Hp Hb) | intros b' [Hp Hb]; exact (conj Hp Hb) ]) ].
  Qed.

  Lemma sat_dom {A} mem0 (m: M A) :
    forall (s: MPrivMachine) (PF: A -> MPrivMachine -> Prop) PA,
    Dom mem0 s -> mcomp_sat_priv m s PF PA ->
    mcomp_sat_priv m s (fun r s' => PF r s' /\ Dom mem0 s') (fun s' => PA s' /\ Dom mem0 s').
  Proof.
    induction m as [a k IH | x]; intros s PF PA Hu H.
    - cbv [mcomp_sat_priv free.interpret] in H |- *.
      cbn [free.interpret_fix free.interpret_body] in H |- *.
      cbv [interp_action_priv] in H |- *.
      eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact (interpret_priv_dom mem0 _ (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) _ _ Hu H) ].
      + intros r p (Hp & Hb). exact (IH r (rewrap a s p) PF PA Hb Hp).
      + intros p (Hp & Hb). exact (conj Hp Hb).
    - exact (conj H Hu).
  Qed.
End Dom.
