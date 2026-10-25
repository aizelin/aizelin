(** * A5 (ii) : les octets exécutables n'ont pas changé depuis le départ.

    [Unch mem0 xa0 s] : les adresses exécutables de [s] sont parmi [xa0] et leurs octets sont ceux de [mem0].
    Riscv-coq retire de la liste des adresses exécutables tout octet écrit ; donc [Unch] est conservé par tout pas
    ([sat_unch]) : un rangement ne touche que des octets qu'il retire de la liste. *)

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

Section Unch.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem} {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  Lemma inv_not_written n : forall (a: word) (xa : list word) b,
    In b (invalidateWrittenXAddrs n a xa) -> forall i, (i < n)%nat -> b <> Zmod.add a (bits.of_Z width (Z.of_nat i)).
  Proof.
    induction n as [|n IH]; intros a xa b H i Hi; [lia|].
    cbn [invalidateWrittenXAddrs] in H. unfold removeXAddr in H. apply filter_In in H as [H1 H2].
    destruct i as [|j].
    - intros E. rewrite (add_zero (Registers := Registers) (Hw := Hw) a) in E. subst b.
      rewrite (proj2 (Zmod.eqb_eq a a) eq_refl) in H2. discriminate H2.
    - intros E. apply (IH _ _ _ H1 j ltac:(lia)). rewrite E. symmetry. exact (add_succ (Registers := Registers) (Hw := Hw) a j).
  Qed.

  Lemma inv_not_inwin n (a: word) xa x : In x (invalidateWrittenXAddrs n a xa) -> ~ inwin a x n.
  Proof.
    intros H Hw'. unfold inwin in Hw'.
    pose proof (bits.unsigned_range (Zmod.sub x a) ltac:(subst width; lia)) as R.
    apply (inv_not_written n a xa x H (Z.to_nat (Zmod.unsigned (Zmod.sub x a)))); [lia|].
    rewrite Z2Nat.id by lia.
    apply Zmod.unsigned_inj. rewrite Zmod.unsigned_add, bits.unsigned_of_Z, Zmod.unsigned_sub.
    pose proof (bits.unsigned_range x ltac:(subst width; lia)) as Rx.
    pose proof (bits.unsigned_range a ltac:(subst width; lia)) as Ra.
    subst width. change (2 ^ 32) with 4294967296 in *. Z.div_mod_to_equations. lia.
  Qed.

  Definition UnchB (mem0: Mem) (xa0: XAddrs) (b: RiscvMachine) : Prop :=
    (forall x, In x (getXAddrs b) -> In x xa0) /\ (forall x, In x (getXAddrs b) -> map.get (getMem b) x = map.get mem0 x).

  Lemma UnchB_inv mem0 xa0 (b: RiscvMachine) n a :
    UnchB mem0 xa0 b -> UnchB mem0 xa0 (withXAddrs (invalidateWrittenXAddrs n a (getXAddrs b)) b).
  Proof.
    destruct b. intros [H1 H2]. cbn in *. split; intros x Hx; [ exact (H1 x (inv_sub _ _ _ _ Hx)) | exact (H2 x (inv_sub _ _ _ _ Hx)) ].
  Qed.

  Lemma store_unch mem0 xa0 n c a v (mach: RiscvMachine) Q :
    UnchB mem0 xa0 mach -> MinimalMMIO.store n c a v mach Q ->
    MinimalMMIO.store n c a v mach (fun m => Q m /\ UnchB mem0 xa0 m).
  Proof.
    intros Hu H. unfold MinimalMMIO.store in *.
    destruct (Memory.store_bytes n (getMem mach) a v) as [m'|] eqn:E.
    - split; [exact H|]. destruct mach as [regs pc npc mem xa lg tr]. destruct Hu as [H1 H2]. cbn in *.
      split; intros x Hx.
      + exact (H1 x (inv_sub _ _ _ _ Hx)).
      + cbn [RiscvMachine.getMem RiscvMachine.getXAddrs getMem getXAddrs] in *. rewrite (store_bytes_other (Hw := Hw) n _ _ a v x E (inv_not_inwin n a xa x Hx)). exact (H2 x (inv_sub _ _ _ _ Hx)).
    - unfold MinimalMMIO.nonmem_store in *. destruct H as (A & B & C). refine (conj A (conj B (conj C _))).
      destruct mach as [regs pc npc mem xa lg tr]. destruct Hu as [H1 H2]. cbn in *.
      split; intros x Hx; [ exact (H1 x (inv_sub _ _ _ _ Hx)) | exact (H2 x (inv_sub _ _ _ _ Hx)) ].
  Qed.

  Lemma interpret_action_unch mem0 xa0 a (b: RiscvMachine) postF postA :
    UnchB mem0 xa0 b -> MinimalMMIO.interpret_action a b postF postA ->
    MinimalMMIO.interpret_action a b (fun r b' => postF r b' /\ UnchB mem0 xa0 b') (fun b' => postA b' /\ UnchB mem0 xa0 b').
  Proof.
    intros Hu H. destruct a; cbn [MinimalMMIO.interpret_action] in H |- *;
      try solve [ exact (store_unch mem0 xa0 _ _ _ _ b _ Hu H) ];
      try solve [ destruct b; exact (conj H Hu) ];
      try solve [ destruct H as [Hx H]; split; [exact Hx|]; destruct (Memory.load_Z _ _ _);
                  [ destruct b; exact (conj H Hu)
                  | cbv [MinimalMMIO.nonmem_load] in H |- *; destruct H as (A & B & C & D);
                    refine (conj A (conj B (conj C _))); intros v' Hv; destruct b; exact (conj (D v' Hv) Hu) ] ];
      try solve [ contradiction ].
  Qed.

  Definition Unch (mem0: Mem) (xa0: XAddrs) (s: MPrivMachine) : Prop := UnchB mem0 xa0 (getMachine (mpbase s)).

  Lemma interpret_priv_unch mem0 xa0 a (s: PrivMachine) postF postA :
    UnchB mem0 xa0 (pbase s) -> interpret_priv a s postF postA ->
    interpret_priv a s (fun r s' => postF r s' /\ UnchB mem0 xa0 (pbase s')) (fun s' => postA s' /\ UnchB mem0 xa0 (pbase s')).
  Proof.
    intros Hu H. destruct s as [b cs md]. cbn [pbase] in Hu.
    destruct a; cbn [interpret_priv pcsrs pmode pbase] in H |- *;
      try first
        [ (destruct (regs_get cs _); [ exact (conj H Hu) | contradiction ])
        | (destruct (regs_set cs _ _); [ exact (conj H Hu) | contradiction ])
        | (destruct H as [Hok H]; refine (conj Hok (conj H _)); destruct b; exact Hu)
        | (destruct (pmp_gate _ cs md _ _ _);
           [ (eapply interpret_action_weaken_post; [ | | exact (interpret_action_unch mem0 xa0 _ _ _ _ Hu H) ];
              [ intros r b' [Hp Hb]; exact (conj Hp Hb) | intros b' [Hp Hb]; exact (conj Hp Hb) ])
           | (refine (conj H _); destruct b; exact Hu) ])
        | exact (conj H Hu)
        | (eapply interpret_action_weaken_post; [ | | exact (interpret_action_unch mem0 xa0 _ _ _ _ Hu H) ];
           [ intros r b' [Hp Hb]; exact (conj Hp Hb) | intros b' [Hp Hb]; exact (conj Hp Hb) ]) ].
  Qed.

  Lemma sat_unch {A} mem0 xa0 (m: M A) :
    forall (s: MPrivMachine) (PF: A -> MPrivMachine -> Prop) PA,
    Unch mem0 xa0 s -> mcomp_sat_priv m s PF PA ->
    mcomp_sat_priv m s (fun r s' => PF r s' /\ Unch mem0 xa0 s') (fun s' => PA s' /\ Unch mem0 xa0 s').
  Proof.
    induction m as [a k IH | x]; intros s PF PA Hu H.
    - cbv [mcomp_sat_priv free.interpret] in H |- *.
      cbn [free.interpret_fix free.interpret_body] in H |- *.
      cbv [interp_action_priv] in H |- *.
      eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact (interpret_priv_unch mem0 xa0 _ (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) _ _ Hu H) ].
      + intros r p (Hp & Hb). exact (IH r (rewrap a s p) PF PA Hb Hp).
      + intros p (Hp & Hb). exact (conj Hp Hb).
    - exact (conj H Hu).
  Qed.
End Unch.
