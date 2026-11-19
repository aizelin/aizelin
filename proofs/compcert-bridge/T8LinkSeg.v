(** * T8 : [EcallLink] (b), invariant de code le long d'un segment — étape 1

    DÉMONTRÉ (cette étape).
    - [invalidate_keep] : une adresse de [xAddrs] hors de l'intervalle écrit reste dans
      [invalidateWrittenXAddrs n x xAddrs].

    - [CodeX CB b] ([CB : W -> byte -> Prop], octets du code) : chaque adresse de code est dans [getXAddrs b] et la
      mémoire réelle y porte l'octet voulu ; [codeX_store] / [codeX_nostore] : une écriture de 4 octets dans [Wr] disjoint
      du code conserve [CodeX] ([store_bytes_other], T8StoreOther.v).
    - [GrdS Wr a] : garde des écritures (les quatre octets de tout [StoreWord] sont dans [Wr], zone inscriptible disjointe
      du code) ; [iaGS Dom Wr] = [iaG Dom] plus [GrdS Wr] ; [stepGS].  [Dom] peut contenir le code (lecture de rodata).
    - [interpret_X] : pour chacune des six primitives de [ia], si [GrdS Wr a], [Wr] disjoint du code et
      [interpret_action a b Q] tient, alors [interpret_action a b (Q /\ CodeX CB)] tient.  Seules les écritures
      changent les [xAddrs] ([invalidate_keep]).
    - [run_restriction_X], [cycle_restriction_X], [run1_restriction_code] : [run_restriction], [cycle_restriction] et
      [run1_restriction] (T8Real.v) avec, en plus dans la postcondition, [CodeX CB] (le code reste exécutable), sous
      [iaGS] / [stepGS] au lieu de [iaG] / [stepG].

    NON FAIT : [stepGS] / [LeakOKS] par forme : T8LinkSegG.v.  Le segment par récurrence (trois pas du crt0 compris), avec
    [Wr := OwnSt c] fourni par [WConfined] (T8ConfW.v), et le corollaire qui tire [load_Z] des octets de [CodeX]. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import coqutil.Map.Interface coqutil.Byte.
Require Import riscv.Utility.Monads riscv.Utility.FreeMonad.
Require Import riscv.Spec.ExecuteI riscv.Spec.LeakageOfInstr riscv.Platform.Run.
Require Import riscv.Spec.Decode riscv.Spec.Primitives riscv.Spec.Machine riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO.
Require Import t8.T8Validate t8.T8Sim t8.T8Real t8.T8StoreOther.
Import ListNotations.
Local Open Scope Z_scope.

Lemma removeXAddr_in (x a : W) (l : list W) : In a l -> a <> x -> In a (removeXAddr x l).
Proof.
  intros H N. unfold removeXAddr. apply filter_In. split; [exact H|].
  destruct (Zmod.eqb x a) eqn:E; [|reflexivity]. apply Zmod.eqb_eq in E. subst. contradiction.
Qed.

Lemma invalidate_keep (a : W) (l : list W) :
  forall n (x : W), In a l ->
  (forall i, (i < n)%nat -> a <> Zmod.add x (bits.of_Z 32 (Z.of_nat i))) -> In a (invalidateWrittenXAddrs n x l).
Proof.
  induction n as [|n IH]; intros x H Hn.
  - exact H.
  - cbn [invalidateWrittenXAddrs]. apply removeXAddr_in.
    + apply IH; [exact H|]. intros i Hi E. apply (Hn (S i) ltac:(lia)).
      rewrite E. rewrite Nat2Z.inj_succ, <- Z.add_1_l. rewrite Zmod.of_Z_add.
      rewrite Zmod.add_assoc. f_equal.
    + intros E. apply (Hn 0%nat ltac:(lia)). rewrite E. cbn [Z.of_nat]. rewrite Zmod.of_Z_0, Zmod.add_0_r. reflexivity.
Qed.

Print Assumptions invalidate_keep.

Section LinkSeg.
  Context {Mem: map.map W byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {Mem_ok: map.ok Mem} {Regs_ok: map.ok Regs}.
  Local Notation RM := (@RiscvMachine 32 Regs Mem _).

  (** Garde des écritures : les quatre octets de tout [StoreWord] sont dans [Wr] (zone inscriptible, disjointe du code). *)
  Definition GrdS (Wr : W -> Prop) (a : @riscv_primitive 32 _) : Prop :=
    match a with
    | StoreWord c x _ => forall i, (i < 4)%nat -> Wr (Zmod.add x (bits.of_Z 32 (Z.of_nat i)))
    | _ => True
    end.

  Definition iaGS (Dom Wr : W -> Prop) (a : @riscv_primitive 32 _) (s : st) (P : primitive_result a -> st -> Prop) : Prop :=
    Grd Dom a /\ GrdS Wr a /\ ia a s P.

  Definition stepGS (Dom Wr : W -> Prop) (i : InstructionI) (s : st) (P : st -> Prop) : Prop :=
    free.interp (iaGS Dom Wr) (@ExecuteI.execute M W _ _ _ _ i) (start s) (fun _ s1 => P (fin s1)).

  (** Les adresses du code restent exécutables. *)
  Definition CodeX (CB : W -> byte -> Prop) (b : RM) : Prop :=
    forall a y, CB a y -> In a (getXAddrs b) /\ map.get (getMem b) a = Some y.

  Lemma codeX_store (b : RM) CB Wr (x : W) mm v :
    riscv.Platform.Memory.store_bytes 4 (getMem b) x v = Some mm -> CodeX CB b ->
    (forall i, (i < 4)%nat -> Wr (Zmod.add x (bits.of_Z 32 (Z.of_nat i)))) ->
    (forall x0, Wr x0 -> forall y, ~ CB x0 y) ->
    forall a y, CB a y -> In a (invalidateWrittenXAddrs 4 x (getXAddrs b)) /\ map.get mm a = Some y.
  Proof.
    intros Hs HC Hd Hnd a y Hc.
    assert (Hn : forall i, (i < 4)%nat -> a <> Zmod.add x (bits.of_Z 32 (Z.of_nat i))).
    { intros i Hi E. exact (Hnd _ (Hd i Hi) y (eq_ind _ (fun t => CB t y) Hc _ E)). }
    destruct (HC a y Hc) as (H1 & H2). split.
    - exact (invalidate_keep a _ 4 x H1 Hn).
    - rewrite (store_bytes_other _ _ _ _ _ Hs Hn). exact H2.
  Qed.

  Lemma codeX_nostore (b : RM) CB Wr (x : W) :
    CodeX CB b ->
    (forall i, (i < 4)%nat -> Wr (Zmod.add x (bits.of_Z 32 (Z.of_nat i)))) ->
    (forall x0, Wr x0 -> forall y, ~ CB x0 y) ->
    forall a y, CB a y -> In a (invalidateWrittenXAddrs 4 x (getXAddrs b)) /\ map.get (getMem b) a = Some y.
  Proof.
    intros HC Hd Hnd a y Hc.
    assert (Hn : forall i, (i < 4)%nat -> a <> Zmod.add x (bits.of_Z 32 (Z.of_nat i))).
    { intros i Hi E. exact (Hnd _ (Hd i Hi) y (eq_ind _ (fun t => CB t y) Hc _ E)). }
    destruct (HC a y Hc) as (H1 & H2). split; [exact (invalidate_keep a _ 4 x H1 Hn) | exact H2].
  Qed.

  (** Si l'interprétation réelle d'une primitive de [ia] satisfait [Q], elle satisfait aussi [Q /\ CodeX CB] : seules les
      écritures changent les [xAddrs], et leurs octets sont dans [Dom], disjoint du code. *)
  Lemma interpret_X Wr CB (a : @riscv_primitive 32 _) s (b : RM) P Q :
    CodeX CB b -> (forall x, Wr x -> forall y, ~ CB x y) -> GrdS Wr a -> ia a s P ->
    interpret_action a b Q (fun _ => False) ->
    interpret_action a b (fun v b' => Q v b' /\ CodeX CB b') (fun _ => False).
  Proof.
    intros HC Hnd G Hia H. destruct b as [bregs bpc bnpc bmem bxa blog btr]. destruct a; try (cbn [ia] in Hia; contradiction); cbn [GrdS] in G.
    all: first
      [ (cbn [interpret_action] in *; split; [exact H | intros a0 y Hc; cbn; exact (HC a0 y Hc)])
      | (cbn [interpret_action] in *; destruct H as (HF & H); split; [exact HF|];
         cbn [getMem] in H |- *;
         match type of H with context [Memory.load_Z ?m ?a 1] => destruct (Memory.load_Z m a 1) as [zz|] end;
         cbn in H |- *; unfold nonmem_load in *;
         [ split; [exact H | intros a0 y Hc; cbn; exact (HC a0 y Hc)]
         | destruct H as (H1 & H2 & H3 & H4); refine (conj H1 (conj H2 (conj H3 _))); intros v0 Hv0;
           split; [exact (H4 v0 Hv0) | intros a0 y Hc; cbn; exact (HC a0 y Hc)] ])
      | (pose proof G as Hd;
         cbn [interpret_action] in *; unfold MinimalMMIO.store in H |- *; unfold nonmem_store in *;
         cbn [getMem] in H |- *;
         match type of H with context [riscv.Platform.Memory.store_bytes 4 ?m ?a ?v] => destruct (riscv.Platform.Memory.store_bytes 4 m a v) as [mm|] eqn:Esb end;
         [ refine (conj H _); intros a0 y Hc; cbn [getXAddrs getMem withXAddrs withMem];
           exact (codeX_store (mkRiscvMachine bregs bpc bnpc bmem bxa blog btr) CB Wr _ _ _ Esb HC Hd Hnd a0 y Hc)
         | destruct H as (H1 & H2 & H3); refine (conj H1 (conj H2 (conj H3 _)));
           intros a0 y Hc; cbn [getXAddrs getMem withXAddrs withLogItem];
           exact (codeX_nostore (mkRiscvMachine bregs bpc bnpc bmem bxa blog btr) CB Wr _ HC Hd Hnd a0 y Hc) ]) ].
  Qed.

  Theorem run_restriction_X Dom Wr CB T (m: free.free (@riscv_primitive 32 _) (@primitive_result 32 _) T) :
    (forall x, Wr x -> forall y, ~ CB x y) ->
    forall s (b: RM) P, Rm Dom s b -> CodeX CB b -> free.interp (iaGS Dom Wr) m s P ->
    free.interpret interpret_action m b (fun v b' => (exists s', Rm Dom s' b' /\ P v s') /\ CodeX CB b') (fun _ => False).
  Proof.
    induction m as [a k IH | x]; intros Hnd s b P R HC Hi.
    - rewrite free.interp_act in Hi. destruct Hi as (G & GS & H).
      rewrite free.interpret_act.
      eapply interpret_action_weaken_post; [| |eapply interpret_X; [exact HC | exact Hnd | exact GS | exact H | eapply ia_restriction; [exact R | exact G | exact H]]].
      + intros r b' ((s' & R' & Hp) & HC'). exact (IH r Hnd s' b' P R' HC' Hp).
      + intros b' [].
    - rewrite free.interp_ret in Hi. rewrite free.interpret_ret. exact (conj (ex_intro _ s (conj R Hi)) HC).
  Qed.

  Lemma CodeX_leak CB (b : RM) e : CodeX CB b -> CodeX CB (withLeakageEvent e b).
  Proof. destruct b. intros H. exact H. Qed.

  Theorem cycle_restriction_X Dom Wr CB i s (b: RM) P :
    (forall x, Wr x -> forall y, ~ CB x y) -> Rc Dom s b -> CodeX CB b -> stepGS Dom Wr i s P ->
    free.interpret interpret_action
      (free.bind (@ExecuteI.execute M W _ _ _ _ i) (fun _ => (Machine.endCycleNormal : M unit)))
      b (fun _ b' => (exists s', Rc Dom s' b' /\ P s') /\ CodeX CB b') (fun _ => False).
  Proof.
    intros Hnd R HC H.
    apply (proj2 (free.interpret_bind interpret_action interpret_action_weaken_post _ _ _ _ _)).
    eapply (free.interpret_weaken_post interpret_action interpret_action_weaken_post _ _
              (fun v b1 => (exists s1, Rm Dom s1 b1 /\ P (fin s1)) /\ CodeX CB b1) _ (fun _ => False) (fun _ => False));
      [ | intros; assumption | exact (run_restriction_X Dom Wr CB _ _ Hnd (start s) b _ R HC H) ].
    intros v b1 ((s1 & R1 & HP) & HC1).
    destruct b1 as [bregs bpc bnpc bmem bxa blog btr].
    destruct R1 as (R1 & R2 & R3 & R4 & R5). cbn [getRegs getPc getNextPc getMem] in R1, R2, R3, R4, R5.
    cbn [Machine.endCycleNormal free.interpret free.interpret_fix free.interpret_body interpret_action].
    refine (conj _ _).
    - exists (fin s1). split; [|exact HP].
      unfold Rc, Rm. unfold MinimalMMIO.updatePc. cbn [getRegs getPc getNextPc getMem withPc withNextPc start fin regs pc npc].
      refine (conj _ (conj _ (conj _ (conj _ _)))).
      + intros r Hr. exact (R1 r Hr).
      + exact R3.
      + rewrite R3. reflexivity.
      + intros a. exact (R4 a).
      + exact R5.
    - intros a0 y Hc. unfold MinimalMMIO.updatePc. cbn. exact (HC1 a0 y Hc).
  Qed.

  Theorem run1_restriction_code Dom Wr CB i (w: W) s (b: RM) P :
    (forall x, Wr x -> forall y, ~ CB x y) -> CodeX CB b ->
    Rc Dom s b ->
    decode RV32IM (Zmod.unsigned w) = IInstruction i ->
    coqutil.Map.Memory.load_Z (getMem b) (getPc b) 4 = Some (Zmod.unsigned w) ->
    isXAddr4 (getPc b) (getXAddrs b) ->
    free.interp (iaGS Dom Wr) (leakage_of_instr (Machine.getRegister : Z -> M W) (IInstruction i)) (start s) (fun _ s1 => s1 = start s) ->
    stepGS Dom Wr i s P ->
    free.interpret interpret_action (riscv.Platform.Run.run1 RV32IM : M unit) b
      (fun _ b' => (exists s', Rc Dom s' b' /\ P s') /\ CodeX CB b') (fun _ => False).
  Proof.
    intros Hnd HC R Hdec HL HX Hleak Hstep.
    pose proof R as R0. pose proof HC as HC0.
    destruct b as [bregs bpc bnpc bmem bxa blog btr].
    unfold riscv.Platform.Run.run1. cbn [free.interpret free.interpret_fix free.interpret_body interpret_action].
    cbn [getPc getXAddrs getMem withLeakageEvent] in *.
    split; [intros _; exact HX|].
    match goal with |- context [coqutil.Map.Memory.load_Z ?m ?a 4] => assert (E: coqutil.Map.Memory.load_Z m a 4 = Some (Zmod.unsigned w)) by exact HL; rewrite E end.
    rewrite Zmod.of_Z_unsigned. cbn [free.bind]. rewrite Hdec.
    apply (proj2 (free.interpret_bind interpret_action interpret_action_weaken_post _ _ _ _ _)).
    eapply (free.interpret_weaken_post interpret_action interpret_action_weaken_post _ _
              (fun v b1 => (exists s1, Rm Dom s1 b1 /\ s1 = start s) /\ CodeX CB b1) _ (fun _ => False) (fun _ => False));
      [ | intros; assumption | exact (run_restriction_X Dom Wr CB _ _ Hnd (start s) _ _ (Rm_leak Dom (start s) _ _ R0) (CodeX_leak CB _ _ HC0) Hleak) ].
    intros ev b1 ((s1 & R1 & ->) & HC1).
    cbn [free.interpret free.interpret_fix free.interpret_body interpret_action].
    exact (cycle_restriction_X Dom Wr CB i s _ P Hnd (Rm_leak Dom (start s) b1 ev R1) (CodeX_leak CB b1 ev HC1) Hstep).
  Qed.
End LinkSeg.

Print Assumptions interpret_X.
Print Assumptions run_restriction_X.
Print Assumptions cycle_restriction_X.
Print Assumptions run1_restriction_code.
