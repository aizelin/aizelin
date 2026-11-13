(** * T8 : [EcallLink] (b), invariant de code le long d'un segment — étape 1

    DÉMONTRÉ (cette étape).
    - [invalidate_keep] : une adresse de [xAddrs] hors de l'intervalle écrit reste dans
      [invalidateWrittenXAddrs n x xAddrs].

    - [CodeX Code b] : toutes les adresses du code sont dans [getXAddrs b].
    - [interpret_X] : pour chacune des six primitives de [ia] (garde [Grd Dom], [Dom] disjoint du code), si
      [interpret_action a b Q] tient, alors [interpret_action a b (Q /\ CodeX Code)] tient.  Seules les écritures
      changent les [xAddrs] ([invalidate_keep]).

    NON FAIT : [run1_restriction_code] (conservation de [CodeX] par [run1] avec [run1_restriction]), puis le segment
    par récurrence. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Word.Bitwidth.
Require Import riscv.Utility.Utility riscv.Utility.Words32Naive riscv.Utility.MkMachineWidth.
Require Import coqutil.Map.Interface coqutil.Byte.
Require Import riscv.Spec.Decode riscv.Spec.Primitives riscv.Spec.Machine riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO.
Require Import t8.T8Validate t8.T8Sim t8.T8Real.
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

  (** Les adresses du code restent exécutables. *)
  Definition CodeX (Code : W -> Prop) (b : RM) : Prop := forall a, Code a -> In a (getXAddrs b).

  (** Si l'interprétation réelle d'une primitive de [ia] satisfait [Q], elle satisfait aussi [Q /\ CodeX Code] : seules les
      écritures changent les [xAddrs], et leurs octets sont dans [Dom], disjoint du code. *)
  Lemma interpret_X Dom Code (a : @riscv_primitive 32 _) s (b : RM) P Q :
    CodeX Code b -> (forall x, Dom x -> ~ Code x) -> Grd Dom a -> ia a s P ->
    interpret_action a b Q (fun _ => False) ->
    interpret_action a b (fun v b' => Q v b' /\ CodeX Code b') (fun _ => False).
  Proof.
    intros HC Hnd G Hia H. destruct b as [bregs bpc bnpc bmem bxa blog btr]. destruct a; try (cbn [ia] in Hia; contradiction); cbn [Grd] in G.
    all: first
      [ (cbn [interpret_action] in *; split; [exact H | intros a0 Hc; cbn; exact (HC a0 Hc)])
      | (cbn [interpret_action] in *; destruct H as (HF & H); split; [exact HF|];
         cbn [getMem] in H |- *;
         match type of H with context [Memory.load_Z ?m ?a 1] => destruct (Memory.load_Z m a 1) as [zz|] end;
         cbn in H |- *; unfold nonmem_load in *;
         [ split; [exact H | intros a0 Hc; cbn; exact (HC a0 Hc)]
         | destruct H as (H1 & H2 & H3 & H4); refine (conj H1 (conj H2 (conj H3 _))); intros v0 Hv0;
           split; [exact (H4 v0 Hv0) | intros a0 Hc; cbn; exact (HC a0 Hc)] ])
      | (destruct G as (_ & Hd);
         cbn [interpret_action] in *; unfold MinimalMMIO.store in H |- *; unfold nonmem_store in *;
         cbn [getMem] in H |- *;
         match type of H with context [riscv.Platform.Memory.store_bytes 4 ?m ?a ?v] => destruct (riscv.Platform.Memory.store_bytes 4 m a v) as [mm|] end;
         [ refine (conj H _); intros a0 Hc; cbn [getXAddrs withXAddrs withMem];
           apply invalidate_keep; [exact (HC a0 Hc)|]; intros i Hi E; apply (Hnd _ (Hd i Hi)); rewrite <- E; exact Hc
         | destruct H as (H1 & H2 & H3); refine (conj H1 (conj H2 (conj H3 _)));
           intros a0 Hc; cbn [getXAddrs withXAddrs withLogItem];
           apply invalidate_keep; [exact (HC a0 Hc)|]; intros i Hi E; apply (Hnd _ (Hd i Hi)); rewrite <- E; exact Hc ]) ].
  Qed.
End LinkSeg.

Print Assumptions interpret_X.
