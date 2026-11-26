(** * Non-interférence d'une phase utilisateur vis-à-vis de la mémoire hors de sa région (iso-lectures-fetch).

    [Acc cs x] : l'octet [x] est dans une fenêtre qu'un accès (chargement, rangement ou fetch) permis par la PMP en mode U
    peut toucher.  [OkQ Q m] : le calcul [m] de la monade libre n'appelle, en mode U, ni [SetPrivMode] ni une
    primitive non gardée par la PMP (double mot, mémoire virtuelle) ; [GetPrivMode] n'y est suivi que de sa branche
    mode U ; [EndCycleEarly] termine le calcul.  [sat_ni] : si deux états ne diffèrent que par la mémoire hors de
    [Acc], toute issue du calcul sur l'un a une issue du même genre sur l'autre, avec les mêmes registres, le même pc,
    le même journal et les mêmes CSR, et une mémoire qui ne diffère encore que hors de [Acc]. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Tactics.Tactics.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.CSR riscv.Spec.LeakageOfInstr.
Require Import riscv.Spec.ExecuteI riscv.Spec.ExecuteM riscv.Spec.ExecuteCSR.
Require riscv.Spec.CSRSpec riscv.Spec.CSRGetSet.
Require Import riscv.Utility.Monads.
Require Import riscv.Spec.CSRField.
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
Require Import riscv.Proofs.VerifyDecode riscv.Platform.Run.
Require Import processor.PmpSpec processor.PrivPlatform processor.CsrSpec processor.KernelConf processor.KernelPhase processor.KernelUSys processor.KernelUProd processor.KernelPmpProc.
Require Import coqutil.Map.Memory coqutil.Word.LittleEndianList coqutil.Map.OfListWord.
Import ListNotations.

Local Open Scope Z_scope.

Section NI.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem} {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.
  Local Notation M := (free action result).

  (** Primitives admises : tout sauf [SetPrivMode], [GetPrivMode] et [EndCycleEarly] (traités à part), les accès
      de double mot et ceux de source [VirtualMemory], que la PMP ne garde pas. *)
  Definition srcok (s: SourceType) : Prop := match s with VirtualMemory => False | _ => True end.
  Definition okP (p: riscv_primitive) : Prop :=
    match p with
    | GetPrivMode | SetPrivMode _ | EndCycleEarly _ | LoadDouble _ _ | StoreDouble _ _ _ => False
    | LoadByte s _ | LoadHalf s _ | LoadWord s _ | StoreByte s _ _ | StoreHalf s _ _ | StoreWord s _ _ => srcok s
    | SetCSRField (CSRField.PMPCfg0 | CSRField.PMPAddr0 | CSRField.PMPAddr1 | CSRField.PMPAddr2 | CSRField.PMPAddr3) _ => False
    | _ => True
    end.

  Inductive OkQ {A: Type} (Q: A -> Prop) : M A -> Prop :=
  | OQ_ret x : Q x -> OkQ Q (free.ret x)
  | OQ_act f p (k: primitive_result p -> M A) : okP p -> (forall r, OkQ Q (k r)) -> OkQ Q (free.act (f, p) k)
  | OQ_mode f (k: PrivMode -> M A) : OkQ Q (k User) -> OkQ Q (free.act (f, GetPrivMode) k)
  | OQ_end f e (k: primitive_result (EndCycleEarly e) -> M A) : OkQ Q (free.act (f, EndCycleEarly e) k).

  Lemma OkQ_mono {A} (Q Q': A -> Prop) (m: M A) : (forall x, Q x -> Q' x) -> OkQ Q m -> OkQ Q' m.
  Proof.
    intros HQ H. induction H as [x Hx | f p k Hp Hk IH | f k Hk IH | f e k].
    - exact (OQ_ret _ _ (HQ _ Hx)).
    - exact (OQ_act _ _ _ _ Hp IH).
    - exact (OQ_mode _ _ _ IH).
    - exact (OQ_end _ _ _ _).
  Qed.

  Lemma OkQ_bind {A B} (Q1: A -> Prop) (Q2: B -> Prop) (m: M A) (k: A -> M B) :
    OkQ Q1 m -> (forall x, Q1 x -> OkQ Q2 (k x)) -> OkQ Q2 (Bind m k).
  Proof.
    intros Hm Hk. induction Hm as [x Hx | f p k0 Hp Hk0 IH | f k0 Hk0 IH | f e k0].
    - exact (Hk x Hx).
    - cbn [Bind free.Monad_free]. cbv [free.bind]. cbn. exact (OQ_act _ _ _ _ Hp IH).
    - cbn [Bind free.Monad_free]. cbv [free.bind]. cbn. exact (OQ_mode _ _ _ IH).
    - cbn [Bind free.Monad_free]. cbv [free.bind]. cbn. exact (OQ_end _ _ _ _).
  Qed.

  Local Notation OK := (OkQ (fun _ => True)).

  Lemma OK_bind {A B} (m: M A) (k: A -> M B) : OK m -> (forall x, OK (k x)) -> OK (Bind m k).
  Proof. intros Hm Hk. exact (OkQ_bind _ _ m k Hm (fun x _ => Hk x)). Qed.

  Lemma OK_if {A} (b: bool) (x y: M A) : OK x -> OK y -> OK (if b then x else y).
  Proof. destruct b; auto. Qed.

  Lemma OK_when (b: bool) (m: M unit) : OK m -> OK (when b m).
  Proof. intros H. destruct b; [exact H | exact (OQ_ret _ _ I)]. Qed.

  Lemma OK_ret {A} (x: A) : OK (Return x : M A).
  Proof. exact (OQ_ret _ _ I). Qed.

  Ltac leaf_ := cbv [MetricMaterialize]; cbn [fst snd]; apply OQ_act; [exact I | intros; apply OQ_ret; exact I].
  Lemma OK_getReg (r: Register) : OK (getRegister r : M word).
  Proof. cbv [getRegister]. leaf_. Qed.
  Lemma OK_setReg (r: Register) (x: word) : OK (setRegister r x : M unit).
  Proof. cbv [setRegister]. leaf_. Qed.
  Lemma OK_getPC : OK (getPC : M word).
  Proof. cbv [getPC]. leaf_. Qed.
  Lemma OK_setPC (a: word) : OK (setPC a : M unit).
  Proof. cbv [setPC]. leaf_. Qed.
  Lemma OK_getF (f: CSRField) : OK (getCSRField f : M Z).
  Proof. cbv [getCSRField]. leaf_. Qed.
  Lemma OK_getXLEN : OK (getXLEN : M Z).
  Proof.
    cbv [getXLEN]. apply OK_bind; [apply OK_getF | intros mxl].
    repeat first [ apply OK_if | apply OK_ret ].
  Qed.
  Lemma OK_endEarly {A} : forall Q, OkQ Q (endCycleEarly A : M A).
  Proof. intros Q. cbv [endCycleEarly MetricMaterialize]. cbn [fst snd]. apply OQ_end. Qed.
  Lemma OK_getPriv_bind {A} (k: PrivMode -> M A) Q : OkQ Q (k User) -> OkQ Q (Bind getPrivMode k).
  Proof.
    intros H. cbv [getPrivMode MetricMaterialize Bind free.Monad_free]. cbn [fst snd]. cbv [free.bind]. cbn.
    apply OQ_mode. cbn. exact H.
  Qed.

  Ltac unfold_prims := cbv [Bind Return free.Monad_free when raiseException raiseExceptionWithInfo translate DefaultRiscvState
      getRegister setRegister loadByte loadHalf loadWord loadDouble storeByte storeHalf storeWord storeDouble getPC setPC
      getCSRField setCSRField getPrivMode setPrivMode endCycleEarly endCycleNormal makeReservation clearReservation
      checkReservation MetricMaterialize fence getXLEN]; cbn [free.bind].

  Ltac okt :=
    repeat first
      [ exact (OQ_ret _ _ I)
      | apply OQ_end
      | (apply OQ_mode; cbn)
      | (apply OQ_act; [ exact I | intro ])
      | progress cbn [free.bind]
      | apply OK_if
      | (apply OK_bind; [ | intro ])
      | progress cbn beta iota zeta
      | destruct_one_match ].

  Lemma OK_getCSR (c: CSR) : OK (CSRSpec.getCSR c : M word).
  Proof. destruct c; cbv [CSRSpec.getCSR CSRGetSet.getCSR CSRGetSet.getCSR_SStatus]; unfold_prims; okt. Qed.
  Lemma OK_getCSR2 (c: CSR) : OK (CSRGetSet.getCSR c : M Z).
  Proof. destruct c; cbv [CSRGetSet.getCSR CSRGetSet.getCSR_SStatus]; unfold_prims; okt. Qed.
  Definition pmpc (c: CSR) : bool :=
    match c with CSR.PMPCfg0 | CSR.PMPAddr0 | CSR.PMPAddr1 | CSR.PMPAddr2 | CSR.PMPAddr3 => true | _ => false end.

  Lemma OK_setCSR (c: CSR) (v: word) : pmpc c = false -> OK (CSRSpec.setCSR c v : M unit).
  Proof. intros Hp. destruct c; try discriminate Hp; cbv [CSRSpec.setCSR CSRGetSet.setCSR CSRGetSet.setCSR_SStatus]; unfold_prims; okt. Qed.

  Ltac okc :=
    repeat first
      [ exact (OQ_ret _ _ I)
      | apply OQ_end
      | (apply OQ_mode; cbn)
      | (apply OQ_act; [ exact I | intro ])
      | progress cbn [free.bind]
      | (lazymatch goal with
         | |- OkQ _ (free.bind (CSRSpec.getCSR _) _) => apply OK_bind; [ apply OK_getCSR | intro ]
         | |- OkQ _ (free.bind (CSRGetSet.getCSR _) _) => apply OK_bind; [ apply OK_getCSR2 | intro ]
         | |- OkQ _ (free.bind (CSRSpec.setCSR _ _) _) => apply OK_bind; [ apply OK_setCSR; assumption | intro ]
         | |- OkQ _ (CSRSpec.setCSR _ _) => apply OK_setCSR; assumption
         | |- OkQ _ (CSRSpec.getCSR _) => apply OK_getCSR
         end)
      | apply OK_if
      | (apply OK_bind; [ | intro ])
      | progress cbn beta iota zeta
      | destruct_one_match ].

  Lemma lookup_pmp (x: Z) : pmpc (lookupCSR x) = true -> Utility.bitSlice x 8 10 = 3.
  Proof.
    unfold lookupCSR. intros H.
    repeat match type of H with
           | context [Z.eqb x ?k] => destruct (Z.eqb_spec x k); [ subst; first [ vm_compute; reflexivity | discriminate H ] | ]
           end.
    discriminate H.
  Qed.

  Definition ctor32 (ins: Instruction) : Prop :=
    match ins with IInstruction _ | MInstruction _ | CSRInstruction _ | InvalidInstruction _ => True | _ => False end.

  Lemma OK_execute (ins: Instruction) : ctor32 ins -> OK (Execute.execute ins : M unit).
  Proof.
    intros H. destruct ins as [i|i|i|i|i|i|i|i|ci|i]; cbn [Execute.execute]; cbn in H; try contradiction.
    - destruct i; cbn [ExecuteI.execute]; unfold_prims; okt.
    - destruct i; cbn [ExecuteM.execute]; unfold_prims; okt.
    - destruct ci as [ | | | | | |  rs1 rs2 | rd rs1 csr12 | rd rs1 csr12 | rd rs1 csr12 | rd zimm csr12 | rd zimm csr12 | rd zimm csr12 | ];
        cbn [ExecuteCSR.execute]; cbv [ExecuteCSR.checkPermissions]; unfold_prims.
      1-7: okc.
      1-6: destruct (pmpc (lookupCSR csr12)) eqn:Hp;
        [ pose proof (lookup_pmp csr12 Hp) as Hs; rewrite Hs; okc | okc ].
      okc.
    - unfold_prims; okc.
  Qed.


  (** ** Régions accessibles et équivalence des machines *)
  Definition Acc (cs: PrivRegs) (x: word) : Prop :=
    exists (at_: AccessType) (a: word) (n: nat), (n = 1 \/ n = 2 \/ n = 4)%nat /\
      pmp_okR cs User at_ (regToZ_unsigned a) (Z.of_nat n) = true /\ inwin a x n.

  Definition BEq (cs: PrivRegs) (b1 b2: RiscvMachine) : Prop :=
    match b1, b2 with
    | mkRiscvMachine r1 p1 n1 m1 x1 l1 t1, mkRiscvMachine r2 p2 n2 m2 x2 l2 t2 =>
        r1 = r2 /\ p1 = p2 /\ n1 = n2 /\ x1 = x2 /\ l1 = l2 /\ t1 = t2 /\
        forall x, Acc cs x -> map.get m1 x = map.get m2 x
    end.

  Lemma BEq_refl cs b : BEq cs b b.
  Proof. destruct b. cbn. repeat split; reflexivity. Qed.

  (** ** La mémoire : chargement et rangement ne dépendent que de leur fenêtre *)
  Lemma footprint_inwin (a x: word) n i :
    (n <= 8)%nat -> (i < n)%nat -> x = Zmod.add a (bits.of_Z width (Z.of_nat i)) -> inwin a x n.
  Proof.
    intros Hn Hi E. unfold inwin.
    destruct (Z_lt_dec (Zmod.unsigned (Zmod.sub x a)) (Z.of_nat n)) as [H | H]; [exact H|].
    exfalso. assert (Hs: Z.of_nat n <= 2 ^ width) by (rewrite Hw; change (2 ^ 32) with 4294967296; lia).
    exact (not_inwin_footprint (Hw := Hw) a x n Hs H i Hi E).
  Qed.

  Lemma cload_ext n (m1 m2: Mem) (a: word) :
    (n <= 8)%nat -> (forall x, inwin a x n -> map.get m1 x = map.get m2 x) ->
    coqutil.Map.Memory.load_bytes m1 a n = coqutil.Map.Memory.load_bytes m2 a n.
  Proof.
    intros Hn H. unfold coqutil.Map.Memory.load_bytes. f_equal.
    apply List.map_ext_in. intros x Hx.
    unfold coqutil.Map.Memory.footprint in Hx. apply List.in_map_iff in Hx as (i & Ex & Hi).
    apply List.in_seq in Hi. apply H. exact (footprint_inwin a x n i Hn ltac:(lia) (eq_sym Ex)).
  Qed.

  Lemma load_ext n (m1 m2: Mem) (a: word) :
    (n <= 8)%nat -> (forall x, inwin a x n -> map.get m1 x = map.get m2 x) ->
    Memory.load_bytes n m1 a = Memory.load_bytes n m2 a.
  Proof.
    intros Hn H. unfold coqutil.Map.Memory.load_Z. rewrite (cload_ext n m1 m2 a Hn H). reflexivity.
  Qed.

  Lemma store_ext n (m1 m2 m1': Mem) (a: word) (v: bits (8 * Z.of_nat n)) (P: word -> Prop) :
    (n <= 8)%nat -> (forall x, inwin a x n -> map.get m1 x = map.get m2 x) ->
    (forall x, P x -> map.get m1 x = map.get m2 x) ->
    Memory.store_bytes n m1 a v = Some m1' ->
    exists m2', Memory.store_bytes n m2 a v = Some m2' /\ (forall x, P x -> map.get m1' x = map.get m2' x).
  Proof.
    intros Hn Hw1 HP Hs. unfold Memory.store_bytes, coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes in *.
    rewrite LittleEndianList.length_le_split in *.
    destruct (coqutil.Map.Memory.load_bytes m1 a n) eqn:E1; [|discriminate].
    rewrite (cload_ext n m1 m2 a Hn Hw1) in E1. rewrite E1. injection Hs as <-.
    eexists. split; [reflexivity|]. intros x Hx. unfold coqutil.Map.Memory.unchecked_store_bytes.
    rewrite !map.get_putmany_dec. destruct (map.get (map.of_list_word_at a _) x); [reflexivity | exact (HP x Hx)].
  Qed.

  Lemma store_ext_none n (m1 m2: Mem) (a: word) (v: bits (8 * Z.of_nat n)) :
    (n <= 8)%nat -> (forall x, inwin a x n -> map.get m1 x = map.get m2 x) ->
    Memory.store_bytes n m1 a v = None -> Memory.store_bytes n m2 a v = None.
  Proof.
    intros Hn Hw1 Hs. unfold Memory.store_bytes, coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes in *.
    rewrite LittleEndianList.length_le_split in *.
    rewrite <- (cload_ext n m1 m2 a Hn Hw1). destruct (coqutil.Map.Memory.load_bytes m1 a n); [discriminate | reflexivity].
  Qed.

  (** ** Une primitive de la plateforme de base *)
  Definition fp (cs: PrivRegs) (p: riscv_primitive) : Prop :=
    match p with
    | LoadByte _ a | StoreByte _ a _ => forall x, inwin a x 1 -> Acc cs x
    | LoadHalf _ a | StoreHalf _ a _ => forall x, inwin a x 2 -> Acc cs x
    | LoadWord _ a | StoreWord _ a _ => forall x, inwin a x 4 -> Acc cs x
    | _ => True
    end.

  Lemma BEq_withRegs cs b1 b2 r : BEq cs b1 b2 -> BEq cs (withRegs r b1) (withRegs r b2).
  Proof. destruct b1, b2. cbn. intros (<- & <- & <- & <- & <- & <- & H). repeat split; auto. Qed.
  Lemma BEq_withNextPc cs b1 b2 r : BEq cs b1 b2 -> BEq cs (withNextPc r b1) (withNextPc r b2).
  Proof. destruct b1, b2. cbn. intros (<- & <- & <- & <- & <- & <- & H). repeat split; auto. Qed.
  Lemma BEq_updatePc cs b1 b2 : BEq cs b1 b2 -> BEq cs (updatePc b1) (updatePc b2).
  Proof. destruct b1, b2. cbn. intros (<- & <- & <- & <- & <- & <- & H). repeat split; auto. Qed.
  Lemma BEq_withLeak cs b1 b2 e : BEq cs b1 b2 -> BEq cs (withLeakageEvent e b1) (withLeakageEvent e b2).
  Proof. destruct b1, b2. cbn. intros (<- & <- & <- & <- & <- & <- & H). repeat split; auto. Qed.
  Lemma BEq_withLog cs b1 b2 e : BEq cs b1 b2 -> BEq cs (withLogItem e b1) (withLogItem e b2).
  Proof. destruct b1, b2. cbn. intros (<- & <- & <- & <- & <- & <- & H). repeat split; auto. Qed.
  Lemma BEq_regs cs b1 b2 : BEq cs b1 b2 -> getRegs b1 = getRegs b2.
  Proof. destruct b1, b2. cbn. intros (<- & _). reflexivity. Qed.
  Lemma BEq_pc cs b1 b2 : BEq cs b1 b2 -> getPc b1 = getPc b2.
  Proof. destruct b1, b2. cbn. intros (_ & <- & _). reflexivity. Qed.
  Lemma BEq_npc cs b1 b2 : BEq cs b1 b2 -> getNextPc b1 = getNextPc b2.
  Proof. destruct b1, b2. cbn. intros (_ & _ & <- & _). reflexivity. Qed.
  Lemma BEq_xa cs b1 b2 : BEq cs b1 b2 -> getXAddrs b1 = getXAddrs b2.
  Proof. destruct b1, b2. cbn. intros (_ & _ & _ & <- & _). reflexivity. Qed.
  Lemma BEq_log cs b1 b2 : BEq cs b1 b2 -> getLog b1 = getLog b2.
  Proof. destruct b1, b2. cbn. intros (_ & _ & _ & _ & <- & _). reflexivity. Qed.
  Lemma BEq_mem cs b1 b2 : BEq cs b1 b2 -> forall x, Acc cs x -> map.get (getMem b1) x = map.get (getMem b2) x.
  Proof. destruct b1, b2. cbn. intros (_ & _ & _ & _ & _ & _ & H). exact H. Qed.

  Lemma BEq_withMemXa cs b1 b2 m1 m2 n a :
    BEq cs b1 b2 -> (forall x, Acc cs x -> map.get m1 x = map.get m2 x) ->
    BEq cs (withXAddrs (invalidateWrittenXAddrs n a (getXAddrs b1)) (withMem m1 b1))
           (withXAddrs (invalidateWrittenXAddrs n a (getXAddrs b2)) (withMem m2 b2)).
  Proof. destruct b1, b2. cbn. intros (<- & <- & <- & <- & <- & <- & H) Hm. repeat split; auto. Qed.

  Lemma load_ni cs n ctxid (a: word) b1 b2 (PF: bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
    (n <= 8)%nat -> (forall x, inwin a x n -> Acc cs x) -> BEq cs b1 b2 ->
    ((ctxid = Fetch -> isXAddr4 a (getXAddrs b1)) /\
       match Memory.load_bytes n (getMem b1) a with
       | Some v => PF v b1 | None => MinimalMMIO.nonmem_load n ctxid a b1 PF end) ->
    ((ctxid = Fetch -> isXAddr4 a (getXAddrs b2)) /\
       match Memory.load_bytes n (getMem b2) a with
       | Some v => exists b1', PF v b1' /\ BEq cs b1' b2
       | None => MinimalMMIO.nonmem_load n ctxid a b2 (fun v b' => exists b1', PF v b1' /\ BEq cs b1' b') end).
  Proof.
    intros Hn Hfp HB [Hx H]. rewrite <- (BEq_xa _ _ _ HB). refine (conj Hx _).
    rewrite <- (load_ext n (getMem b1) (getMem b2) a Hn (fun x Hin => BEq_mem _ _ _ HB x (Hfp x Hin))).
    destruct (Memory.load_bytes n (getMem b1) a) as [v|].
    - exists b1. exact (conj H HB).
    - unfold MinimalMMIO.nonmem_load in *. destruct H as (A & B & C & D).
      rewrite <- (BEq_log _ _ _ HB). refine (conj A (conj B (conj C _))).
      intros v Hv. exists (withLogItem (mmioLoadEvent a v) b1). exact (conj (D v Hv) (BEq_withLog _ _ _ _ HB)).
  Qed.

  Lemma BEq_xaLog cs b1 b2 n a e :
    BEq cs b1 b2 -> BEq cs (withXAddrs (invalidateWrittenXAddrs n a (getXAddrs b1)) (withLogItem e b1))
                           (withXAddrs (invalidateWrittenXAddrs n a (getXAddrs b2)) (withLogItem e b2)).
  Proof. destruct b1, b2. cbn. intros (<- & <- & <- & <- & <- & <- & H). repeat split; auto. Qed.

  Lemma store_ni cs n ctxid (a: word) v b1 b2 (PF: RiscvMachine -> Prop) :
    (n <= 8)%nat -> (forall x, inwin a x n -> Acc cs x) -> BEq cs b1 b2 ->
    MinimalMMIO.store n ctxid a v b1 PF ->
    MinimalMMIO.store n ctxid a v b2 (fun b' => exists b1', PF b1' /\ BEq cs b1' b').
  Proof.
    intros Hn Hfp HB H. unfold MinimalMMIO.store in *.
    pose proof (fun x Hin => BEq_mem _ _ _ HB x (Hfp x Hin)) as Hw1.
    destruct (Memory.store_bytes n (getMem b1) a v) as [m1|] eqn:E1.
    - destruct (store_ext n _ (getMem b2) m1 a v (Acc cs) Hn Hw1 (BEq_mem _ _ _ HB) E1) as (m2 & E2 & Hm).
      rewrite E2. eexists. split; [exact H|]. exact (BEq_withMemXa _ _ _ _ _ _ _ HB Hm).
    - rewrite (store_ext_none n _ (getMem b2) a v Hn Hw1 E1).
      unfold MinimalMMIO.nonmem_store in *. destruct H as (A & B & C).
      refine (conj A (conj B _)). eexists. split; [exact C|]. exact (BEq_xaLog _ _ _ _ _ _ HB).
  Qed.

  Lemma interpret_action_ni cs p b1 b2 PF PA :
    okP p -> fp cs p -> BEq cs b1 b2 ->
    MinimalMMIO.interpret_action p b1 PF PA ->
    MinimalMMIO.interpret_action p b2 (fun r b' => exists b1', PF r b1' /\ BEq cs b1' b')
                                      (fun b' => exists b1', PA b1' /\ BEq cs b1' b').
  Proof.
    intros Hok Hfp HB H.
    pose proof (BEq_regs _ _ _ HB) as ER. pose proof (BEq_pc _ _ _ HB) as EP.
    destruct p; cbn [okP fp MinimalMMIO.interpret_action] in *; try contradiction.
    - rewrite ?ER in H. exists b1. exact (conj H HB).
    - rewrite ?ER in H. eexists. split; [exact H|]. apply BEq_withRegs. exact HB.
    - exact (load_ni cs 1 _ _ _ _ _ ltac:(lia) Hfp HB H).
    - exact (load_ni cs 2 _ _ _ _ _ ltac:(lia) Hfp HB H).
    - exact (load_ni cs 4 _ _ _ _ _ ltac:(lia) Hfp HB H).
    - exact (store_ni cs 1 _ _ _ _ _ _ ltac:(lia) Hfp HB H).
    - exact (store_ni cs 2 _ _ _ _ _ _ ltac:(lia) Hfp HB H).
    - exact (store_ni cs 4 _ _ _ _ _ _ ltac:(lia) Hfp HB H).
    - eexists. split; [exact H|]. apply BEq_withLeak. exact HB.
    - rewrite ?EP in H. exists b1. exact (conj H HB).
    - eexists. split; [exact H|]. apply BEq_withNextPc. exact HB.
    - rewrite ?EP in H. eexists. split; [exact H|]. apply BEq_withNextPc. exact HB.
    - eexists. split; [exact H|]. apply BEq_updatePc. exact HB.
  Qed.

  (** ** Les registres de la PMP ne changent pas, donc la région accessible non plus *)
  Definition pmpsame (c c0: PrivRegs) : Prop :=
    r_pmpcfg0 c = r_pmpcfg0 c0 /\ r_pmpaddr0 c = r_pmpaddr0 c0 /\ r_pmpaddr1 c = r_pmpaddr1 c0 /\
    r_pmpaddr2 c = r_pmpaddr2 c0 /\ r_pmpaddr3 c = r_pmpaddr3 c0.

  Lemma pmpsame_refl c : pmpsame c c.
  Proof. repeat split; reflexivity. Qed.
  Lemma pmpsame_trans c c1 c0 : pmpsame c c1 -> pmpsame c1 c0 -> pmpsame c c0.
  Proof. intros (A1&A2&A3&A4&A5) (B1&B2&B3&B4&B5). repeat split; congruence. Qed.

  Lemma pmpsame_okR c c0 at_ a n : pmpsame c c0 -> pmp_okR c User at_ a n = pmp_okR c0 User at_ a n.
  Proof. intros (A1&A2&A3&A4&A5). unfold pmp_okR. rewrite A1, A2, A3, A4, A5. reflexivity. Qed.

  Definition npmpf (f: CSRField) : Prop :=
    match f with CSRField.PMPCfg0 | CSRField.PMPAddr0 | CSRField.PMPAddr1 | CSRField.PMPAddr2 | CSRField.PMPAddr3 => False | _ => True end.

  Lemma regs_set_pmp r f v r' : npmpf f -> regs_set r f v = Some r' -> pmpsame r' r.
  Proof.
    intros Hf E. destruct f; cbn [npmpf] in Hf; try contradiction; cbn [regs_set] in E;
      first [ (destruct (frozen_field _); [ injection E as <-; apply pmpsame_refl | discriminate E ])
            | (injection E as <-; cbv [set_mscratch set_mepc set_mtval set_mtvb set_mtvm set_mcc set_mci set_mie set_mpie set_mpp
                 set_mtie set_msie set_meie set_msip set_tw set_mprv]; repeat destruct_one_match; repeat split; reflexivity) ].
  Qed.

  Lemma pmpsame_trap_final md r r0 : pmpsame r r0 -> pmpsame (trap_final md r) r0.
  Proof. intros H. exact H. Qed.
  Lemma pmpsame_fault_final md pc addr cause r r0 : pmpsame r r0 -> pmpsame (pmp_fault_final md pc addr cause r) r0.
  Proof. intros H. exact H. Qed.

  Lemma gate_acc cs cs0 src (a: word) n :
    pmpsame cs cs0 -> srcok src -> (n = 1 \/ n = 2 \/ n = 4)%nat ->
    forall at_, (match src with Fetch => pmp_okR cs User at_ (regToZ_unsigned a) (Z.of_nat n) = true
                 | _ => pmp_gate src cs User at_ (regToZ_unsigned a) (Z.of_nat n) = true end) ->
    forall x, inwin a x n -> Acc cs0 x.
  Proof.
    intros Hs Hsrc Hn at_ Hg x Hx. exists at_, a, n. refine (conj Hn (conj _ Hx)).
    rewrite <- (pmpsame_okR _ _ _ _ _ Hs).
    destruct src; cbn in Hsrc; try contradiction; cbn in Hg; first [ exact Hg | (cbv [pmp_gate] in Hg; rewrite data_mode_U in Hg; exact Hg) ].
  Qed.

  (** ** Un pas de la plateforme privilégiée *)
  Definition PRel (cs0: PrivRegs) (s1 s2: PrivMachine) : Prop :=
    pcsrs s1 = pcsrs s2 /\ pmode s1 = pmode s2 /\ pmpsame (pcsrs s1) cs0 /\ BEq cs0 (pbase s1) (pbase s2).

  Definition okA (p: riscv_primitive) : Prop := match p with GetPrivMode | EndCycleEarly _ => True | _ => okP p end.

  Lemma def_ni cs0 a b1 b2 c m PF PA :
    okP a -> fp cs0 a -> BEq cs0 b1 b2 -> pmpsame c cs0 ->
    MinimalMMIO.interpret_action a b1 (fun r b => PF r (mkPrivMachine b c m)) (fun b => PA (mkPrivMachine b c m)) ->
    MinimalMMIO.interpret_action a b2
      (fun r b => exists t1, PF r t1 /\ PRel cs0 t1 (mkPrivMachine b c m) /\ pmode t1 = m)
      (fun b => exists t1, PA t1 /\ PRel cs0 t1 (mkPrivMachine b c m)).
  Proof.
    intros Hok Hfp HB Hs H.
    pose proof (interpret_action_ni cs0 a b1 b2 _ _ Hok Hfp HB H) as H1.
    eapply MinimalMMIO.interpret_action_weaken_post; [ | | exact H1 ].
    - intros r b (b1' & Hp & Hb). exists (mkPrivMachine b1' c m). exact (conj Hp (conj (conj eq_refl (conj eq_refl (conj Hs Hb))) eq_refl)).
    - intros b (b1' & Hp & Hb). exists (mkPrivMachine b1' c m). exact (conj Hp (conj eq_refl (conj eq_refl (conj Hs Hb)))).
  Qed.

  Lemma gated_ni cs0 (P: riscv_primitive) src at_ (a: word) (n: nat) b1 b2 c PF PA :
    srcok src -> (n = 1 \/ n = 2 \/ n = 4)%nat -> okP P -> ((forall x, inwin a x n -> Acc cs0 x) -> fp cs0 P) ->
    BEq cs0 b1 b2 -> pmpsame c cs0 ->
    (if pmp_gate src c User at_ (regToZ_unsigned a) (Z.of_nat n)
     then MinimalMMIO.interpret_action P b1 (fun r b => PF r (mkPrivMachine b c User)) (fun b => PA (mkPrivMachine b c User))
     else PA (pmp_fault (mkPrivMachine b1 c User) at_ a)) ->
    (if pmp_gate src c User at_ (regToZ_unsigned a) (Z.of_nat n)
     then MinimalMMIO.interpret_action P b2
            (fun r b => exists t1, PF r t1 /\ PRel cs0 t1 (mkPrivMachine b c User) /\ pmode t1 = User)
            (fun b => exists t1, PA t1 /\ PRel cs0 t1 (mkPrivMachine b c User))
     else exists t1, PA t1 /\ PRel cs0 t1 (pmp_fault (mkPrivMachine b2 c User) at_ a)).
  Proof.
    intros Hsrc Hn Hok Hfp HB Hs H.
    destruct (pmp_gate src c User at_ (regToZ_unsigned a) (Z.of_nat n)) eqn:Hg.
    - refine (def_ni cs0 P b1 b2 c User _ _ Hok (Hfp _) HB Hs H).
      refine (gate_acc c cs0 src a n Hs Hsrc Hn at_ _).
      destruct src; cbn in Hsrc |- *; try contradiction; first [ exact Hg | (cbv [pmp_gate] in Hg; rewrite data_mode_U in Hg; exact Hg) ].
    - exists (pmp_fault (mkPrivMachine b1 c User) at_ a). refine (conj H _).
      destruct b1 as [r1 p1 n1 m1 x1 l1 t1], b2 as [r2 p2 n2 m2 x2 l2 t2]. cbn in HB. destruct HB as (<- & <- & <- & <- & <- & <- & Hm).
      cbv [pmp_fault PRel]. cbn [pcsrs pmode pbase]. refine (conj eq_refl (conj eq_refl (conj _ _))).
      + apply pmpsame_fault_final. exact Hs.
      + cbn. repeat split; auto.
  Qed.

  Lemma okP_okA p : okP p -> okA p.
  Proof. destruct p; cbn; intro H; first [ exact H | exact I | contradiction ]. Qed.

  Lemma interpret_priv_ni cs0 a s1 s2 PF PA :
    pmode s1 = User -> okA a -> PRel cs0 s1 s2 ->
    interpret_priv a s1 PF PA ->
    interpret_priv a s2 (fun r t2 => exists t1, PF r t1 /\ PRel cs0 t1 t2 /\ pmode t1 = pmode s1)
                        (fun t2 => exists t1, PA t1 /\ PRel cs0 t1 t2).
  Proof.
    intros Hu Hok (Hc & Hm & Hs & HB) H.
    destruct s1 as [b1 c1 m1], s2 as [b2 c2 m2]. cbn [pcsrs pmode pbase] in *. subst c2 m2 m1.
    destruct a as [r | r v | s a | s a | s a | s a | s a w | s a w | s a w | s a w | a | a | a | f | f v | | m | i j | ev | | a | | | T];
      cbn [okA okP] in Hok; try contradiction; cbn [interpret_priv pcsrs pmode pbase] in H |- *.
    all: cbv [withBase] in H |- *; cbn [pcsrs pmode pbase] in *.
    all: try (eapply def_ni; [ exact I | exact I | exact HB | exact Hs | exact H ]).
    all: try (cbn [MinimalMMIO.interpret_action] in H; contradiction).
    all: try (exact (gated_ni cs0 (LoadByte s a) s (ld_access s) a 1%nat b1 b2 c1 _ _ Hok (or_introl eq_refl) Hok (fun H => H) HB Hs H)).
    all: try (exact (gated_ni cs0 (LoadHalf s a) s (ld_access s) a 2%nat b1 b2 c1 _ _ Hok (or_intror (or_introl eq_refl)) Hok (fun H => H) HB Hs H)).
    all: try (exact (gated_ni cs0 (LoadWord s a) s (ld_access s) a 4%nat b1 b2 c1 _ _ Hok (or_intror (or_intror eq_refl)) Hok (fun H => H) HB Hs H)).
    all: try (exact (gated_ni cs0 (StoreByte s a w) s Store a 1%nat b1 b2 c1 _ _ Hok (or_introl eq_refl) Hok (fun H => H) HB Hs H)).
    all: try (exact (gated_ni cs0 (StoreHalf s a w) s Store a 2%nat b1 b2 c1 _ _ Hok (or_intror (or_introl eq_refl)) Hok (fun H => H) HB Hs H)).
    all: try (exact (gated_ni cs0 (StoreWord s a w) s Store a 4%nat b1 b2 c1 _ _ Hok (or_intror (or_intror eq_refl)) Hok (fun H => H) HB Hs H)).
    - (* GetCSRField *)
      destruct (regs_get c1 f) as [x|]; [ | exact H ].
      exists (mkPrivMachine b1 c1 User). exact (conj H (conj (conj eq_refl (conj eq_refl (conj Hs HB))) eq_refl)).
    - (* SetCSRField *)
      assert (Hn: npmpf f) by exact Hok.
      destruct (regs_set c1 f v) as [r|] eqn:E; [ | exact H ].
      exists (mkPrivMachine b1 r User).
      exact (conj H (conj (conj eq_refl (conj eq_refl (conj (pmpsame_trans _ _ _ (regs_set_pmp _ _ _ _ Hn E) Hs) HB))) eq_refl)).
    - (* GetPrivMode *)
      exists (mkPrivMachine b1 c1 User). exact (conj H (conj (conj eq_refl (conj eq_refl (conj Hs HB))) eq_refl)).
    - (* EndCycleEarly *)
      destruct H as [Ht H]. refine (conj Ht _).
      exists (finalize_trap (mkPrivMachine b1 c1 User)). refine (conj H _).
      cbv [finalize_trap PRel]. cbn [pcsrs pmode pbase]. refine (conj eq_refl (conj eq_refl (conj Hs _))).
      apply BEq_updatePc. exact HB.
  Qed.

  (** ** Un calcul entier de la monade libre *)
  Definition MRel (cs0: PrivRegs) (s1 s2: MPrivMachine) : Prop :=
    mpcsrs s1 = mpcsrs s2 /\ mpmode s1 = mpmode s2 /\ pmpsame (mpcsrs s1) cs0 /\
    getMetrics (mpbase s1) = getMetrics (mpbase s2) /\ BEq cs0 (getMachine (mpbase s1)) (getMachine (mpbase s2)).

  Lemma MRel_rewrap cs0 a s1 s2 p1 p2 :
    MRel cs0 s1 s2 -> PRel cs0 p1 p2 -> MRel cs0 (rewrap a s1 p1) (rewrap a s2 p2).
  Proof.
    intros (_ & _ & _ & Hmet & _) (A & B & C & D). cbv [rewrap MRel]. cbn [mpcsrs mpmode mpbase getMachine getMetrics].
    rewrite Hmet. exact (conj A (conj B (conj C (conj eq_refl D)))).
  Qed.

  Lemma sat_ni cs0 {A} Q (m: M A) : OkQ Q m ->
    forall s1 s2 (PF: A -> MPrivMachine -> Prop) PA, mpmode s1 = User -> MRel cs0 s1 s2 ->
    mcomp_sat_priv m s1 PF PA ->
    mcomp_sat_priv m s2 (fun r t2 => exists t1, PF r t1 /\ MRel cs0 t1 t2 /\ mpmode t1 = User)
                        (fun t2 => exists t1, PA t1 /\ MRel cs0 t1 t2).
  Proof.
    intros Hm. induction Hm as [x Hx | f p k Hp Hk IH | f k Hk IH | f e k]; intros s1 s2 PF PA Hu HR H.
    - exists s1. exact (conj H (conj HR Hu)).
    - cbv [mcomp_sat_priv free.interpret] in H |- *. cbn [free.interpret_fix free.interpret_body] in H |- *.
      cbv [interp_action_priv] in H |- *.
      assert (HP: PRel cs0 (mkPrivMachine (getMachine (mpbase s1)) (mpcsrs s1) (mpmode s1))
                          (mkPrivMachine (getMachine (mpbase s2)) (mpcsrs s2) (mpmode s2))).
      { destruct HR as (A1 & A2 & A3 & A4 & A5). exact (conj A1 (conj A2 (conj A3 A5))). }
      pose proof (interpret_priv_ni cs0 (snd (f, p)) (mkPrivMachine (mpbase s1) (mpcsrs s1) (mpmode s1)) (mkPrivMachine (mpbase s2) (mpcsrs s2) (mpmode s2)) _ _ Hu (okP_okA p Hp) HP H) as H1.
      eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact H1 ].
      + intros r p2 (p1 & Hs1 & Hrel & Hmo).
        pose proof (IH r (rewrap (f, p) s1 p1) (rewrap (f, p) s2 p2) PF PA (eq_trans Hmo Hu) (MRel_rewrap cs0 (f, p) s1 s2 _ _ HR Hrel) Hs1) as Hk'.
        eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact Hk' ];
          intros; assumption.
      + intros p2 (p1 & Hs1 & Hrel). exists (rewrap (f, p) s1 p1). exact (conj Hs1 (MRel_rewrap cs0 (f, p) s1 s2 _ _ HR Hrel)).
    - cbv [mcomp_sat_priv free.interpret] in H |- *. cbn [free.interpret_fix free.interpret_body] in H |- *.
      cbv [interp_action_priv] in H |- *. cbn [interpret_priv snd] in H |- *.
      assert (HP: PRel cs0 (mkPrivMachine (mpbase s1) (mpcsrs s1) (mpmode s1))
                          (mkPrivMachine (mpbase s2) (mpcsrs s2) (mpmode s2))).
      { destruct HR as (A1 & A2 & A3 & A4 & A5). exact (conj A1 (conj A2 (conj A3 A5))). }
      pose proof (proj1 (proj2 HR)) as A2. rewrite <- A2. rewrite Hu in H |- *.
      pose proof (IH (rewrap (f, GetPrivMode) s1 (mkPrivMachine (mpbase s1) (mpcsrs s1) User))
                     (rewrap (f, GetPrivMode) s2 (mkPrivMachine (mpbase s2) (mpcsrs s2) User)) PF PA eq_refl) as H1.
      apply H1; [ | exact H ].
      refine (MRel_rewrap cs0 (f, GetPrivMode) s1 s2 _ _ HR _).
      rewrite <- A2 in HP. rewrite Hu in HP. exact HP.
    - cbv [mcomp_sat_priv free.interpret] in H |- *. cbn [free.interpret_fix free.interpret_body] in H |- *.
      cbv [interp_action_priv] in H |- *.
      assert (HP: PRel cs0 (mkPrivMachine (mpbase s1) (mpcsrs s1) (mpmode s1))
                          (mkPrivMachine (mpbase s2) (mpcsrs s2) (mpmode s2))).
      { destruct HR as (A1 & A2 & A3 & A4 & A5). exact (conj A1 (conj A2 (conj A3 A5))). }
      pose proof (interpret_priv_ni cs0 (snd (f, EndCycleEarly e)) (mkPrivMachine (mpbase s1) (mpcsrs s1) (mpmode s1))
                    (mkPrivMachine (mpbase s2) (mpcsrs s2) (mpmode s2)) _ _ Hu I HP H) as H1.
      cbn [interpret_priv snd] in H1 |- *.
      destruct H1 as [Ht (p1 & Hp1 & Hrel)]. refine (conj Ht _).
      exists (rewrap (f, EndCycleEarly e) s1 p1). exact (conj Hp1 (MRel_rewrap cs0 (f, EndCycleEarly e) s1 s2 _ _ HR Hrel)).
  Qed.
  Lemma ctor32_decode (w: Z) : ctor32 (decode RV32IM w).
  Proof.
    pose proof (verify_decode RV32IM w eq_refl) as Hvd.
    revert Hvd. generalize (decode RV32IM w). intros ins Hvd.
    destruct Hvd as [Hv | ->]; [ | exact I ].
    destruct ins; try (cbn; exact I);
      (exfalso; destruct Hv as [_ H]; cbv [verify_iset] in H;
       repeat (match goal with H0: _ \/ _ |- _ => destruct H0 end); first [contradiction | discriminate]).
  Qed.

  Lemma OK_leakage (i: Instruction) : OK (leakage_of_instr getRegister i : M _).
  Proof.
    cbv [leakage_of_instr instr_leakage]. apply OK_bind; [ | intros; apply OK_ret ].
    destruct i as [i|i|i|i|i|i|i|i|ci|i]; try apply OK_ret; apply OK_bind; try (intros; apply OK_ret);
      destruct i; cbv [leakage_of_instr_I leakage_of_instr_M leakage_of_instr_I64 leakage_of_instr_M64];
      unfold_prims; okt.
  Qed.

  Lemma OK_run1 : OK (run1 RV32IM : M unit).
  Proof.
    cbv [run1]. apply OK_bind; [ apply OK_getPC | intros pc ].
    apply OK_bind; [ cbv [leakEvent MetricMaterialize]; leaf_ | intros ? ].
    apply OK_bind; [ cbv [loadWord MetricMaterialize]; leaf_ | intros inst ].
    apply OK_bind; [ apply OK_leakage | intros le ].
    apply OK_bind; [ cbv [leakEvent MetricMaterialize]; leaf_ | intros ? ].
    apply OK_bind; [ apply OK_execute, ctor32_decode | intros ? ].
    cbv [endCycleNormal MetricMaterialize]; leaf_.
  Qed.

  (** ** Une phase utilisateur entière *)
  Lemma ut_ni cs0 s1 P : UT s1 P -> forall s2, MRel cs0 s1 s2 ->
    UT s2 (fun t2 => exists t1, P t1 /\ MRel cs0 t1 t2).
  Proof.
    unfold UT. induction 1 as [s1 P HP | s1 P mid Hs Hmid IH]; intros s2 HR.
    - apply runsToNonDet.runsToDone. exists s1. exact (conj HP HR).
    - refine (runsToNonDet.runsToStep UStep s2 _ (fun t2 => exists t1, mid t1 /\ MRel cs0 t1 t2) _ _).
      + destruct Hs as [Hu Hsat]. split.
        * rewrite <- (proj1 (proj2 HR)). exact Hu.
        * pose proof (sat_ni cs0 _ _ OK_run1 s1 s2 _ _ Hu HR Hsat) as H1.
          eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact H1 ].
          -- intros v s' (t1 & Hm & HR1 & _). exists t1. exact (conj Hm HR1).
          -- intros s' (t1 & Hm & HR1). exists t1. exact (conj Hm HR1).
      + intros s2' (t1 & Hm1 & HR1). exact (IH t1 Hm1 s2' HR1).
  Qed.

  (** ** La région de chaque processus *)
  (** Code et pile du processus (le consommateur a aussi le port de sortie) : producteur [0x2000, 0x3000) et
      [0x4000, 0x6000) ; consommateur [0x3000, 0x4000) et [0x6000, 0x10013000). *)
  Definition InReg (c v: Z) : Prop :=
    (c = cfgP0 /\ ((0x2000 <= v < 0x3000) \/ (0x4000 <= v < 0x6000))) \/
    (c = cfgP1 /\ ((0x3000 <= v < 0x4000) \/ (0x6000 <= v < 0x10013000))) \/
    (c = cfgP2 /\ (0x1C00 <= v < 0x1E00)).

  Lemma pmpP_conf c at_ addr sz :
    (c = cfgP0 \/ c = cfgP1 \/ c = cfgP2) -> 1 <= sz -> pmpP c User at_ addr sz = true ->
    (c = cfgP0 /\ ((0x2000 <= addr /\ addr + sz <= 0x3000) \/ (0x4000 <= addr /\ addr + sz <= 0x6000))) \/
    (c = cfgP1 /\ ((0x3000 <= addr /\ addr + sz <= 0x4000) \/ (0x6000 <= addr /\ addr + sz <= 0x10013000))) \/
    (c = cfgP2 /\ (0x1C00 <= addr /\ addr + sz <= 0x1E00)).
  Proof.
    intros Hc Hsz H. destruct Hc as [-> | [-> | ->]].
    - left; (split; [reflexivity|]); destruct at_;
      first [ exact (pmp_p0_load_confined _ _ Hsz H)
            | (left; exact (pmp_p0_fetch_confined _ _ Hsz H))
            | (right; exact (pmp_p0_store_confined _ _ Hsz H)) ].
    - right; left; (split; [reflexivity|]); destruct at_;
      first [ exact (pmp_p1_load_confined _ _ Hsz H)
            | (left; exact (pmp_p1_fetch_confined _ _ Hsz H))
            | (right; exact (pmp_p1_store_confined _ _ Hsz H)) ].
    - right; right; (split; [reflexivity|]); destruct at_.
      + exact (pmp_p2_load_confined _ _ Hsz H).
      + exact (pmp_p2_fetch_confined _ _ Hsz H).
      + exfalso. rewrite pmp_p2_store_none in H by exact Hsz. discriminate H.
  Qed.

  Lemma inwin_range (a x: word) n :
    inwin a x n -> Zmod.unsigned a + Z.of_nat n <= 4294967296 ->
    Zmod.unsigned a <= Zmod.unsigned x < Zmod.unsigned a + Z.of_nat n.
  Proof.
    intros Hin Hb. unfold inwin in Hin. rewrite Zmod.unsigned_sub in Hin.
    pose proof (bits.unsigned_range a ltac:(lia)) as Ra. pose proof (bits.unsigned_range x ltac:(lia)) as Rx.
    subst width. change (2 ^ 32) with 4294967296 in *. Z.div_mod_to_equations. lia.
  Qed.

  Lemma Acc_InReg h x : PmpAny h -> Acc (of_hw h) x -> InReg (h_pmpcfg0 h) (Zmod.unsigned x).
  Proof.
    intros HP (at_ & a & n & Hn & Hok & Hin).
    assert (Hc: h_pmpcfg0 h = cfgP0 \/ h_pmpcfg0 h = cfgP1 \/ h_pmpcfg0 h = cfgP2)
      by (destruct HP as [(C & _) | [(C & _) | (C & _)]]; [left | right; left | right; right]; exact C).
    assert (Hpm: pmpP (h_pmpcfg0 h) User at_ (regToZ_unsigned a) (Z.of_nat n) = true).
    { destruct HP as [(C & A0 & A1 & A2 & A3) | [(C & A0 & A1 & A2 & A3) | (C & A0 & A1 & A2 & A3)]];
        cbv [pmp_okR of_hw] in Hok; cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3] in Hok;
        rewrite A0, A1, A2, A3, C in Hok; rewrite C; exact Hok. }
    assert (Hn1: 1 <= Z.of_nat n) by (destruct Hn as [H | [H | H]]; subst n; simpl; lia).
    unfold regToZ_unsigned in Hpm.
    destruct (pmpP_conf _ _ _ _ Hc Hn1 Hpm) as [(C & [(L & U) | (L & U)]) | [(C & [(L & U) | (L & U)]) | (C & L & U)]];
      pose proof (inwin_range a x n Hin ltac:(lia)) as R.
    - left. split; [exact C|]. left. lia.
    - left. split; [exact C|]. right. lia.
    - right; left. split; [exact C|]. left. lia.
    - right; left. split; [exact C|]. right. lia.
    - right; right. split; [exact C|]. lia.
  Qed.

  (** ** Le théorème d'une phase utilisateur *)
  (** [memswap g m2] : [g] avec la mémoire [m2]. *)
  Definition memswap (g: MPrivMachine) (m2: Mem) : MPrivMachine :=
    mkMPrivMachine (mkMetricRiscvMachine (RiscvMachine.withMem m2 (getMachine (mpbase g))) (getMetrics (mpbase g)))
                   (mpcsrs g) (mpmode g).

  (** Si deux mémoires ne diffèrent qu'hors de la région du processus (code et pile, port de sortie du consommateur),
      toute exécution utilisateur depuis l'une se retrouve, point pour point, dans l'exécution depuis l'autre : même
      journal, mêmes registres, même pc, mêmes CSR, et mémoire encore égale sur tout octet que la PMP laisse accessible
      au processus.  Rien de ce que lit ou charge le processus ne dépend donc de la mémoire de l'autre. *)
  Theorem user_phase_ni h g m2 P :
    mpcsrs g = of_hw h -> PmpAny h ->
    (forall x, InReg (h_pmpcfg0 h) (Zmod.unsigned x) -> map.get (RiscvMachine.getMem (getMachine (mpbase g))) x = map.get m2 x) ->
    UT g P -> UT (memswap g m2) (fun t2 => exists t1, P t1 /\ MRel (of_hw h) t1 t2).
  Proof.
    intros Hc HP Hm Hut. refine (ut_ni (of_hw h) g P Hut _ _).
    destruct g as [[b mc] c md]. cbn in *. subst c.
    cbv [MRel memswap]. cbn. refine (conj eq_refl (conj eq_refl (conj (pmpsame_refl _) (conj eq_refl _)))).
    destruct b as [r p n m x l t]. cbn in *. repeat split; try reflexivity. intros y Hy. apply Hm. exact (Acc_InReg h y HP Hy).
  Qed.

  (** Conséquence pour l'action abstraite du processus : les registres, le pc, le journal et les CSR à la trap ne dépendent
      que de la région du processus.  Toute propriété [Q] de ces observables, vraie à la trap de toute exécution depuis
      [g], l'est depuis [memswap g m2]. *)
  Corollary user_phase_obs_ni h g m2 (Q: Registers -> word -> list LogItem -> PrivRegs -> Prop) :
    mpcsrs g = of_hw h -> PmpAny h ->
    (forall x, InReg (h_pmpcfg0 h) (Zmod.unsigned x) -> map.get (RiscvMachine.getMem (getMachine (mpbase g))) x = map.get m2 x) ->
    UT g (fun t => Q (RiscvMachine.getRegs (getMachine (mpbase t))) (RiscvMachine.getPc (getMachine (mpbase t)))
                     (RiscvMachine.getLog (getMachine (mpbase t))) (mpcsrs t)) ->
    UT (memswap g m2) (fun t => Q (RiscvMachine.getRegs (getMachine (mpbase t))) (RiscvMachine.getPc (getMachine (mpbase t)))
                                  (RiscvMachine.getLog (getMachine (mpbase t))) (mpcsrs t)).
  Proof.
    intros Hc HP Hm Hut. pose proof (user_phase_ni h g m2 _ Hc HP Hm Hut) as H.
    unfold UT in *. eapply runsToNonDet.runsTo_weaken; [ exact H | ].
    intros t2 (t1 & Hq & (A1 & A2 & A3 & A4 & A5)).
    rewrite <- A1. rewrite <- (BEq_regs _ _ _ A5), <- (BEq_pc _ _ _ A5), <- (BEq_log _ _ _ A5). exact Hq.
  Qed.
End NI.
