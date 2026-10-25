(** * J4.2 : une suite de [sw] vers une zone de contexte (la sauvegarde des registres de [trap_entry]).

    [Trip_saves] : si le code est en mémoire, exécutable, séparé (voir [far]) des mots de contexte,
    et si les mots de contexte sont lisibles, alors la suite de [sw base, r, o] s'exécute ; à la fin
    chaque mot de contexte [ctx + o] contient la valeur du registre [r] ; les autres lectures et les
    [xaddrs] éloignés ne sont pas touchés.  La preuve se fait par récurrence sur la liste. *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import coqutil.Map.Memory.
Require Import coqutil.Word.LittleEndianList.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Primitives.
Require Import riscv.Spec.Decode.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PrivPlatform.
Require Import processor.KernelMem.
Require Import processor.KernelTrip.

Local Open Scope Z_scope.

Section KernelSaves.
  Context {width: Z} {BW: Bitwidth width}.
  Local Notation word := (bits width).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem} {Registers: map.map Register word}.
  Context {mmio_spec: MMIOSpec}.
  Context {Hw: width = 32}.

  (** Adresse du mot de contexte de décalage [o]. *)
  Definition slot (ctx: word) (o: Z) : word := Utility.add ctx (ZToReg o).

  (** [adv pc n] : l'adresse n instructions plus loin. *)
  Fixpoint adv (pc: word) (n: nat) : word :=
    match n with O => pc | S n' => adv (Zmod.add pc 4) n' end.

  (** Le programme [l] est en mémoire à partir de [pc] et chaque instruction est valide. *)
  Fixpoint CodeAt (mem: Mem) (pc: word) (l: list Instruction) : Prop :=
    match l with
    | nil => True
    | i :: l' => Memory.load_Z mem pc 4 = Some (encode i) /\ verify i RV32IM /\ CodeAt mem (Zmod.add pc 4) l'
    end.

  (** Les [n] premières instructions à partir de [pc] sont exécutables. *)
  Fixpoint XAt (xa: XAddrs) (pc: word) (n: nat) : Prop :=
    match n with
    | O => True
    | S n' => isXAddr4 pc xa /\ XAt xa (Zmod.add pc 4) n'
    end.

  (** Le mot [a] est loin de chacun des [n] mots de code à partir de [pc]. *)
  Fixpoint FarCode (a pc: word) (n: nat) : Prop :=
    match n with
    | O => True
    | S n' => far a pc /\ FarCode a (Zmod.add pc 4) n'
    end.

  Lemma CodeAt_store_far (mem: Mem) a bs l :
    length bs = 4%nat ->
    forall pc, FarCode a pc (length l) -> CodeAt mem pc l ->
    CodeAt (Map.Memory.unchecked_store_bytes mem a bs) pc l.
  Proof.
    intros Hl. induction l as [|i l IH]; intros pc Hf Hc; [exact I|].
    cbn [length FarCode CodeAt] in *.
    destruct Hf as [Hf Hf']. destruct Hc as (Hc1 & Hc2 & Hc3).
    split; [|split; [exact Hc2|exact (IH _ Hf' Hc3)]].
    rewrite (load_Z_unchecked_far (Hw := Hw) mem a pc bs Hl Hf). exact Hc1.
  Qed.

  Lemma XAt_invalidate_far a (xa: XAddrs) :
    forall n pc, FarCode a pc n -> XAt xa pc n -> XAt (invalidateWrittenXAddrs 4 a xa) pc n.
  Proof.
    induction n as [|n IH]; intros pc Hf Hx; [exact I|].
    cbn [FarCode XAt] in *. destruct Hf as [Hf Hf']. destruct Hx as [Hx Hx'].
    split; [exact (isXAddr4_invalidate_far (Hw := Hw) a pc xa Hf Hx) | exact (IH _ Hf' Hx')].
  Qed.

  Lemma CodeAt_app (mem: Mem) l1 l2 pc :
    CodeAt mem pc (l1 ++ l2) <-> CodeAt mem pc l1 /\ CodeAt mem (adv pc (length l1)) l2.
  Proof.
    revert pc; induction l1 as [|i l1 IH]; intros pc; cbn [app length CodeAt adv].
    - tauto.
    - rewrite IH. tauto.
  Qed.

  Lemma XAt_add (xa: XAddrs) n m pc :
    XAt xa pc (n + m) <-> XAt xa pc n /\ XAt xa (adv pc n) m.
  Proof.
    revert pc; induction n as [|n IH]; intros pc; cbn [Nat.add XAt adv].
    - tauto.
    - rewrite IH. tauto.
  Qed.

  Lemma FarCode_add a n m pc :
    FarCode a pc (n + m) <-> FarCode a pc n /\ FarCode a (adv pc n) m.
  Proof.
    revert pc; induction n as [|n IH]; intros pc; cbn [Nat.add FarCode adv].
    - tauto.
    - rewrite IH. tauto.
  Qed.

  (** Le rangement d'un mot [v] à l'adresse [ctx + o] (octets little-endian). *)
  Definition stw (ctx: word) (o: Z) (v: word) (mem: Mem) : Mem :=
    Map.Memory.unchecked_store_bytes mem (slot ctx o) (le_split 4 (Zmod.unsigned (regToInt32 v))).

  (** Les adresses exécutables après la même suite. *)
  Fixpoint saves_xa (ctx: word) (L: list (Z * Z)) (xa: XAddrs) : XAddrs :=
    match L with
    | nil => xa
    | (r, o) :: L' => saves_xa ctx L' (invalidateWrittenXAddrs 4 (slot ctx o) xa)
    end.

  (** La mémoire après la suite de [sw base, r, o] pour [(r, o)] dans [L]. *)
  Fixpoint saves_mem (ctx: word) (regs: Registers) (L: list (Z * Z)) (mem: Mem) : Mem :=
    match L with
    | nil => mem
    | (r, o) :: L' => saves_mem ctx regs L' (stw ctx o (getReg regs r) mem)
    end.

  Lemma Trip_saves base ctx (Zs: Z -> Prop) :
    forall (L: list (Z * Z)) pc regs mem xa lg h,
    getReg regs base = ctx ->
    NoDup (map snd L) ->
    (forall p, In p L -> Zs (snd p)) ->
    (forall o, Zs o -> Zmod.unsigned (slot ctx o) mod 4 = 0) ->
    (forall o o', Zs o -> Zs o' -> o <> o' -> far (slot ctx o) (slot ctx o')) ->
    (forall o, In o (map snd L) -> exists z, Memory.load_Z mem (slot ctx o) 4 = Some z) ->
    CodeAt mem pc (map (fun p => IInstruction (Sw base (fst p) (snd p))) L) ->
    XAt xa pc (length L) ->
    (forall o, In o (map snd L) -> FarCode (slot ctx o) pc (length L)) ->
    exists mem' xa',
      Trip (length L) (St pc regs mem xa lg h) (St (adv pc (length L)) regs mem' xa' lg h) /\
      (forall r o, In (r, o) L ->
         Memory.load_Z mem' (slot ctx o) 4 = Some (Zmod.unsigned (regToInt32 (getReg regs r)))) /\
      (forall p, (forall o, In o (map snd L) -> far (slot ctx o) p) ->
         Memory.load_Z mem' p 4 = Memory.load_Z mem p 4) /\
      (forall p, (forall o, In o (map snd L) -> far (slot ctx o) p) ->
         isXAddr4 p xa -> isXAddr4 p xa') /\
      mem' = saves_mem ctx regs L mem /\ xa' = saves_xa ctx L xa.
  Proof.
    induction L as [|[r o] L IH]; intros pc regs mem xa lg h Hb Hnd Hsub Hal Hfar Hrd Hcode Hxa Hfc.
    - exists mem, xa. split; [|split; [|split; [|split]]].
      + intros s Post HP Hs H. exists s. split; [exact Hs|exact H].
      + intros r o [].
      + intros; reflexivity.
      + intros; assumption.
      + split; reflexivity.
    - cbn [map length fst snd CodeAt] in *.
      destruct Hcode as (Hl & Hv & Hcode').
      destruct Hxa as (Hx & Hxa').
      apply NoDup_cons_iff in Hnd as [Hnotin Hnd'].
      assert (Hoz: Zs o) by (apply (Hsub (r, o)); left; reflexivity).
      assert (Hsubl: forall p, In p L -> Zs (snd p)) by (intros p Hp; apply Hsub; right; exact Hp).
      set (a0 := slot ctx o) in *.
      destruct (Hrd o (or_introl eq_refl)) as [z0 Hz0].
      set (v := regToInt32 (getReg regs r)).
      set (bs := le_split 4 (Zmod.unsigned v)).
      set (mem1 := Map.Memory.unchecked_store_bytes mem a0 bs).
      assert (Hst: Memory.store_bytes 4 mem a0 v = Some mem1) by exact (store4_ok mem a0 z0 v Hz0).
      assert (Hlen: length bs = 4%nat) by apply length_le_split.
      assert (Haddr: Utility.add (getReg regs base) (ZToReg o) = a0) by (rewrite Hb; reflexivity).
      set (xa1 := invalidateWrittenXAddrs 4 a0 xa).
      assert (Tsw: Trip 1 (St pc regs mem xa lg h) (St (Zmod.add pc 4) regs mem1 xa1 lg h)).
      { pose proof (Trip_sw (Hw := Hw) pc regs mem xa lg h base r o mem1
                      (conj Hx (conj Hl Hv))) as T.
        rewrite Haddr in T. apply T; [apply Hal; exact Hoz|exact Hst]. }
      assert (Hfo: forall o', In o' (map snd L) -> far a0 (slot ctx o')).
      { intros o' Ho'. pose proof Ho' as Ho2. apply in_map_iff in Ho' as [[r' o2] [Heq Hin]]. cbn [snd] in Heq. subst o2.
        apply Hfar; [exact Hoz| |].
        - apply (Hsub (r', o')). right. exact Hin.
        - intros ->. exact (Hnotin Ho2). }
      assert (Hun1: forall p, far a0 p -> Memory.load_Z mem1 p 4 = Memory.load_Z mem p 4)
        by (intros p Hp; exact (load_Z_unchecked_far (Hw := Hw) mem a0 p bs Hlen Hp)).
      assert (Hmap: length (map (fun p : Z * Z => IInstruction (Sw base (fst p) (snd p))) L) = length L)
        by apply map_length.
      destruct (IH (Zmod.add pc 4) regs mem1 xa1 lg h Hb Hnd' Hsubl Hal Hfar) as
        (mem2 & xa2 & T2 & Hsl & Hun & Hxs & Hm2 & Hxa2).
      + intros o' Ho'. rewrite (Hun1 _ (Hfo o' Ho')).
        apply Hrd. right. exact Ho'.
      + apply (CodeAt_store_far mem a0 bs _ Hlen); [|exact Hcode'].
        rewrite Hmap. destruct (Hfc o (or_introl eq_refl)) as [_ Hf]. exact Hf.
      + apply XAt_invalidate_far; [|exact Hxa']. destruct (Hfc o (or_introl eq_refl)) as [_ Hf]. exact Hf.
      + intros o' Ho'. destruct (Hfc o' (or_intror Ho')) as [_ Hf]. exact Hf.
      + exists mem2, xa2. split; [|split; [|split; [|split]]].
        * exact (Trip_seq _ _ _ _ _ Tsw T2).
        * intros r' o' [Heq|Hin].
          { injection Heq as <- <-. cbn [fst snd] in *.
            change (Memory.load_Z mem2 a0 4 = Some (Zmod.unsigned v)).
            rewrite (Hun a0); [|intros o'' Ho''; apply far_sym; apply Hfo; exact Ho''].
            exact (load4_store4_same (Hw := Hw) mem mem1 a0 v Hst). }
          { exact (Hsl r' o' Hin). }
        * intros p Hp. rewrite (Hun p); [|intros o' Ho'; apply Hp; right; exact Ho'].
          rewrite (Hun1 p); [reflexivity|].
          apply Hp. left. reflexivity.
        * intros p Hp Hxp. apply (Hxs p); [intros o' Ho'; apply Hp; right; exact Ho'|].
          exact (isXAddr4_invalidate_far (Hw := Hw) a0 p xa (Hp o (or_introl eq_refl)) Hxp).
        * split; [rewrite Hm2; reflexivity|rewrite Hxa2; reflexivity].
  Qed.
End KernelSaves.
