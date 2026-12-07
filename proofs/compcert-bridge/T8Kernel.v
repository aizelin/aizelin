(** * T8 (lot L2) : de l'aller-retour du noyau au contrat d'appel système [ecall_contract].

    Ce fichier relie les théorèmes du noyau au contrat que T8Ext.v prend en hypothèse ([ecall_contract] : à la reprise,
    seuls [a1] et le compteur changent, la mémoire du programme est conservée).

    DÉMONTRÉ.
    - [RoundTrip UR b b' w] : l'énoncé côté noyau, sur les machines réelles de riscv-coq : entre la machine [b] où le
      programme est sur son [ecall] et la machine [b'] où il est repris, les registres 0..31 sauf [a1] sont ceux de [b],
      [a1] vaut [w], le [pc] avance de 4, la mémoire de la région utilisateur [UR] est inchangée.
    - [ecall_contract_from_roundtrip] : si [s] et [s'] sont en relation ([Rm], T8Real.v) avec [b] et [b'], alors
      [ecall_contract] tient entre [s] et [s'].  Hypothèses : emplacements du réduit hors registres et mémoire nuls ([Rz],
      invariant de [setr]/[storew]) ; [UR] dans le domaine de la mémoire réelle et couvrant tout octet que CompCert peut
      lire ([Hcov]).
    - [reduce_Rm] : toute machine réelle dont le domaine contient [Dom] a un état réduit en relation (c'est l'état
      d'arrivée que l'étape externe de T8Ext.v quantifie).
    - [ctxs_roundtrip] : sur les tableaux de contextes, après la trappe du processus [p] puis celle d'un autre processus
      [q], le bloc de [p] contient ses registres sauvegardés (sauf [a1]) et son [pc] + 4 ([Kernel.ctxs_trap] deux fois,
      [KChain8.nth_entry_saved], [nth_entry_other], [nth_entry_32]).
    - [roundtrip_regs] : même chose pour les machines, depuis deux [KChain9.NextW] successifs (que [ksafeGW_img] établit
      pour l'image) : les registres de [save_regs] hors [a1] et le [pc] à la reprise.  Deux processus.
    - [ecall_contract_from_kernel] : l'assemblage, de [NextW] et [TrapState] à [ecall_contract], à deux hypothèses près.

    NON DÉMONTRÉ (les deux hypothèses de [ecall_contract_from_kernel] et ce qui les relie à l'exécution) :
    - [Hsp] : le [sp] de la reprise est celui de l'[ecall].  [NextW] ne parle que de [save_regs] (x1, x3..x31) ; le stub
      sauve [sp] à [ctx+8] (via [mscratch]) et le restaure, mais aucun théorème ne l'énonce sur les machines.
    - [Hmem] : la mémoire de [UR] est inchangée entre la trappe et la reprise.  [KIsoMem.ksafeH_img] ([HighSame] : le noyau
      ne change rien au-dessus de [pr_lo P]) et [good2L_iso_step] ([PhaseIso] : la phase d'un processus ne change que sa
      pile) le disent, par des énoncés distincts de [NextW], chacun « pour toute exécution, atteinte d'un bon état » ;
      les réunir sur la même exécution demande un lemme de conjonction pour [RT] ou la reprise de la preuve de
      [ksafeG_of_dom] avec une postcondition qui porte les deux.
    - le pas du premier cycle à la reprise : l'enchaînement phase utilisateur ([user_UTR]), cycle du noyau, phase de
      l'autre processus, cycle du noyau, en [runsTo], jusqu'à produire les deux [NextW] (et [TrapState]) pour une
      exécution donnée ; la liaison de [TrapSite]/[USt3] aux alignements [Hal], [Hlt] ;
    - le cas de plus de deux processus, et les appels qui écrivent [a1] d'un autre processus que l'appelant. *)
From Coq Require Import ZArith List Lia Bool.
From Stdlib Require Import Zmod.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Spec.Machine riscv.Utility.Words32Naive.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Platform.RiscvMachine riscv.Platform.MinimalMMIO.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Ext t8.T8Real.
Require Import compcert.lib.Integers compcert.common.AST compcert.common.Values compcert.common.Memdata compcert.common.Memory.
Import ListNotations.
Local Open Scope Z_scope.

Section Bridge.
  Context {MP: map.map W Init.Byte.byte} {Regs: map.map Register W} {mmio_spec: MMIOSpec}.
  Context {MP_ok: map.ok MP} {Regs_ok: map.ok Regs}.
  Local Notation RM := (@RiscvMachine 32 Regs MP _).

  (** Les emplacements du réduit qui ne sont ni registre (1..31) ni mémoire plate sont nuls. *)
  Definition Rz (s: st) : Prop := forall x, (x = 0 \/ 32 <= x < MB) -> regs s x = ZToReg 0.

  Definition RoundTrip (UR: W -> Prop) (b b': RM) (w: W) : Prop :=
    (forall r, 0 <= r < 32 -> r <> 11 -> MinimalMMIO.getReg (getRegs b') r = MinimalMMIO.getReg (getRegs b) r) /\
    MinimalMMIO.getReg (getRegs b') 11 = w /\
    getPc b' = Zmod.add (getPc b) (ZToReg 4) /\
    (forall a, UR a -> map.get (getMem b') a = map.get (getMem b) a).

  Lemma regs_getr s r : r <> 0 -> regs s r = getr s r.
  Proof. intros H. unfold getr. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.

  Theorem ecall_contract_from_roundtrip Dom UR (addr: block -> Z -> Z) (s s': st) (b b': RM) (w: W)
    (Rs: Rm Dom s b) (Rs': Rm Dom s' b') (Z0: Rz s) (Z1: Rz s')
    (RT: RoundTrip UR b b' w)
    (Hdom: forall a, UR a -> Dom a)
    (Hcov: forall m, mrel addr m s -> forall blk o n, Mem.load Mint8unsigned m blk o = Some (Vint n) ->
                                                       UR (ZToReg (addr blk o))) :
    ecall_contract addr s w s'.
  Proof.
    destruct Rs as (S1 & S2 & S3 & S4 & S5). destruct Rs' as (T1 & T2 & T3 & T4 & T5).
    destruct RT as (Q1 & Q2 & Q3 & Q4).
    refine (conj _ (conj _ (conj _ _))).
    - intros x Hx N11.
      destruct (Z.eq_dec x 0) as [->|N0].
      + rewrite (Z0 0 (or_introl eq_refl)), (Z1 0 (or_introl eq_refl)). reflexivity.
      + destruct (Z_lt_dec x 32) as [Hl|Hge].
        * rewrite (regs_getr s' x N0), (regs_getr s x N0).
          rewrite (T1 x ltac:(lia)), (S1 x ltac:(lia)). exact (Q1 x ltac:(lia) N11).
        * assert (H3: 32 <= x < MB) by lia. rewrite (Z0 x (or_intror H3)), (Z1 x (or_intror H3)). reflexivity.
    - rewrite (regs_getr s' 11 ltac:(discriminate)). rewrite (T1 11 ltac:(lia)). exact Q2.
    - rewrite T2, S2. exact Q3.
    - intros m M blk o n Hl.
      pose proof (M blk o n Hl) as Hm. pose proof (Hcov m M blk o n Hl) as Hur.
      destruct (S5 _ (Hdom _ Hur)) as (y & Hy).
      pose proof (S4 (ZToReg (addr blk o))) as H1. rewrite Hy in H1.
      pose proof (T4 (ZToReg (addr blk o))) as H2. rewrite (Q4 _ Hur), Hy in H2.
      rewrite H2. rewrite <- H1. exact Hm.
  Qed.

  (** Variante restreinte : la dernière composante ne porte que sur les mémoires CompCert qui vérifient [Conf].
      [ecall_contract] quantifie sur TOUTE mémoire en relation avec l'état réduit, y compris une mémoire dont un bloc
      est placé par [addr] sur la mémoire du noyau ou de l'autre processus : pour une telle mémoire la conclusion est
      fausse en général (le noyau y écrit).  Avec [Conf := Confined UR addr] (tout octet lisible est dans [UR]), la
      couverture [Hcov] disparaît : elle devient « la mémoire de CompCert du programme est confinée », propriété du
      programme et de [addr], pas du noyau. *)
  Definition ecall_contract_conf (Conf: Memory.Mem.mem -> Prop) (addr: block -> Z -> Z) (s: st) (w: W) (s': st) : Prop :=
    (forall x, 0 <= x < MB -> x <> 11 -> regs s' x = regs s x) /\ regs s' 11 = w /\
    pc s' = Utility.add (pc s) (ZToReg 4) /\
    (forall m, Conf m -> mrel addr m s -> mrel addr m s').

  Definition Confined (UR: W -> Prop) (addr: block -> Z -> Z) (m: Memory.Mem.mem) : Prop :=
    forall blk o n, Mem.load Mint8unsigned m blk o = Some (Vint n) -> UR (ZToReg (addr blk o)).

  Lemma ecall_contract_conf_weaken Conf addr s w s' : ecall_contract addr s w s' -> ecall_contract_conf Conf addr s w s'.
  Proof. intros (A & B & C & D). exact (conj A (conj B (conj C (fun m _ M => D m M)))). Qed.

  Theorem ecall_contract_conf_from_roundtrip Dom UR (addr: block -> Z -> Z) (s s': st) (b b': RM) (w: W)
    (Rs: Rm Dom s b) (Rs': Rm Dom s' b') (Z0: Rz s) (Z1: Rz s')
    (RT: RoundTrip UR b b' w)
    (Hdom: forall a, UR a -> Dom a) :
    ecall_contract_conf (Confined UR addr) addr s w s'.
  Proof.
    destruct Rs as (S1 & S2 & S3 & S4 & S5). destruct Rs' as (T1 & T2 & T3 & T4 & T5).
    destruct RT as (Q1 & Q2 & Q3 & Q4).
    refine (conj _ (conj _ (conj _ _))).
    - intros x Hx N11.
      destruct (Z.eq_dec x 0) as [->|N0].
      + rewrite (Z0 0 (or_introl eq_refl)), (Z1 0 (or_introl eq_refl)). reflexivity.
      + destruct (Z_lt_dec x 32) as [Hl|Hge].
        * rewrite (regs_getr s' x N0), (regs_getr s x N0).
          rewrite (T1 x ltac:(lia)), (S1 x ltac:(lia)). exact (Q1 x ltac:(lia) N11).
        * assert (H3: 32 <= x < MB) by lia. rewrite (Z0 x (or_intror H3)), (Z1 x (or_intror H3)). reflexivity.
    - rewrite (regs_getr s' 11 ltac:(discriminate)). rewrite (T1 11 ltac:(lia)). exact Q2.
    - rewrite T2, S2. exact Q3.
    - intros m C M blk o n Hl.
      pose proof (M blk o n Hl) as Hm. pose proof (C blk o n Hl) as Hur.
      destruct (S5 _ (Hdom _ Hur)) as (y & Hy).
      pose proof (S4 (ZToReg (addr blk o))) as H1. rewrite Hy in H1.
      pose proof (T4 (ZToReg (addr blk o))) as H2. rewrite (Q4 _ Hur), Hy in H2.
      rewrite H2. rewrite <- H1. exact Hm.
  Qed.

  (** Un état réduit en relation avec toute machine réelle. *)
  Definition reduce (b: RM) : st :=
    mkst (fun x => if x <? 32 then (if x =? 0 then ZToReg 0 else MinimalMMIO.getReg (getRegs b) x)
                   else if x <? MB then ZToReg 0
                   else match map.get (getMem b) (ZToReg (x - MB)) with
                        | Some y => ZToReg (byte.unsigned y) | None => ZToReg 0 end)
         (getPc b) (getNextPc b).

  Lemma reduce_Rm Dom (b: RM) : (forall a, Dom a -> exists y, map.get (getMem b) a = Some y) -> Rm Dom (reduce b) b /\ Rz (reduce b).
  Proof.
    intros HD. split.
    - refine (conj _ (conj eq_refl (conj eq_refl (conj _ HD)))).
      + intros r Hr. destruct (Z.eqb_spec r 0) as [->|N0].
        * reflexivity.
        * assert (E0: r =? 0 = false) by (apply Z.eqb_neq; exact N0).
          assert (Hlt: r <? 32 = true) by (apply Z.ltb_lt; lia).
          unfold getr. rewrite E0. cbn [regs reduce]. rewrite Hlt, E0. reflexivity.
      + intros a. destruct (map.get (getMem b) a) as [y|] eqn:Ey; [|exact I].
        unfold rdb. cbn [regs reduce].
        assert (Hu: 0 <= Zmod.unsigned a < 4294967296) by apply urange.
        assert (H1: MB + Zmod.unsigned a <? 32 = false) by (apply Z.ltb_ge; unfold MB; lia).
        assert (H2: MB + Zmod.unsigned a <? MB = false) by (apply Z.ltb_ge; lia).
        rewrite H1, H2.
        replace (MB + Zmod.unsigned a - MB) with (Zmod.unsigned a) by lia.
        assert (Ha: (ZToReg (Zmod.unsigned a) : W) = a).
        { change (ZToReg (Zmod.unsigned a)) with (Zmod.of_Z (2^32) (Zmod.unsigned a)). apply Zmod.of_Z_unsigned. }
        rewrite Ha, Ey. rewrite unsigned_zreg. apply Z.mod_small.
        pose proof (byte.unsigned_range y). unfold MB in *. lia.
    - intros x Hx. cbn [regs reduce].
      destruct Hx as [->|Hx].
      + reflexivity.
      + assert (H1: x <? 32 = false) by (apply Z.ltb_ge; lia).
        assert (H2: x <? MB = true) by (apply Z.ltb_lt; lia).
        rewrite H1, H2. reflexivity.
  Qed.
End Bridge.

(** * Côté noyau : les tableaux de contextes après deux trappes *)
Require Import Kernel KStore KChain8 processor.KernelEntry processor.CsrSpec.

Section Ctxs.
  Local Notation word := (bits 32).

  Lemma save_regs_lt r : In r save_regs -> 1 <= r <= 31.
  Proof. intros H. exact (save_regs_range (width := 32) r H). Qed.

  (** Le bloc du processus [p] après sa trappe puis celle d'un autre processus [q] : ses registres sauvegardés (sauf
      [a1], qui peut recevoir un message) sont ceux qu'il avait à son [ecall], et son [pc] sauvé est celui de l'[ecall]
      plus 4. *)
  Lemma ctxs_roundtrip (p q npn: nat) regs h ctxs1 ctxs2 regs' h' ctxs3 :
    p <> q -> (p < npn)%nat -> (q < npn)%nat -> length ctxs1 = (36 * npn)%nat ->
    ctxs_trap p (entry_ctxs p regs h ctxs1) ctxs2 ->
    ctxs_trap q (entry_ctxs q regs' h' ctxs2) ctxs3 ->
    (forall r, In r save_regs -> r <> 11 -> nth (36 * p + Z.to_nat r) ctxs3 (bits.of_Z 32 0) = MinimalMMIO.getReg regs r) /\
    nth (36 * p + 32) ctxs3 (bits.of_Z 32 0) = Zmod.add (Utility.ZToReg (h_mepc h)) (bits.of_Z 32 4).
  Proof.
    intros Hpq Hp Hq Hl H1 H2.
    destruct H1 as (L1 & U1 & P1). destruct H2 as (L2 & U2 & P2).
    assert (Hl1 : length (entry_ctxs p regs h ctxs1) = length ctxs1) by (apply length_entry_ctxs; lia).
    assert (Hl2 : length ctxs2 = length ctxs1) by (rewrite L1, Hl1; reflexivity).
    assert (Hl3 : length (entry_ctxs q regs' h' ctxs2) = length ctxs2) by (apply length_entry_ctxs; lia).
    split.
    - intros r Hr N11.
      pose proof (save_regs_lt r Hr) as Rg. set (k := Z.to_nat r).
      assert (Hk : (k < 36)%nat) by (subst k; lia).
      assert (Hk11 : k <> 11%nat) by (subst k; intro E; apply N11; lia).
      assert (Hk32 : k <> 32%nat) by (subst k; intro E; lia).
      rewrite (U2 (36 * p + k)%nat) .
      + rewrite (nth_entry_other q p k regs' h' ctxs2) by (try lia; rewrite Hl2; lia).
        rewrite (U1 (36 * p + k)%nat).
        * pose proof (nth_entry_saved p regs h ctxs1 r ltac:(lia) Hr) as E. subst k. exact E.
        * rewrite Hl1; lia.
        * rewrite (mod36 p k Hk); exact Hk11.
        * lia.
      + rewrite Hl3, Hl2; lia.
      + rewrite (mod36 p k Hk); exact Hk11.
      + lia.
    - rewrite (U2 (36 * p + 32)%nat).
      + rewrite (nth_entry_other q p 32 regs' h' ctxs2) by (try lia; rewrite Hl2; lia).
        rewrite P1. rewrite nth_entry_32 by lia. reflexivity.
      + rewrite Hl3, Hl2; lia.
      + rewrite (mod36 p 32 ltac:(lia)); lia.
      + lia.
  Qed.

  (** La trappe d'un autre processus [q] ne change pas le bloc de [p] (hors l'emplacement 11 : [a1]). *)
  Lemma ctxs_other_trap (p q k npn: nat) regs h ctxs ctxs' :
    p <> q -> (p < npn)%nat -> (q < npn)%nat -> length ctxs = (36 * npn)%nat -> (k < 36)%nat -> k <> 11%nat ->
    ctxs_trap q (entry_ctxs q regs h ctxs) ctxs' ->
    nth (36 * p + k) ctxs' (bits.of_Z 32 0) = nth (36 * p + k) ctxs (bits.of_Z 32 0).
  Proof.
    intros Hpq Hp Hq Hl Hk Hk11 (L & U & P).
    assert (Hl1 : length (entry_ctxs q regs h ctxs) = length ctxs) by (apply length_entry_ctxs; lia).
    rewrite (U (36 * p + k)%nat).
    - apply (nth_entry_other q p k regs h ctxs); lia.
    - rewrite Hl1; lia.
    - rewrite (mod36 p k Hk); exact Hk11.
    - lia.
  Qed.

  (** Comme [ctxs_roundtrip], avec la trappe d'un second autre processus [r] : trois processus. *)
  Lemma ctxs_roundtrip3 (p q r npn: nat) regs h ctxs1 ctxs2 regs' h' ctxs3 regs'' h'' ctxs4 :
    p <> q -> p <> r -> (p < npn)%nat -> (q < npn)%nat -> (r < npn)%nat -> length ctxs1 = (36 * npn)%nat ->
    ctxs_trap p (entry_ctxs p regs h ctxs1) ctxs2 ->
    ctxs_trap q (entry_ctxs q regs' h' ctxs2) ctxs3 ->
    ctxs_trap r (entry_ctxs r regs'' h'' ctxs3) ctxs4 ->
    (forall x, In x save_regs -> x <> 11 -> nth (36 * p + Z.to_nat x) ctxs4 (bits.of_Z 32 0) = MinimalMMIO.getReg regs x) /\
    nth (36 * p + 32) ctxs4 (bits.of_Z 32 0) = Zmod.add (Utility.ZToReg (h_mepc h)) (bits.of_Z 32 4).
  Proof.
    intros Hpq Hpr Hp Hq Hr Hl H1 H2 H3.
    destruct (ctxs_roundtrip p q npn regs h ctxs1 ctxs2 regs' h' ctxs3 Hpq Hp Hq Hl H1 H2) as (RR & RP).
    destruct H1 as (L1 & _). destruct H2 as (L2 & _).
    assert (Hl3 : length ctxs3 = (36 * npn)%nat).
    { assert (Hle1 : length (entry_ctxs p regs h ctxs1) = length ctxs1) by (apply length_entry_ctxs; lia).
      assert (Hle2 : length (entry_ctxs q regs' h' ctxs2) = length ctxs2)
        by (apply length_entry_ctxs; rewrite L1, Hle1; lia).
      rewrite L2, Hle2, L1, Hle1. exact Hl. }
    split.
    - intros x Hx N11.
      pose proof (save_regs_lt x Hx) as Rg.
      rewrite (ctxs_other_trap p r (Z.to_nat x) npn regs'' h'' ctxs3 ctxs4 Hpr Hp Hr Hl3 ltac:(lia)
                 ltac:(intro E; apply N11; lia) H3).
      exact (RR x Hx N11).
    - rewrite (ctxs_other_trap p r 32 npn regs'' h'' ctxs3 ctxs4 Hpr Hp Hr Hl3 ltac:(lia) ltac:(lia) H3).
      exact RP.
  Qed.
End Ctxs.

(** * Côté noyau : deux cycles successifs ([KChain9.NextW], établi pour l'image par [ksafeGW_img]) *)
Require Import KSend KRecv KArr KCompile KLink KIso KEnd KChain KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
Require Import KChain9 KTrapIrq.
Require Import processor.PrivPlatform processor.KernelPhase riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging processor.KernelUProd processor.KernelUSys.
Require Import KChain8 KStore.
Require Import riscv.Utility.Encode.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

(** Les trois processus tournent à tour de rôle : les indices successifs, modulo 3. *)
Lemma cur3_facts (c c1 c2 c3 : nat) : (c < 3)%nat -> c1 = ((c + 1) mod 3)%nat -> c2 = ((c1 + 1) mod 3)%nat -> c3 = ((c2 + 1) mod 3)%nat ->
  (c1 < 3)%nat /\ (c2 < 3)%nat /\ c <> c1 /\ c <> c2 /\ c3 = c.
Proof.
  intros H H1 H2 H3.
  assert (E : c = 0%nat \/ c = 1%nat \/ c = 2%nat) by lia.
  destruct E as [E | [E | E]]; subst c; cbn in H1; subst c1; cbn in H2; subst c2; cbn in H3; subst c3; repeat split; lia.
Qed.

(** Pas d'interruption à la trappe : le [mcause] de l'état de trappe n'a pas son bit 31 (cas synchrone de [decode_k]/[ctxs_k]). *)
Definition NoMci (t: MPrivMachine) : Prop :=
  forall b h', t = mkMPrivMachine b (of_hw h') Machine -> bitSlice (h_mcause h') 31 32 = 0.

Lemma trapstate_nomci h s t : TrapState h s t -> NoMci t.
Proof.
  intros (cause & info & mach' & mc' & _ & _ & _ & (Hc0 & Hc1) & _ & Ht & _) b h' E.
  rewrite Ht in E. pose proof (f_equal mpcsrs E) as E2. cbn [mpcsrs] in E2.
  exact (mci_of_trap h' _ _ _ _ _ (eq_sym E2) ltac:(lia)).
Qed.

Lemma ctxs_k_trap_of p regs h ctxs ctxs' :
  (36 * p + 35 <= length ctxs)%nat -> bitSlice (h_mcause h) 31 32 = 0 ->
  ctxs_k p (entry_ctxs p regs h ctxs) ctxs' -> ctxs_trap p (entry_ctxs p regs h ctxs) ctxs'.
Proof. intros Hl Hc Hk. exact (ctxs_k_sync _ _ _ (irq_of_entry p regs h ctxs Hl Hc) Hk). Qed.

Lemma dyn_len_k (P : Params) curp ctxs qs R m mc h :
  Dyn P curp ctxs qs R m mc h -> length ctxs = (36 * pr_npn P)%nat /\ (W2N curp < pr_npn P)%nat.
Proof.
  intros HD. destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbv [Dyn] in HD. cbn [pr_npn].
  destruct HD as (Hl1 & Hl2 & Hcur & _). exact (conj Hl1 Hcur).
Qed.

(** Un processus [p] trappe (premier cycle, [NextW] depuis sa trappe [t1]), puis les deux autres, [q] puis [r], tournent et
    trappent chacun à leur tour (second et troisième cycles, [NextW]) : à la reprise de [p] (état [s3]), ses registres
    sauvegardés autres que [a1] sont ceux qu'il avait à la trappe, et son [pc] est celui de l'[ecall] plus 4 (à
    l'alignement près).  Trois processus. *)
Lemma roundtrip_regs (P: Params) (HnP: pr_npn P = 3%nat) curp ctxs qs t1 s1
  (H1: NextW P curp ctxs qs t1 s1) (Hc: (W2N curp < 3)%nat) (Hl: length ctxs = 108%nat) (M1: NoMci t1) :
  exists b_in1 h1' curp1 ctxs1 qs1 R1 m1 mc1 h21,
    t1 = mkMPrivMachine b_in1 (of_hw h1') Machine /\
    s1 = mkMPrivMachine (mkMetricRiscvMachine m1 mc1) (of_hw h21) User /\
    Dyn P curp1 ctxs1 qs1 R1 m1 mc1 h21 /\
    (forall t2 s2, NoMci t2 -> NextW P curp1 ctxs1 qs1 t2 s2 ->
       exists b_in2 h2' curp2 ctxs2 qs2 R2 m2 mc2 h22,
         t2 = mkMPrivMachine b_in2 (of_hw h2') Machine /\
         s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
         Dyn P curp2 ctxs2 qs2 R2 m2 mc2 h22 /\
         (forall t3 s3, NoMci t3 -> NextW P curp2 ctxs2 qs2 t3 s3 ->
            exists m3 mc3 h23,
              s3 = mkMPrivMachine (mkMetricRiscvMachine m3 mc3) (of_hw h23) User /\
              (forall r, In r save_regs -> r <> 11 -> getReg (RiscvMachine.getRegs m3) r = getReg (getRegs b_in1) r) /\
              RiscvMachine.getPc m3 = ZToReg (Z.land (Zmod.unsigned (Zmod.add (ZToReg (h_mepc h1')) (bits.of_Z 32 4))) (-4)))).
Proof.
  destruct H1 as (b_in1 & h1' & curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & Ht1 & (Hs1 & HD1 & _) & Hcur1 & _ & Htrap1 & _ & _).
  exists b_in1, h1', curp1, ctxs1, qs1, R1, m1, mc1, h21.
  refine (conj Ht1 (conj Hs1 (conj HD1 _))).
  intros t2 s2 M2 H2.
  destruct H2 as (b_in2 & h2' & curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h22 & Ht2 & (Hs2 & HD2 & _) & Hcur2 & _ & Htrap2 & _ & _).
  exists b_in2, h2', curp2, ctxs2, qs2, R2, m2, mc2, h22.
  refine (conj Ht2 (conj Hs2 (conj HD2 _))).
  intros t3 s3 M3 H3.
  destruct H3 as (b_in3 & h3' & curp3 & ctxs3 & qs3 & R3 & m3 & mc3 & h23 & Ht3 & (Hs3 & _) & Hcur3 & _ & Htrap3 & Hpc3 & Hregs3).
  exists m3, mc3, h23. refine (conj Hs3 _).
  destruct (dyn_len_k P curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1) as (Hlen1 & Hc1lt).
  destruct (dyn_len_k P curp2 ctxs2 qs2 R2 m2 mc2 h22 HD2) as (Hlen2 & Hc2lt).
  rewrite HnP in Hlen1, Hlen2, Hc1lt, Hc2lt.
  apply (ctxs_k_trap_of (W2N curp) (getRegs b_in1) h1' ctxs ctxs1 ltac:(lia) (M1 b_in1 h1' Ht1)) in Htrap1.
  apply (ctxs_k_trap_of (W2N curp1) (getRegs b_in2) h2' ctxs1 ctxs2 ltac:(lia) (M2 b_in2 h2' Ht2)) in Htrap2.
  apply (ctxs_k_trap_of (W2N curp2) (getRegs b_in3) h3' ctxs2 ctxs3 ltac:(lia) (M3 b_in3 h3' Ht3)) in Htrap3.
  rewrite HnP in Hcur1, Hcur2, Hcur3.
  pose proof (cur3_facts (W2N curp) (W2N curp1) (W2N curp2) (W2N curp3) Hc Hcur1 Hcur2 Hcur3) as Hall.
  destruct Hall as (Hq & Hr & Hpq & Hpr & Hp3).
  pose proof (ctxs_roundtrip3 (W2N curp) (W2N curp1) (W2N curp2) 3 (getRegs b_in1) h1' ctxs ctxs1 (getRegs b_in2) h2' ctxs2
                (getRegs b_in3) h3' ctxs3 Hpq Hpr Hc Hq Hr Hl Htrap1 Htrap2 Htrap3) as (RR & RP).
  split.
  - intros r0 Hr0 N11. rewrite (Hregs3 r0 Hr0), Hp3. exact (RR r0 Hr0 N11).
  - rewrite Hpc3, Hp3, RP. reflexivity.
Qed.

(** * Assemblage : de [NextW] (trois cycles) et [TrapState] à [ecall_contract] *)

Lemma land_m4 (a: Z) : a mod 4 = 0 -> Z.land a (-4) = a.
Proof.
  intros H. apply Z.mod_divide in H; [|lia]. destruct H as [k Hk]. subst a.
  assert (E1: Z.shiftl k 2 = 4 * k) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  assert (E2: Z.shiftl (-1) 2 = -4) by reflexivity.
  pose proof (Z.shiftl_land k (-1) 2) as H. rewrite Z.land_m1_r, E1, E2 in H.
  rewrite (Z.mul_comm k 4). symmetry. exact H.
Qed.

Lemma in_save_regs r : 1 <= r <= 31 -> r <> 2 -> In r save_regs.
Proof. intros H1 H2. unfold save_regs. simpl. lia. Qed.

Lemma pc_plus4 (pc: W) : Zmod.unsigned pc mod 4 = 0 -> Zmod.unsigned pc + 4 < 4294967296 ->
  (ZToReg (Z.land (Zmod.unsigned (Zmod.add (ZToReg (Zmod.unsigned pc) : W) (Zmod.of_Z (2^32) 4))) (-4)) : W) = Zmod.add pc (ZToReg 4).
Proof.
  intros Hal Hlt. pose proof (urange pc) as R.
  assert (Hs: Zmod.unsigned (Zmod.add (ZToReg (Zmod.unsigned pc) : W) (Zmod.of_Z (2^32) 4)) = Zmod.unsigned pc + 4).
  { rewrite Zmod.unsigned_add, unsigned_zreg, Zmod.unsigned_of_Z.
    rewrite (Z.mod_small (Zmod.unsigned pc) 4294967296) by lia.
    assert (H: (Zmod.unsigned pc + 4 mod 4294967296) mod 4294967296 = Zmod.unsigned pc + 4) by (rewrite (Z.mod_small 4 4294967296) by lia; apply Z.mod_small; lia). exact H. }
  rewrite Hs. rewrite land_m4 by (rewrite Z.add_mod by lia; rewrite Hal; reflexivity).
  apply Zmod.unsigned_inj. rewrite unsigned_zreg, Zmod.unsigned_add.
  change (Zmod.unsigned (ZToReg 4 : W)) with (4 mod 4294967296).
  reflexivity.
Qed.

Section Final.
  Context {mmio_spec: MMIOSpec}.

  (** Les faits du noyau qui ne sont PAS dans [NextW] (voir la liste dans docs/t8-compcert-riscv-coq-cadrage.md) :
      [Hsp] (le [sp] de la reprise est celui de l'[ecall] : le stub le restaure depuis [ctx+8], mais [NextW] ne dit rien de
      [sp]) et [Hmem] (la mémoire de la région utilisateur [UR] est inchangée entre la trappe et la reprise :
      [KIsoMem.PhaseIso] et [HighSame] le disent, par des théorèmes distincts de [NextW]). *)
  Theorem ecall_contract_from_kernel (P: Params) (HnP: pr_npn P = 3%nat)
    (Dom UR: W -> Prop) (addr: block -> Z -> Z)
    curp ctxs qs h0 sl t1 s1
    (H1: NextW P curp ctxs qs t1 s1) (HTS: TrapState h0 sl t1)
    (Hc: (W2N curp < 3)%nat) (Hl: length ctxs = 108%nat)
    (Hal: Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase sl))) mod 4 = 0)
    (Hlt: Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase sl))) + 4 < 4294967296) :
    exists curp1 ctxs1 qs1,
      forall t2 s2, NoMci t2 -> NextW P curp1 ctxs1 qs1 t2 s2 ->
      exists curp2 ctxs2 qs2,
      forall t3 s3, NoMci t3 -> NextW P curp2 ctxs2 qs2 t3 s3 ->
      forall m3 mc3 h23, s3 = mkMPrivMachine (mkMetricRiscvMachine m3 mc3) (of_hw h23) User ->
      (* manques : *)
      MinimalMMIO.getReg (RiscvMachine.getRegs m3) 2 = MinimalMMIO.getReg (RiscvMachine.getRegs (getMachine (mpbase sl))) 2 ->
      (forall a, UR a -> map.get (RiscvMachine.getMem m3) a = map.get (RiscvMachine.getMem (getMachine (mpbase sl))) a) ->
      (forall a, UR a -> Dom a) ->
      forall s s',
        Rm Dom s (getMachine (mpbase sl)) -> Rm Dom s' m3 -> Rz s -> Rz s' ->
        (forall m, mrel addr m s -> forall blk o n, Mem.load Mint8unsigned m blk o = Some (Vint n) -> UR (ZToReg (addr blk o))) ->
        ecall_contract addr s (MinimalMMIO.getReg (RiscvMachine.getRegs m3) 11) s'.
  Proof.
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & (Hc0 & Hc1) & _ & Ht & _ & _ & Hregs' & _ & _).
    assert (M1 : NoMci t1).
    { intros b h' E. rewrite Ht in E. pose proof (f_equal mpcsrs E) as E2. cbn [mpcsrs] in E2.
      exact (mci_of_trap h' _ _ _ _ _ (eq_sym E2) ltac:(lia)). }
    destruct (roundtrip_regs P HnP curp ctxs qs t1 s1 H1 Hc Hl M1) as
      (b_in1 & h1' & curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & Ht1 & _ & _ & K).
    exists curp1, ctxs1, qs1.
    intros t2 s2 M2 H2.
    destruct (K t2 s2 M2 H2) as (b_in2 & h2' & curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h22 & _ & _ & _ & K2).
    exists curp2, ctxs2, qs2.
    intros t3 s3 M3 H3 m3 mc3 h23 Hs3 Hsp Hmem Hdom s s' Rs Rs' Z0 Z1 Hcov.
    destruct (K2 t3 s3 M3 H3) as (m3' & mc3' & h23' & Hs3' & Hr & Hpc).
    rewrite Hs3 in Hs3'. pose proof (f_equal (fun x => getMachine (mpbase x)) Hs3') as Em. cbn in Em. subst m3'.
    rewrite Ht in Ht1. pose proof (f_equal mpbase Ht1) as Hb. pose proof (f_equal mpcsrs Ht1) as Hcs. cbn in Hb, Hcs. subst b_in1.
    cbn [getMachine] in Hr.
    assert (Hmepc: h_mepc h1' = Zmod.unsigned (RiscvMachine.getPc (getMachine (mpbase sl)))).
    { pose proof (f_equal r_mepc Hcs) as E. cbn in E. cbv [trap_hw_i] in E. cbn [h_mepc] in E.
      unfold regToZ_unsigned in E. rewrite <- E. apply land_m4. exact Hal. }
    refine (ecall_contract_from_roundtrip (MP := KCompile.mem32) (Regs := KCompile.localsL32) Dom UR addr s s'
              (getMachine (mpbase sl)) m3 _ Rs Rs' Z0 Z1 _ Hdom Hcov).
    refine (conj _ (conj eq_refl (conj _ Hmem))).
    - intros r Hr0 N11.
      destruct (Z.eq_dec r 0) as [->|N0].
      + reflexivity.
      + destruct (Z.eq_dec r 2) as [->|N2]; [exact Hsp|].
        exact (eq_trans (Hr r (in_save_regs r ltac:(lia) N2) N11) (f_equal (fun rr => MinimalMMIO.getReg rr r) Hregs')).
    - refine (eq_trans Hpc _). rewrite Hmepc. exact (pc_plus4 _ Hal Hlt).
  Qed.
End Final.
