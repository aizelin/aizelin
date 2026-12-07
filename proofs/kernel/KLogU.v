(** * Interruptions, phase 2, lot L4 (c-2) : le journal MMIO ne change pas en mode U sous une PMP sans MMIO.

    [NoMMIO cs0] : aucune adresse qu'un accès permis par la PMP de [cs0] (en mode U) peut toucher n'est une adresse
    MMIO.  Alors, pour un calcul [m] de la monade libre qui n'appelle que des primitives admises ([OkQ] de
    [KernelUserNI]), toute issue (normale ou anticipée) de [m] depuis un état utilisateur [s] dont les registres PMP
    sont ceux de [cs0] a le même journal que [s] ([sat_log]) : seuls [nonmem_load] et [nonmem_store] écrivent dans le
    journal et ils exigent [isMMIOAddr].  [run1_log] : une instruction du mode U. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.Memory riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie KHwInvI KUserPC KIrqPhase KUCon.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr
  processor.KernelUProd processor.KernelUSys processor.Transfer processor.KernelUserNI.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** Aucune adresse atteignable par un accès permis en mode U sous [cs0] n'est une adresse MMIO. *)
Definition NoMMIO (cs0 : PrivRegs) : Prop := forall x : word, Acc cs0 x -> ~ isMMIOAddr x.

(** Un accès mémoire ne vise pas une adresse MMIO. *)
Definition fpl (p : riscv_primitive) : Prop :=
  match p with
  | LoadByte _ a | LoadHalf _ a | LoadWord _ a | StoreByte _ a _ | StoreHalf _ a _ | StoreWord _ a _ => ~ isMMIOAddr a
  | _ => True
  end.

Lemma store_log n c (a : word) (v : bits (8 * Z.of_nat n)) (b : RiscvMachine) Q :
  ~ isMMIOAddr a -> MinimalMMIO.store n c a v b Q ->
  MinimalMMIO.store n c a v b (fun b' => Q b' /\ getLog b' = getLog b).
Proof.
  intros Hn H. unfold MinimalMMIO.store in *.
  destruct (Memory.store_bytes n (getMem b) a v) as [m'|].
  - refine (conj H _). destruct b. reflexivity.
  - unfold MinimalMMIO.nonmem_store in H. destruct H as (A & _). contradiction (Hn A).
Qed.

Lemma load_log n s (a : word) (mach : RiscvMachine) (P : bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
  ~ isMMIOAddr a ->
  ((s = Fetch -> isXAddr4 a mach.(getXAddrs)) /\ match Memory.load_bytes n mach.(getMem) a with
   | Some v => P v mach | None => MinimalMMIO.nonmem_load n s a mach P end) ->
  ((s = Fetch -> isXAddr4 a mach.(getXAddrs)) /\ match Memory.load_bytes n mach.(getMem) a with
   | Some v => P v mach /\ getLog mach = getLog mach
   | None => MinimalMMIO.nonmem_load n s a mach (fun v m => P v m /\ getLog m = getLog mach) end).
Proof.
  intros Hn [F Hm]. split; [exact F|].
  destruct (Memory.load_bytes n mach.(getMem) a) as [v|].
  - exact (conj Hm eq_refl).
  - unfold MinimalMMIO.nonmem_load in Hm. destruct Hm as (A & _). contradiction (Hn A).
Qed.

Lemma interpret_action_log p (b : RiscvMachine) PF PA :
  okP p -> fpl p -> MinimalMMIO.interpret_action p b PF PA ->
  MinimalMMIO.interpret_action p b (fun r b' => PF r b' /\ getLog b' = getLog b) (fun b' => PA b' /\ getLog b' = getLog b).
Proof.
  intros Hok Hfp H.
  destruct p; cbn [okP fpl MinimalMMIO.interpret_action] in *; try contradiction;
    first [ exact (load_log _ _ _ _ _ Hfp H)
          | exact (store_log _ _ _ _ _ _ Hfp H)
          | (refine (conj H _); destruct b; reflexivity) ].
Qed.

Lemma def_log cs0 a (b : RiscvMachine) c m PF PA :
  okP a -> fpl a -> pmpsame c cs0 ->
  MinimalMMIO.interpret_action a b (fun r b' => PF r (mkPrivMachine b' c m)) (fun b' => PA (mkPrivMachine b' c m)) ->
  MinimalMMIO.interpret_action a b
    (fun r b' => PF r (mkPrivMachine b' c m) /\ pmpsame c cs0 /\ getLog b' = getLog b /\ m = m)
    (fun b' => PA (mkPrivMachine b' c m) /\ getLog b' = getLog b).
Proof.
  intros Hok Hfp Hs H.
  eapply MinimalMMIO.interpret_action_weaken_post; [ | | exact (interpret_action_log a b _ _ Hok Hfp H) ].
  - intros r b' (Hp & Hl). exact (conj Hp (conj Hs (conj Hl eq_refl))).
  - intros b' Hb'. exact Hb'.
Qed.

Lemma gated_log cs0 (P : riscv_primitive) src at_ (a : word) (n : nat) (b : RiscvMachine) c PF PA :
  srcok src -> (n = 1 \/ n = 2 \/ n = 4)%nat -> okP P -> (~ isMMIOAddr a -> fpl P) -> pmpsame c cs0 -> NoMMIO cs0 ->
  (if pmp_gate src c User at_ (regToZ_unsigned a) (Z.of_nat n)
   then MinimalMMIO.interpret_action P b (fun r b' => PF r (mkPrivMachine b' c User)) (fun b' => PA (mkPrivMachine b' c User))
   else PA (pmp_fault (mkPrivMachine b c User) at_ a)) ->
  (if pmp_gate src c User at_ (regToZ_unsigned a) (Z.of_nat n)
   then MinimalMMIO.interpret_action P b
          (fun r b' => PF r (mkPrivMachine b' c User) /\ pmpsame c cs0 /\ getLog b' = getLog b /\ User = User)
          (fun b' => PA (mkPrivMachine b' c User) /\ getLog b' = getLog b)
   else PA (pmp_fault (mkPrivMachine b c User) at_ a) /\ getLog (pbase (pmp_fault (mkPrivMachine b c User) at_ a)) = getLog b).
Proof.
  intros Hsrc Hn Hok Hfp Hs Hnm H.
  destruct (pmp_gate src c User at_ (regToZ_unsigned a) (Z.of_nat n)) eqn:Hg.
  - assert (Hacc : forall x, inwin a x n -> Acc cs0 x).
    { refine (gate_acc c cs0 src a n Hs Hsrc Hn at_ _).
      destruct src; cbn in Hsrc |- *; try contradiction;
        first [ exact Hg | (cbv [pmp_gate] in Hg; rewrite data_mode_U in Hg; exact Hg) ]. }
    assert (Hnmm : ~ isMMIOAddr a).
    { apply (Hnm a). apply Hacc.
      refine (footprint_inwin (Hw := eq_refl) a a n 0%nat _ _ (eq_sym (add_zero (Hw := eq_refl) a)));
        destruct Hn as [-> | [-> | ->]]; lia. }
    exact (def_log cs0 P b c User PF PA Hok (Hfp Hnmm) Hs H).
  - refine (conj H _). destruct b. reflexivity.
Qed.

Lemma interpret_priv_log cs0 a (s : PrivMachine) PF PA :
  pmode s = User -> okA a -> pmpsame (pcsrs s) cs0 -> NoMMIO cs0 ->
  interpret_priv a s PF PA ->
  interpret_priv a s (fun r t => PF r t /\ pmpsame (pcsrs t) cs0 /\ getLog (pbase t) = getLog (pbase s) /\ pmode t = pmode s)
                     (fun t => PA t /\ getLog (pbase t) = getLog (pbase s)).
Proof.
  intros Hu Hok Hs Hnm H.
  destruct s as [b c m]. cbn [pcsrs pmode pbase] in *. subst m.
  destruct a as [r | r v | s a | s a | s a | s a | s a w | s a w | s a w | s a w | a | a | a | f | f v | | m | i j | ev | | a | | | T];
    cbn [okA okP] in Hok; try contradiction; cbn [interpret_priv pcsrs pmode pbase] in H |- *.
  all: cbv [withBase] in H |- *; cbn [pcsrs pmode pbase] in *.
  all: try (eapply def_log; [ exact I | exact I | exact Hs | exact H ]).
  all: try (cbn [MinimalMMIO.interpret_action] in H; contradiction).
  all: try (exact (gated_log cs0 (LoadByte s a) s (ld_access s) a 1%nat b c _ _ Hok (or_introl eq_refl) Hok (fun H => H) Hs Hnm H)).
  all: try (exact (gated_log cs0 (LoadHalf s a) s (ld_access s) a 2%nat b c _ _ Hok (or_intror (or_introl eq_refl)) Hok (fun H => H) Hs Hnm H)).
  all: try (exact (gated_log cs0 (LoadWord s a) s (ld_access s) a 4%nat b c _ _ Hok (or_intror (or_intror eq_refl)) Hok (fun H => H) Hs Hnm H)).
  all: try (exact (gated_log cs0 (StoreByte s a w) s Store a 1%nat b c _ _ Hok (or_introl eq_refl) Hok (fun H => H) Hs Hnm H)).
  all: try (exact (gated_log cs0 (StoreHalf s a w) s Store a 2%nat b c _ _ Hok (or_intror (or_introl eq_refl)) Hok (fun H => H) Hs Hnm H)).
  all: try (exact (gated_log cs0 (StoreWord s a w) s Store a 4%nat b c _ _ Hok (or_intror (or_intror eq_refl)) Hok (fun H => H) Hs Hnm H)).
  - (* GetCSRField *)
    destruct (regs_get c f) as [x|]; [ | exact H ].
    exact (conj H (conj Hs (conj eq_refl eq_refl))).
  - (* SetCSRField *)
    assert (Hn : npmpf f) by exact Hok.
    destruct (regs_set c f v) as [r|] eqn:E; [ | exact H ].
    exact (conj H (conj (pmpsame_trans _ _ _ (regs_set_pmp _ _ _ _ Hn E) Hs) (conj eq_refl eq_refl))).
  - (* GetPrivMode *)
    exact (conj H (conj Hs (conj eq_refl eq_refl))).
  - (* EndCycleEarly *)
    destruct H as [Ht H]. refine (conj Ht (conj H _)).
    cbv [finalize_trap]. cbn [pbase]. destruct b. reflexivity.
Qed.

(** [LRel cs0 s t] : [t] est un état utilisateur de même journal que [s], aux registres PMP de [cs0]. *)
Definition LRel (cs0 : PrivRegs) (s t : MPrivMachine) : Prop :=
  pmpsame (mpcsrs t) cs0 /\ getLog (getMachine (mpbase t)) = getLog (getMachine (mpbase s)) /\ mpmode t = mpmode s.

Lemma LRel_refl cs0 s : pmpsame (mpcsrs s) cs0 -> LRel cs0 s s.
Proof. intros H. exact (conj H (conj eq_refl eq_refl)). Qed.

Lemma LRel_trans cs0 s1 s2 s3 : LRel cs0 s1 s2 -> LRel cs0 s2 s3 -> LRel cs0 s1 s3.
Proof.
  intros (A1 & A2 & A3) (B1 & B2 & B3). exact (conj B1 (conj (eq_trans B2 A2) (eq_trans B3 A3))).
Qed.

Lemma sat_log cs0 {A} Q (m : M A) : OkQ Q m -> NoMMIO cs0 ->
  forall s (PF : A -> MPrivMachine -> Prop) PA, mpmode s = User -> pmpsame (mpcsrs s) cs0 ->
  mcomp_sat_priv m s PF PA ->
  mcomp_sat_priv m s (fun r t => PF r t /\ LRel cs0 s t) (fun t => PA t /\ getLog (getMachine (mpbase t)) = getLog (getMachine (mpbase s))).
Proof.
  intros Hm Hnm. induction Hm as [x Hx | f p k Hp Hk IH | f k Hk IH | f e k]; intros s PF PA Hu Hs H.
  - exact (conj H (LRel_refl cs0 s Hs)).
  - cbv [mcomp_sat_priv free.interpret] in H |- *. cbn [free.interpret_fix free.interpret_body] in H |- *.
    cbv [interp_action_priv] in H |- *.
    pose proof (interpret_priv_log cs0 (snd (f, p)) (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) _ _ Hu (okP_okA p Hp) Hs Hnm H) as H1.
    eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact H1 ].
    + intros r q (Hq & Hs' & Hl & Hmo).
      cbn [pbase pcsrs pmode] in Hl, Hmo, Hs'.
      pose proof (IH r (rewrap (f, p) s q) PF PA (eq_trans Hmo Hu) Hs' Hq) as Hk'.
      eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact Hk' ].
      * intros v t (Hv & (Ht1 & Ht2 & Ht3)). refine (conj Hv _).
        refine (conj Ht1 (conj (eq_trans Ht2 _) (eq_trans Ht3 _))).
        -- cbn [rewrap mpbase getMachine pbase]. exact Hl.
        -- cbn [rewrap mpmode pmode]. exact Hmo.
      * intros t (Ht & Ht2). refine (conj Ht (eq_trans Ht2 _)).
        cbn [rewrap mpbase getMachine pbase]. exact Hl.
    + intros q (Hq & Hl). refine (conj Hq _). cbn [rewrap mpbase getMachine pbase]. exact Hl.
  - cbv [mcomp_sat_priv free.interpret] in H |- *. cbn [free.interpret_fix free.interpret_body] in H |- *.
    cbv [interp_action_priv] in H |- *. cbn [interpret_priv snd] in H |- *.
    rewrite Hu in H |- *.
    pose proof (IH (rewrap (f, GetPrivMode) s (mkPrivMachine (mpbase s) (mpcsrs s) User)) PF PA eq_refl) as H1.
    cbn [rewrap mpbase mpcsrs mpmode] in H1, H.
    pose proof (H1 Hs H) as H2.
    eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact H2 ].
    + intros v t (Hv & (Ht1 & Ht2 & Ht3)). refine (conj Hv (conj Ht1 (conj Ht2 (eq_trans Ht3 (eq_sym Hu))))).
    + intros t (Ht & Ht2). exact (conj Ht Ht2).
  - cbv [mcomp_sat_priv free.interpret] in H |- *. cbn [free.interpret_fix free.interpret_body] in H |- *.
    cbv [interp_action_priv] in H |- *.
    pose proof (interpret_priv_log cs0 (snd (f, EndCycleEarly e)) (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) _ _ Hu I Hs Hnm H) as H1.
    cbn [interpret_priv snd] in H1 |- *.
    destruct H1 as [Ht (Hp & Hl)]. refine (conj Ht (conj Hp _)).
    cbn [rewrap mpbase getMachine pbase] in Hl |- *. exact Hl.
Qed.

(** Une instruction du mode U sous une PMP sans MMIO ne touche pas au journal. *)
Lemma run1_log cs0 (s : MPrivMachine) PF PA :
  NoMMIO cs0 -> mpmode s = User -> pmpsame (mpcsrs s) cs0 ->
  mcomp_sat_priv (run1 RV32IM : M unit) s PF PA ->
  mcomp_sat_priv (run1 RV32IM : M unit) s (fun r t => PF r t /\ LRel cs0 s t)
    (fun t => PA t /\ getLog (getMachine (mpbase t)) = getLog (getMachine (mpbase s))).
Proof.
  intros Hnm Hu Hs H. exact (sat_log cs0 _ _ (OK_run1 (Hw := eq_refl)) Hnm s PF PA Hu Hs H).
Qed.

Print Assumptions sat_log.
Print Assumptions run1_log.
