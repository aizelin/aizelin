(** * Interruptions, phase 2, lot L4 (c1) : isolation mémoire pendant les interruptions, [MemHi] et [HiNone].

    Copie de [KMemU] avec [KernelUSys.user_store_confined] à la place de [NoLoSt] : un rangement permis en mode U est
    dans [0x4000, 0x6000) (configuration [cfgP0]) ou dans [0x6000, 0x10013000) (configuration [cfgP1]) ([Win],
    [StConf]).  Deux faits de fond :
    - [RelM c m m'] : [m'] a le domaine de [m] et, hors de [OwnSt c] (la pile du processus), ses octets ;
    - [HiNone] : aucun octet de RAM au-dessus de 0x8000 (la fenêtre de [cfgP1] va jusqu'à 0x10013000 mais la pile
      s'arrête à 0x8000) ; un rangement ne crée pas de domaine ([store_bytes] exige [load_bytes]), donc [HiNone] se
      conserve et tout rangement permis qui vise un octet hors [OwnSt] tomberait dans le vide : impossible.
    [run1_hi] : une instruction du mode U ; [UT_XSI_PCNALH] : [KNodeInvL.UT_XSI_PCNAL] avec [MemHi s0 u] et
    [HiNone u] dans l'invariant de nœud. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.Memory riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie KHwInvI KUserPC KIrqPhase KIrqDrive.
Require Import KOwnHi KChain6 KChain8 KUCon KStepIA KNodeInv KUserAl KNodeInvA KLogU KMemU KNodeInvL.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr
  processor.KernelUProd processor.KernelUSys processor.KernelUSysR processor.Transfer processor.KernelUserNI
  processor.KernelPmpProc.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord coqutil.Word.LittleEndianList.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).
Local Notation mem32 := (@map.rep word Init.Byte.byte KCompile.mem32).

(** Un rangement de [n] octets à l'adresse [a] tient dans la fenêtre de la configuration [c0]. *)
Definition Win (c0 : Z) (a : word) (n : nat) : Prop :=
  (c0 = cfgP0 /\ 0x4000 <= Zmod.unsigned a /\ Zmod.unsigned a + Z.of_nat n <= 0x6000) \/
  (c0 = cfgP1 /\ 0x6000 <= Zmod.unsigned a /\ Zmod.unsigned a + Z.of_nat n <= 0x10013000).

(** Tout rangement que la PMP de [cs0] permet en mode U tient dans la fenêtre de sa configuration. *)
Definition StConf (cs0 : PrivRegs) : Prop :=
  forall (a : word) (n : nat), (n = 1 \/ n = 2 \/ n = 4)%nat ->
    pmp_okR cs0 User Store (regToZ_unsigned a) (Z.of_nat n) = true -> Win (r_pmpcfg0 cs0) a n.

Lemma StConf_of_hw h : PmpAny h -> StConf (of_hw h).
Proof.
  intros HP a n Hn Hok.
  assert (Hsz : 1 <= Z.of_nat n) by (destruct Hn as [-> | [-> | ->]]; cbn; lia).
  pose proof (user_store_confined h (regToZ_unsigned a) (Z.of_nat n) HP Hsz Hok) as H.
  assert (Eu : regToZ_unsigned a = Zmod.unsigned a) by reflexivity.
  rewrite Eu in H. unfold Win. cbv [of_hw r_pmpcfg0]. exact H.
Qed.

(** [m'] a le domaine de [m] et, hors de [OwnStH c] (la pile du processus et la RAM haute de 6b), ses octets. *)
Definition RelM (c : Z) (m m' : mem32) : Prop :=
  map.same_domain m m' /\ forall x : word, ~ OwnStH c x -> map.get m' x = map.get m x.

Lemma RelM_refl c m : RelM c m m.
Proof. exact (conj (map.same_domain_refl _) (fun _ _ => eq_refl)). Qed.

Lemma RelM_trans c m1 m2 m3 : RelM c m1 m2 -> RelM c m2 m3 -> RelM c m1 m3.
Proof.
  intros (A1 & A2) (B1 & B2). refine (conj (map.same_domain_trans _ _ _ A1 B1) _).
  intros x Hx. rewrite (B2 x Hx). exact (A2 x Hx).
Qed.

Definition Rel (c : Z) (b b' : RiscvMachine) : Prop := RelM c (getMem b) (getMem b').

Lemma Rel_refl c b : Rel c b b.
Proof. exact (RelM_refl _ _). Qed.

Lemma Rel_eq c b b' : getMem b = getMem b' -> Rel c b b'.
Proof. intros E. unfold Rel. rewrite E. exact (RelM_refl _ _). Qed.

Lemma Rel_trans c b1 b2 b3 : Rel c b1 b2 -> Rel c b2 b3 -> Rel c b1 b3.
Proof. exact (RelM_trans c _ _ _). Qed.

(** Aucun octet de RAM à partir de 0x10000 (la RAM de 6b fait 64 Kio). *)
Definition HiNoneM (m : mem32) : Prop := forall x : word, 0x10000 <= Zmod.unsigned x -> map.get m x = None.

Lemma HiNone_dom m m' : map.same_domain m m' -> HiNoneM m -> HiNoneM m'.
Proof.
  intros (_ & Hd) Hn x Hx. destruct (map.get m' x) as [v|] eqn:E; [|reflexivity].
  destruct (Hd x v E) as (v' & Hv). pose proof (Hn x Hx) as H0. rewrite Hv in H0. discriminate.
Qed.

(** [MemHi s0 u] : [u] a le domaine de [s0] et, hors de la pile du processus de [s0], ses octets (donc, sur [Low], ceux de
    [s0] : [MemHi_MemLo]).  [HiNone s] : [s] n'a aucun octet de RAM à partir de 0x10000. *)
Definition MemHi (s0 u : MPrivMachine) : Prop :=
  RelM (r_pmpcfg0 (mpcsrs s0)) (getMem (getMachine (mpbase s0))) (getMem (getMachine (mpbase u))).

Definition HiNone (s : MPrivMachine) : Prop := HiNoneM (getMem (getMachine (mpbase s))).

Lemma MemHi_MemLo s0 u : MemHi s0 u -> MemLo s0 u.
Proof.
  intros (_ & H) x Hx. apply H. intros [[(_ & A & _) | (_ & A & _)] | [A _]]; unfold Low in Hx; lia.
Qed.

(** Un rangement de [n] octets dans la fenêtre [Win c0], hors de [OwnStH c0], vise un octet absent du domaine. *)
Lemma store_bytes_in n (m m' : mem32) (a : word) (v : bits (8 * Z.of_nat n)) x :
  Memory.store_bytes n m a v = Some m' -> inwin (width := 32) a x n -> map.get m x <> None.
Proof.
  intros E Hin. pose proof (Memory.store_bytes_preserves_domain _ _ _ _ _ E) as Hd.
  assert (G : map.get m' x <> None).
  { unfold Memory.store_bytes, coqutil.Map.Memory.store_Z, coqutil.Map.Memory.store_bytes in E.
    destruct (coqutil.Map.Memory.load_bytes m a (length (LittleEndianList.le_split n (Zmod.unsigned v)))) eqn:E0;
      [|discriminate].
    injection E as <-.
    change (map.get (map.putmany m (map.of_list_word_at a (LittleEndianList.le_split n (Zmod.unsigned v)))) x <> None).
    assert (Hpos : 0 < 32) by lia.
    assert (Hd' : map.get (map.of_list_word_at a (LittleEndianList.le_split n (Zmod.unsigned v))) x <> None).
    { apply (proj2 (map.get_of_list_word_at_domain Hpos a _ x)).
      rewrite LittleEndianList.length_le_split. unfold inwin in Hin. pose proof (Zmod.unsigned_range (Zmod.sub x a)) as Rr; lia. }
    destruct (map.get (map.of_list_word_at a (LittleEndianList.le_split n (Zmod.unsigned v))) x) as [b|] eqn:G0;
      [|contradiction].
    rewrite map.get_putmany_dec, G0. discriminate. }
  destruct Hd as [_ Hd]. destruct (map.get m' x) as [b|] eqn:Eb; [|contradiction].
  destruct (Hd x b Eb) as (v' & Hv). rewrite Hv. discriminate.
Qed.

Lemma mod_win (M ux ua n : Z) :
  0 <= ux < M -> 0 <= ua < M -> ua + n <= M ->
  (ux - ua) mod M < n -> ua <= ux < ua + n.
Proof.
  intros Hx Ha Hn H. destruct (Z_lt_ge_dec ux ua) as [Hl | Hl].
  - exfalso. assert (E : (ux - ua) mod M = ux - ua + M).
    { rewrite <- (Z.mod_add (ux - ua) 1 M) by lia. rewrite Z.mul_1_l. apply Z.mod_small; lia. }
    lia.
  - rewrite Z.mod_small in H by lia. lia.
Qed.

Lemma win_hi c0 (a x : word) n :
  Win c0 a n -> inwin (width := 32) a x n -> ~ OwnStH c0 x -> 0x10000 <= Zmod.unsigned x.
Proof.
  intros Hw Hin Hx. unfold inwin in Hin. rewrite Zmod.unsigned_sub in Hin.
  pose proof (Zmod.unsigned_range x) as Rx. pose proof (Zmod.unsigned_range a) as Ra.
  destruct Hw as [(C & A1 & A2) | (C & A1 & A2)].
  - exfalso. apply Hx. left. left. refine (conj C (conj _ _));
    match type of Hin with (?X - ?Y) mod ?M < _ => pose proof (mod_win M X Y (Z.of_nat n) ltac:(lia) ltac:(lia) ltac:(lia) Hin) end; lia.
  - destruct (Z_lt_ge_dec (Zmod.unsigned x) 0x10000) as [H | H]; [|lia].
    exfalso.
    match type of Hin with (?X - ?Y) mod ?M < _ => pose proof (mod_win M X Y (Z.of_nat n) ltac:(lia) ltac:(lia) ltac:(lia) Hin) as Hw end.
    apply Hx. destruct (Z_lt_ge_dec (Zmod.unsigned x) 0x8000) as [H8 | H8].
    + left. right. refine (conj C (conj _ _)); lia.
    + right. unfold HiRam. lia.
Qed.

Lemma store_hi c0 n cc (a : word) (v : bits (8 * Z.of_nat n)) (b : RiscvMachine) Q :
  Win c0 a n -> HiNoneM (getMem b) -> MinimalMMIO.store n cc a v b Q ->
  MinimalMMIO.store n cc a v b (fun b' => Q b' /\ Rel c0 b b').
Proof.
  intros Hw Hn H. unfold MinimalMMIO.store in *.
  destruct (Memory.store_bytes n (getMem b) a v) as [m'|] eqn:E.
  - refine (conj H _). destruct b.
    cbv [RiscvMachine.getMem RiscvMachine.withXAddrs RiscvMachine.withMem] in E, Hn |- *.
    refine (conj (Memory.store_bytes_preserves_domain _ _ _ _ _ E) _).
    intros x Hx.
    destruct (Z_lt_ge_dec (Zmod.unsigned (Zmod.sub x a)) (Z.of_nat n)) as [Hin | Hout].
    + exfalso. pose proof (win_hi c0 a x n Hw Hin Hx) as H8.
      exact (store_bytes_in n _ _ a v x E Hin (Hn x H8)).
    + exact (store_bytes_other (Hw := eq_refl) n _ _ a v x E (fun Hi => ltac:(unfold inwin in Hi; lia))).
  - unfold MinimalMMIO.nonmem_store in *. destruct H as (A & B & C).
    refine (conj A (conj B (conj C _))). destruct b. exact (Rel_refl _ _).
Qed.

Lemma load_hi c0 n s (a : word) (mach : RiscvMachine) (P : bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
  ((s = Fetch -> isXAddr4 a mach.(getXAddrs)) /\ match Memory.load_bytes n mach.(getMem) a with
   | Some v => P v mach | None => MinimalMMIO.nonmem_load n s a mach P end) ->
  ((s = Fetch -> isXAddr4 a mach.(getXAddrs)) /\ match Memory.load_bytes n mach.(getMem) a with
   | Some v => P v mach /\ Rel c0 mach mach
   | None => MinimalMMIO.nonmem_load n s a mach (fun v m => P v m /\ Rel c0 mach m) end).
Proof.
  intros [F Hm]. split; [exact F|].
  destruct (Memory.load_bytes n mach.(getMem) a) as [v|].
  - exact (conj Hm (Rel_refl _ _)).
  - unfold MinimalMMIO.nonmem_load in *. destruct Hm as (A & B & C & D).
    refine (conj A (conj B (conj C _))). intros v Hv. refine (conj (D v Hv) _).
    destruct mach. apply Rel_eq. reflexivity.
Qed.

(** Un rangement visé par la primitive tient dans la fenêtre de [c0]. *)
Definition fpm (c0 : Z) (p : riscv_primitive) : Prop :=
  match p with
  | StoreByte _ a _ => Win c0 a 1
  | StoreHalf _ a _ => Win c0 a 2
  | StoreWord _ a _ => Win c0 a 4
  | _ => True
  end.

Lemma interpret_action_hi c0 p (b : RiscvMachine) PF PA :
  okP p -> fpm c0 p -> HiNoneM (getMem b) -> MinimalMMIO.interpret_action p b PF PA ->
  MinimalMMIO.interpret_action p b (fun r b' => PF r b' /\ Rel c0 b b') (fun b' => PA b' /\ Rel c0 b b').
Proof.
  intros Hok Hfp Hn H.
  destruct p; cbn [okP fpm MinimalMMIO.interpret_action] in *; try contradiction;
    first [ exact (load_hi c0 _ _ _ _ _ H)
          | exact (store_hi c0 _ _ _ _ _ _ Hfp Hn H)
          | (refine (conj H _); destruct b; apply Rel_eq; reflexivity) ].
Qed.

Lemma def_hi cs0 a (b : RiscvMachine) c m PF PA :
  okP a -> fpm (r_pmpcfg0 cs0) a -> pmpsame c cs0 -> HiNoneM (getMem b) ->
  MinimalMMIO.interpret_action a b (fun r b' => PF r (mkPrivMachine b' c m)) (fun b' => PA (mkPrivMachine b' c m)) ->
  MinimalMMIO.interpret_action a b
    (fun r b' => PF r (mkPrivMachine b' c m) /\ pmpsame c cs0 /\ Rel (r_pmpcfg0 cs0) b b' /\ m = m)
    (fun b' => PA (mkPrivMachine b' c m) /\ Rel (r_pmpcfg0 cs0) b b').
Proof.
  intros Hok Hfp Hs Hn H.
  eapply MinimalMMIO.interpret_action_weaken_post; [ | | exact (interpret_action_hi (r_pmpcfg0 cs0) a b _ _ Hok Hfp Hn H) ].
  - intros r b' (Hp & Hl). exact (conj Hp (conj Hs (conj Hl eq_refl))).
  - intros b' Hb'. exact Hb'.
Qed.

Lemma gated_hi cs0 (P : riscv_primitive) src at_ (a : word) (n : nat) (b : RiscvMachine) c PF PA :
  srcok src -> (n = 1 \/ n = 2 \/ n = 4)%nat -> okP P -> ((at_ = Store -> Win (r_pmpcfg0 cs0) a n) -> fpm (r_pmpcfg0 cs0) P) ->
  pmpsame c cs0 -> StConf cs0 -> HiNoneM (getMem b) ->
  (if pmp_gate src c User at_ (regToZ_unsigned a) (Z.of_nat n)
   then MinimalMMIO.interpret_action P b (fun r b' => PF r (mkPrivMachine b' c User)) (fun b' => PA (mkPrivMachine b' c User))
   else PA (pmp_fault (mkPrivMachine b c User) at_ a)) ->
  (if pmp_gate src c User at_ (regToZ_unsigned a) (Z.of_nat n)
   then MinimalMMIO.interpret_action P b
          (fun r b' => PF r (mkPrivMachine b' c User) /\ pmpsame c cs0 /\ Rel (r_pmpcfg0 cs0) b b' /\ User = User)
          (fun b' => PA (mkPrivMachine b' c User) /\ Rel (r_pmpcfg0 cs0) b b')
   else PA (pmp_fault (mkPrivMachine b c User) at_ a) /\ Rel (r_pmpcfg0 cs0) b (pbase (pmp_fault (mkPrivMachine b c User) at_ a))).
Proof.
  intros Hsrc Hn Hok Hfp Hs Hnl Hh H.
  destruct (pmp_gate src c User at_ (regToZ_unsigned a) (Z.of_nat n)) eqn:Hg.
  - assert (Hb : at_ = Store -> Win (r_pmpcfg0 cs0) a n).
    { intros ->. apply (Hnl a n Hn). rewrite <- (pmpsame_okR _ _ _ _ _ Hs).
      destruct src; cbn in Hsrc; try contradiction;
        first [ exact Hg | (cbv [pmp_gate] in Hg; rewrite data_mode_U in Hg; exact Hg) ]. }
    exact (def_hi cs0 P b c User PF PA Hok (Hfp Hb) Hs Hh H).
  - refine (conj H _). destruct b. apply Rel_eq. reflexivity.
Qed.

Lemma interpret_priv_hi cs0 a (s : PrivMachine) PF PA :
  pmode s = User -> okA a -> pmpsame (pcsrs s) cs0 -> StConf cs0 -> HiNoneM (getMem (pbase s)) ->
  interpret_priv a s PF PA ->
  interpret_priv a s (fun r t => PF r t /\ pmpsame (pcsrs t) cs0 /\ Rel (r_pmpcfg0 cs0) (pbase s) (pbase t) /\ pmode t = pmode s)
                     (fun t => PA t /\ Rel (r_pmpcfg0 cs0) (pbase s) (pbase t)).
Proof.
  intros Hu Hok Hs Hnl Hh H.
  destruct s as [b c m]. cbn [pcsrs pmode pbase] in *. subst m.
  destruct a as [r | r v | s a | s a | s a | s a | s a w | s a w | s a w | s a w | a | a | a | f | f v | | m | i j | ev | | a | | | T];
    cbn [okA okP] in Hok; try contradiction; cbn [interpret_priv pcsrs pmode pbase] in H |- *.
  all: cbv [withBase] in H |- *; cbn [pcsrs pmode pbase] in *.
  all: try (eapply def_hi; [ exact I | exact I | exact Hs | exact Hh | exact H ]).
  all: try (cbn [MinimalMMIO.interpret_action] in H; contradiction).
  all: try (exact (gated_hi cs0 (LoadByte s a) s (ld_access s) a 1%nat b c _ _ Hok (or_introl eq_refl) Hok (fun _ => I) Hs Hnl Hh H)).
  all: try (exact (gated_hi cs0 (LoadHalf s a) s (ld_access s) a 2%nat b c _ _ Hok (or_intror (or_introl eq_refl)) Hok (fun _ => I) Hs Hnl Hh H)).
  all: try (exact (gated_hi cs0 (LoadWord s a) s (ld_access s) a 4%nat b c _ _ Hok (or_intror (or_intror eq_refl)) Hok (fun _ => I) Hs Hnl Hh H)).
  all: try (exact (gated_hi cs0 (StoreByte s a w) s Store a 1%nat b c _ _ Hok (or_introl eq_refl) Hok (fun H => H eq_refl) Hs Hnl Hh H)).
  all: try (exact (gated_hi cs0 (StoreHalf s a w) s Store a 2%nat b c _ _ Hok (or_intror (or_introl eq_refl)) Hok (fun H => H eq_refl) Hs Hnl Hh H)).
  all: try (exact (gated_hi cs0 (StoreWord s a w) s Store a 4%nat b c _ _ Hok (or_intror (or_intror eq_refl)) Hok (fun H => H eq_refl) Hs Hnl Hh H)).
  - (* GetCSRField *)
    destruct (regs_get c f) as [x|]; [ | exact H ].
    exact (conj H (conj Hs (conj (Rel_refl _ _) eq_refl))).
  - (* SetCSRField *)
    assert (Hn : npmpf f) by exact Hok.
    destruct (regs_set c f v) as [r|] eqn:E; [ | exact H ].
    exact (conj H (conj (pmpsame_trans _ _ _ (regs_set_pmp _ _ _ _ Hn E) Hs) (conj (Rel_refl _ _) eq_refl))).
  - (* GetPrivMode *)
    exact (conj H (conj Hs (conj (Rel_refl _ _) eq_refl))).
  - (* EndCycleEarly *)
    destruct H as [Ht H]. refine (conj Ht (conj H _)).
    cbv [finalize_trap]. cbn [pbase]. destruct b. apply Rel_eq. reflexivity.
Qed.

(** [HiRel cs0 s t] : [t] est un état utilisateur aux registres PMP de [cs0] dont la mémoire est liée à celle de [s]. *)
Definition HiRel (cs0 : PrivRegs) (s t : MPrivMachine) : Prop :=
  pmpsame (mpcsrs t) cs0 /\ Rel (r_pmpcfg0 cs0) (getMachine (mpbase s)) (getMachine (mpbase t)) /\ mpmode t = mpmode s.

Lemma HiRel_refl cs0 s : pmpsame (mpcsrs s) cs0 -> HiRel cs0 s s.
Proof. intros H. exact (conj H (conj (Rel_refl _ _) eq_refl)). Qed.

Lemma HiRel_trans cs0 s1 s2 s3 : HiRel cs0 s1 s2 -> HiRel cs0 s2 s3 -> HiRel cs0 s1 s3.
Proof.
  intros (A1 & A2 & A3) (B1 & B2 & B3). exact (conj B1 (conj (Rel_trans _ _ _ _ A2 B2) (eq_trans B3 A3))).
Qed.

Lemma sat_hi cs0 {A} Q (m : M A) : OkQ Q m -> StConf cs0 ->
  forall s (PF : A -> MPrivMachine -> Prop) PA, mpmode s = User -> pmpsame (mpcsrs s) cs0 -> HiNone s ->
  mcomp_sat_priv m s PF PA ->
  mcomp_sat_priv m s (fun r t => PF r t /\ HiRel cs0 s t)
    (fun t => PA t /\ Rel (r_pmpcfg0 cs0) (getMachine (mpbase s)) (getMachine (mpbase t))).
Proof.
  intros Hm Hnl. induction Hm as [x Hx | f p k Hp Hk IH | f k Hk IH | f e k]; intros s PF PA Hu Hs Hh H.
  - exact (conj H (HiRel_refl cs0 s Hs)).
  - cbv [mcomp_sat_priv free.interpret] in H |- *. cbn [free.interpret_fix free.interpret_body] in H |- *.
    cbv [interp_action_priv] in H |- *.
    pose proof (interpret_priv_hi cs0 (snd (f, p)) (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) _ _ Hu (okP_okA p Hp) Hs Hnl Hh H) as H1.
    eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact H1 ].
    + intros r q (Hq & Hs' & Hl & Hmo).
      cbn [pbase pcsrs pmode] in Hl, Hmo, Hs'.
      assert (Hh' : HiNone (rewrap (f, p) s q)) by exact (HiNone_dom _ _ (proj1 Hl) Hh).
      pose proof (IH r (rewrap (f, p) s q) PF PA (eq_trans Hmo Hu) Hs' Hh' Hq) as Hk'.
      eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact Hk' ].
      * intros v t (Hv & (Ht1 & Ht2 & Ht3)). refine (conj Hv _).
        refine (conj Ht1 (conj (Rel_trans _ _ _ _ Hl Ht2) (eq_trans Ht3 _))).
        cbn [rewrap mpmode pmode]. exact Hmo.
      * intros t (Ht & Ht2). refine (conj Ht (Rel_trans _ _ _ _ Hl Ht2)).
    + intros q (Hq & Hl). exact (conj Hq Hl).
  - cbv [mcomp_sat_priv free.interpret] in H |- *. cbn [free.interpret_fix free.interpret_body] in H |- *.
    cbv [interp_action_priv] in H |- *. cbn [interpret_priv snd] in H |- *.
    rewrite Hu in H |- *.
    pose proof (IH (rewrap (f, GetPrivMode) s (mkPrivMachine (mpbase s) (mpcsrs s) User)) PF PA eq_refl) as H1.
    cbn [rewrap mpbase mpcsrs mpmode] in H1, H.
    pose proof (H1 Hs Hh H) as H2.
    eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact H2 ].
    + intros v t (Hv & (Ht1 & Ht2 & Ht3)). refine (conj Hv (conj Ht1 (conj Ht2 (eq_trans Ht3 (eq_sym Hu))))).
    + intros t (Ht & Ht2). exact (conj Ht Ht2).
  - cbv [mcomp_sat_priv free.interpret] in H |- *. cbn [free.interpret_fix free.interpret_body] in H |- *.
    cbv [interp_action_priv] in H |- *.
    pose proof (interpret_priv_hi cs0 (snd (f, EndCycleEarly e)) (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) _ _ Hu I Hs Hnl Hh H) as H1.
    cbn [interpret_priv snd] in H1 |- *.
    destruct H1 as [Ht (Hp & Hl)]. refine (conj Ht (conj Hp _)).
    cbn [rewrap mpbase getMachine pbase] in Hl |- *. exact Hl.
Qed.

(** Une instruction du mode U sous une PMP à fenêtres confinées ne change, hors de la pile, aucun octet de RAM. *)
Lemma run1_hi cs0 (s : MPrivMachine) PF PA :
  StConf cs0 -> mpmode s = User -> pmpsame (mpcsrs s) cs0 -> HiNone s ->
  mcomp_sat_priv (run1 RV32IM : M unit) s PF PA ->
  mcomp_sat_priv (run1 RV32IM : M unit) s (fun r t => PF r t /\ HiRel cs0 s t)
    (fun t => PA t /\ Rel (r_pmpcfg0 cs0) (getMachine (mpbase s)) (getMachine (mpbase t))).
Proof.
  intros Hnl Hu Hs Hh H. exact (sat_hi cs0 _ _ (OK_run1 (Hw := eq_refl)) Hnl s PF PA Hu Hs Hh H).
Qed.

(** [KNodeInvL.UT_XSI_PCNAL] avec, dans l'invariant de nœud, [MemHi s0 u] et [HiNone u] ([StConf] et [HiNone s0] à la
    place de [NoLoSt] ; [MemLo] se déduit de [MemHi] : [MemHi_MemLo], gardé dans l'énoncé pour les appelants). *)
Theorem UT_XSI_PCNALH K mem0 xa0 s0 P Q :
  mpmode s0 = User -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 -> NN s0 -> AlPc s0 -> NoMMIO (mpcsrs s0) ->
  StConf (mpcsrs s0) -> HiNone s0 ->
  UT s0 P -> (forall t, P t -> runsTo XSI t Q) ->
  (forall u b, UT u P -> PC K s0 u -> Unch mem0 xa0 u -> NN u -> AlPc u -> LogSame s0 u -> MemLo s0 u ->
     MemHi s0 u -> HiNone u ->
     irq_taken b u -> r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
  runsTo XSI s0 Q.
Proof.
  intros Hm HK HU0 HN0 HA0 Hnm Hnl Hh0 HUT Hc Hi.
  refine (UT_XSI_I (fun u => PC K s0 u /\ Unch mem0 xa0 u /\ NN u /\ AlPc u /\ LogSame s0 u /\ MemLo s0 u
                             /\ MemHi s0 u /\ HiNone u) s0 P Q HUT
            (conj (PC_refl K s0) (conj HU0 (conj HN0 (conj HA0 (conj eq_refl (conj (LoSame_refl _)
               (conj (RelM_refl _ _) Hh0))))))) _ Hc _).
  - intros u mid (Hpc & Hun & Hn & Ha & Hl & Hlo & Hhi & Hhn) Hmu Hs.
    pose proof Hpc as (_ & Hcs & Hmd).
    assert (Hps : pmpsame (mpcsrs u) (mpcsrs s0)) by (rewrite Hcs; exact (pmpsame_refl _)).
    pose proof (run1_NN u _ _ Hs) as H1.
    pose proof (run1_al (Hw := eq_refl) (mpcsrs u) u _ _ (conj Hmu eq_refl) (NA_of_NN_Al u Hn Ha) H1) as H1a.
    pose proof (run1_log (mpcsrs s0) u _ _ Hnm Hmu Hps H1a) as H1l.
    pose proof (run1_hi (mpcsrs s0) u _ _ Hnl Hmu Hps Hhn H1l) as H1m.
    pose proof (run1_upc (Hw := eq_refl) K (mpcsrs s0) u
                  (fun _ t => (((mid t /\ NN t) /\ AlPc t) /\ LRel (mpcsrs s0) u t) /\ HiRel (mpcsrs s0) u t)
                  (fun t => ((mid t /\ NN t) /\ getLog (getMachine (mpbase t)) = getLog (getMachine (mpbase u)))
                            /\ Rel (r_pmpcfg0 (mpcsrs s0)) (getMachine (mpbase u)) (getMachine (mpbase t)))
                  HK (conj Hmu Hcs) H1m) as H2.
    pose proof (sat_unch (Hw := eq_refl) mem0 xa0 (run1 RV32IM : M unit) u _ _ Hun H2) as H3.
    unfold sat_step. eapply sat_weaken; [ | | exact H3 ].
    + intros r t ((((((Ht & Hn') & Ha') & (_ & Hl' & _)) & (_ & Hm1 & _)) & Hp) & Hu).
      assert (Hhi' : MemHi s0 t) by exact (RelM_trans _ _ _ _ Hhi Hm1).
      split; [exact Ht | left; exact (conj (PC_trans K _ _ _ Hpc Hp) (conj Hu (conj Hn' (conj Ha' (conj (eq_trans Hl' Hl)
        (conj (MemHi_MemLo s0 t Hhi') (conj Hhi' (HiNone_dom _ _ (proj1 Hm1) Hhn))))))))].
    + intros t (((((Ht & Hn') & _) & _) & Hm' & _) & Hu). split; [exact Ht | right; exact Hm'].
  - intros u b HUu (Hpc & Hun & Hn & Ha & Hl & Hlo & Hhi & Hhn) Ht.
    exact (Hi u b HUu Hpc Hun Hn Ha Hl Hlo Hhi Hhn Ht).
Qed.

Print Assumptions StConf_of_hw.
Print Assumptions run1_hi.
Print Assumptions UT_XSI_PCNALH.
