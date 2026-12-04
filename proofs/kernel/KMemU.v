(** * Interruptions, phase 2, lot L4 (c-3), (H2) [Hprog] : le mode U ne modifie aucun octet sous 0x4000.

    [NoLoSt cs0] : tout rangement que la PMP de [cs0] permet en mode U tient dans [0x4000, 2^32) ([Bnd]) ; c'est
    [KernelUSys.user_store_confined] pour [PmpAny h] ([NoLoSt_of_hw]).  Alors, pour un calcul [m] de la monade libre qui
    n'appelle que des primitives admises ([OkQ] de [KernelUserNI]), toute issue (normale ou anticipée) de [m] depuis un
    état utilisateur [s] dont les registres PMP sont ceux de [cs0] a, sur [Low] (adresses < 0x4000 : noyau, code et
    données des programmes), les mêmes octets que [s] ([sat_lo]).  Même méthode que [KLogU] (journal) ; [run1_lo] :
    une instruction du mode U.  [MemLo s0 u] : [u] a sur [Low] les octets de [s0]. *)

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
  processor.KernelUProd processor.KernelUSys processor.KernelUSysR processor.Transfer processor.KernelUserNI.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.
Require Import coqutil.Map.Interface.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** Un rangement de [n] octets à l'adresse [a] tient dans [0x4000, 2^32). *)
Definition Bnd (a : word) (n : nat) : Prop := 0x4000 <= Zmod.unsigned a /\ Zmod.unsigned a + Z.of_nat n <= 2 ^ 32.

(** Aucun rangement permis en mode U par la PMP de [cs0] ne touche une adresse sous 0x4000. *)
Definition NoLoSt (cs0 : PrivRegs) : Prop :=
  forall (a : word) (n : nat), (n = 1 \/ n = 2 \/ n = 4)%nat ->
    pmp_okR cs0 User Store (regToZ_unsigned a) (Z.of_nat n) = true -> Bnd a n.

(** [b'] a, sur [Low], les octets de [b]. *)
Definition LoSame (b b' : RiscvMachine) : Prop :=
  forall x : word, Low x -> map.get (getMem b') x = map.get (getMem b) x.

Lemma LoSame_refl b : LoSame b b.
Proof. intros x _. reflexivity. Qed.

Lemma LoSame_trans b1 b2 b3 : LoSame b1 b2 -> LoSame b2 b3 -> LoSame b1 b3.
Proof. intros H1 H2 x Hx. exact (eq_trans (H2 x Hx) (H1 x Hx)). Qed.

(** [NoLoSt] pour les configurations des processus : [KernelUSys.user_store_confined]. *)
Lemma NoLoSt_of_hw h : PmpAny h -> NoLoSt (of_hw h).
Proof.
  intros HP a n Hn Hok.
  assert (Hsz : 1 <= Z.of_nat n) by (destruct Hn as [-> | [-> | ->]]; cbn; lia).
  assert (Hn4 : Z.of_nat n <= 4) by (destruct Hn as [-> | [-> | ->]]; cbn; lia).
  pose proof (user_store_confined h (regToZ_unsigned a) (Z.of_nat n) HP Hsz Hok) as H.
  assert (Eu : regToZ_unsigned a = Zmod.unsigned a) by reflexivity.
  rewrite Eu in H. unfold Bnd.
  assert (Hbig : 0x10013000 <= 2 ^ 32) by (vm_compute; intro E; discriminate E).
  destruct H as [(_ & A & B) | (_ & A & B)]; (split; [ lia | ]); lia.
Qed.

Lemma store_lo n c (a : word) (v : bits (8 * Z.of_nat n)) (b : RiscvMachine) Q :
  Bnd a n -> MinimalMMIO.store n c a v b Q ->
  MinimalMMIO.store n c a v b (fun b' => Q b' /\ LoSame b b').
Proof.
  intros (Ha & Hb) H. unfold MinimalMMIO.store in *.
  destruct (Memory.store_bytes n (getMem b) a v) as [m'|] eqn:E.
  - refine (conj H _). destruct b. intros x Hx. cbv [RiscvMachine.getMem RiscvMachine.withXAddrs RiscvMachine.withMem] in E |- *.
    exact (store_bytes_other (Hw := eq_refl) n _ _ a v x E (not_inwin_low a x n Hx Ha Hb)).
  - unfold MinimalMMIO.nonmem_store in *. destruct H as (A & B & C).
    refine (conj A (conj B (conj C _))). destruct b. intros x _. reflexivity.
Qed.

Lemma load_lo n s (a : word) (mach : RiscvMachine) (P : bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
  ((s = Fetch -> isXAddr4 a mach.(getXAddrs)) /\ match Memory.load_bytes n mach.(getMem) a with
   | Some v => P v mach | None => MinimalMMIO.nonmem_load n s a mach P end) ->
  ((s = Fetch -> isXAddr4 a mach.(getXAddrs)) /\ match Memory.load_bytes n mach.(getMem) a with
   | Some v => P v mach /\ LoSame mach mach
   | None => MinimalMMIO.nonmem_load n s a mach (fun v m => P v m /\ LoSame mach m) end).
Proof.
  intros [F Hm]. split; [exact F|].
  destruct (Memory.load_bytes n mach.(getMem) a) as [v|].
  - exact (conj Hm (LoSame_refl _)).
  - unfold MinimalMMIO.nonmem_load in *. destruct Hm as (A & B & C & D).
    refine (conj A (conj B (conj C _))). intros v Hv. refine (conj (D v Hv) _).
    destruct mach. intros x _. reflexivity.
Qed.

(** Un rangement visé par la primitive tient dans [0x4000, 2^32). *)
Definition fpm (p : riscv_primitive) : Prop :=
  match p with
  | StoreByte _ a _ => Bnd a 1
  | StoreHalf _ a _ => Bnd a 2
  | StoreWord _ a _ => Bnd a 4
  | _ => True
  end.

Lemma interpret_action_lo p (b : RiscvMachine) PF PA :
  okP p -> fpm p -> MinimalMMIO.interpret_action p b PF PA ->
  MinimalMMIO.interpret_action p b (fun r b' => PF r b' /\ LoSame b b') (fun b' => PA b' /\ LoSame b b').
Proof.
  intros Hok Hfp H.
  destruct p; cbn [okP fpm MinimalMMIO.interpret_action] in *; try contradiction;
    first [ exact (load_lo _ _ _ _ _ H)
          | exact (store_lo _ _ _ _ _ _ Hfp H)
          | (refine (conj H _); destruct b; intros x _; reflexivity) ].
Qed.

Lemma def_lo cs0 a (b : RiscvMachine) c m PF PA :
  okP a -> fpm a -> pmpsame c cs0 ->
  MinimalMMIO.interpret_action a b (fun r b' => PF r (mkPrivMachine b' c m)) (fun b' => PA (mkPrivMachine b' c m)) ->
  MinimalMMIO.interpret_action a b
    (fun r b' => PF r (mkPrivMachine b' c m) /\ pmpsame c cs0 /\ LoSame b b' /\ m = m)
    (fun b' => PA (mkPrivMachine b' c m) /\ LoSame b b').
Proof.
  intros Hok Hfp Hs H.
  eapply MinimalMMIO.interpret_action_weaken_post; [ | | exact (interpret_action_lo a b _ _ Hok Hfp H) ].
  - intros r b' (Hp & Hl). exact (conj Hp (conj Hs (conj Hl eq_refl))).
  - intros b' Hb'. exact Hb'.
Qed.

Lemma gated_lo cs0 (P : riscv_primitive) src at_ (a : word) (n : nat) (b : RiscvMachine) c PF PA :
  srcok src -> (n = 1 \/ n = 2 \/ n = 4)%nat -> okP P -> ((at_ = Store -> Bnd a n) -> fpm P) -> pmpsame c cs0 -> NoLoSt cs0 ->
  (if pmp_gate src c User at_ (regToZ_unsigned a) (Z.of_nat n)
   then MinimalMMIO.interpret_action P b (fun r b' => PF r (mkPrivMachine b' c User)) (fun b' => PA (mkPrivMachine b' c User))
   else PA (pmp_fault (mkPrivMachine b c User) at_ a)) ->
  (if pmp_gate src c User at_ (regToZ_unsigned a) (Z.of_nat n)
   then MinimalMMIO.interpret_action P b
          (fun r b' => PF r (mkPrivMachine b' c User) /\ pmpsame c cs0 /\ LoSame b b' /\ User = User)
          (fun b' => PA (mkPrivMachine b' c User) /\ LoSame b b')
   else PA (pmp_fault (mkPrivMachine b c User) at_ a) /\ LoSame b (pbase (pmp_fault (mkPrivMachine b c User) at_ a))).
Proof.
  intros Hsrc Hn Hok Hfp Hs Hnl H.
  destruct (pmp_gate src c User at_ (regToZ_unsigned a) (Z.of_nat n)) eqn:Hg.
  - assert (Hb : at_ = Store -> Bnd a n).
    { intros ->. apply (Hnl a n Hn). rewrite <- (pmpsame_okR _ _ _ _ _ Hs).
      destruct src; cbn in Hsrc; try contradiction;
        first [ exact Hg | (cbv [pmp_gate] in Hg; rewrite data_mode_U in Hg; exact Hg) ]. }
    exact (def_lo cs0 P b c User PF PA Hok (Hfp Hb) Hs H).
  - refine (conj H _). destruct b. intros x _. reflexivity.
Qed.

Lemma interpret_priv_lo cs0 a (s : PrivMachine) PF PA :
  pmode s = User -> okA a -> pmpsame (pcsrs s) cs0 -> NoLoSt cs0 ->
  interpret_priv a s PF PA ->
  interpret_priv a s (fun r t => PF r t /\ pmpsame (pcsrs t) cs0 /\ LoSame (pbase s) (pbase t) /\ pmode t = pmode s)
                     (fun t => PA t /\ LoSame (pbase s) (pbase t)).
Proof.
  intros Hu Hok Hs Hnl H.
  destruct s as [b c m]. cbn [pcsrs pmode pbase] in *. subst m.
  destruct a as [r | r v | s a | s a | s a | s a | s a w | s a w | s a w | s a w | a | a | a | f | f v | | m | i j | ev | | a | | | T];
    cbn [okA okP] in Hok; try contradiction; cbn [interpret_priv pcsrs pmode pbase] in H |- *.
  all: cbv [withBase] in H |- *; cbn [pcsrs pmode pbase] in *.
  all: try (eapply def_lo; [ exact I | exact I | exact Hs | exact H ]).
  all: try (cbn [MinimalMMIO.interpret_action] in H; contradiction).
  all: try (exact (gated_lo cs0 (LoadByte s a) s (ld_access s) a 1%nat b c _ _ Hok (or_introl eq_refl) Hok (fun _ => I) Hs Hnl H)).
  all: try (exact (gated_lo cs0 (LoadHalf s a) s (ld_access s) a 2%nat b c _ _ Hok (or_intror (or_introl eq_refl)) Hok (fun _ => I) Hs Hnl H)).
  all: try (exact (gated_lo cs0 (LoadWord s a) s (ld_access s) a 4%nat b c _ _ Hok (or_intror (or_intror eq_refl)) Hok (fun _ => I) Hs Hnl H)).
  all: try (exact (gated_lo cs0 (StoreByte s a w) s Store a 1%nat b c _ _ Hok (or_introl eq_refl) Hok (fun H => H eq_refl) Hs Hnl H)).
  all: try (exact (gated_lo cs0 (StoreHalf s a w) s Store a 2%nat b c _ _ Hok (or_intror (or_introl eq_refl)) Hok (fun H => H eq_refl) Hs Hnl H)).
  all: try (exact (gated_lo cs0 (StoreWord s a w) s Store a 4%nat b c _ _ Hok (or_intror (or_intror eq_refl)) Hok (fun H => H eq_refl) Hs Hnl H)).
  - (* GetCSRField *)
    destruct (regs_get c f) as [x|]; [ | exact H ].
    exact (conj H (conj Hs (conj (LoSame_refl _) eq_refl))).
  - (* SetCSRField *)
    assert (Hn : npmpf f) by exact Hok.
    destruct (regs_set c f v) as [r|] eqn:E; [ | exact H ].
    exact (conj H (conj (pmpsame_trans _ _ _ (regs_set_pmp _ _ _ _ Hn E) Hs) (conj (LoSame_refl _) eq_refl))).
  - (* GetPrivMode *)
    exact (conj H (conj Hs (conj (LoSame_refl _) eq_refl))).
  - (* EndCycleEarly *)
    destruct H as [Ht H]. refine (conj Ht (conj H _)).
    cbv [finalize_trap]. cbn [pbase]. destruct b. intros x _. reflexivity.
Qed.

(** [LoRel cs0 s t] : [t] est un état utilisateur qui a, sur [Low], les octets de [s], aux registres PMP de [cs0]. *)
Definition LoRel (cs0 : PrivRegs) (s t : MPrivMachine) : Prop :=
  pmpsame (mpcsrs t) cs0 /\ LoSame (getMachine (mpbase s)) (getMachine (mpbase t)) /\ mpmode t = mpmode s.

Lemma LoRel_refl cs0 s : pmpsame (mpcsrs s) cs0 -> LoRel cs0 s s.
Proof. intros H. exact (conj H (conj (LoSame_refl _) eq_refl)). Qed.

Lemma LoRel_trans cs0 s1 s2 s3 : LoRel cs0 s1 s2 -> LoRel cs0 s2 s3 -> LoRel cs0 s1 s3.
Proof.
  intros (A1 & A2 & A3) (B1 & B2 & B3). exact (conj B1 (conj (LoSame_trans _ _ _ A2 B2) (eq_trans B3 A3))).
Qed.

Lemma sat_lo cs0 {A} Q (m : M A) : OkQ Q m -> NoLoSt cs0 ->
  forall s (PF : A -> MPrivMachine -> Prop) PA, mpmode s = User -> pmpsame (mpcsrs s) cs0 ->
  mcomp_sat_priv m s PF PA ->
  mcomp_sat_priv m s (fun r t => PF r t /\ LoRel cs0 s t) (fun t => PA t /\ LoSame (getMachine (mpbase s)) (getMachine (mpbase t))).
Proof.
  intros Hm Hnl. induction Hm as [x Hx | f p k Hp Hk IH | f k Hk IH | f e k]; intros s PF PA Hu Hs H.
  - exact (conj H (LoRel_refl cs0 s Hs)).
  - cbv [mcomp_sat_priv free.interpret] in H |- *. cbn [free.interpret_fix free.interpret_body] in H |- *.
    cbv [interp_action_priv] in H |- *.
    pose proof (interpret_priv_lo cs0 (snd (f, p)) (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) _ _ Hu (okP_okA p Hp) Hs Hnl H) as H1.
    eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact H1 ].
    + intros r q (Hq & Hs' & Hl & Hmo).
      cbn [pbase pcsrs pmode] in Hl, Hmo, Hs'.
      pose proof (IH r (rewrap (f, p) s q) PF PA (eq_trans Hmo Hu) Hs' Hq) as Hk'.
      eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact Hk' ].
      * intros v t (Hv & (Ht1 & Ht2 & Ht3)). refine (conj Hv _).
        refine (conj Ht1 (conj (LoSame_trans _ _ _ Hl Ht2) (eq_trans Ht3 _))).
        cbn [rewrap mpmode pmode]. exact Hmo.
      * intros t (Ht & Ht2). refine (conj Ht (LoSame_trans _ _ _ Hl Ht2)).
    + intros q (Hq & Hl). exact (conj Hq Hl).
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
    pose proof (interpret_priv_lo cs0 (snd (f, EndCycleEarly e)) (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) _ _ Hu I Hs Hnl H) as H1.
    cbn [interpret_priv snd] in H1 |- *.
    destruct H1 as [Ht (Hp & Hl)]. refine (conj Ht (conj Hp _)).
    cbn [rewrap mpbase getMachine pbase] in Hl |- *. exact Hl.
Qed.

(** Une instruction du mode U sous une PMP qui interdit les rangements sous 0x4000 ne change pas les octets de [Low]. *)
Lemma run1_lo cs0 (s : MPrivMachine) PF PA :
  NoLoSt cs0 -> mpmode s = User -> pmpsame (mpcsrs s) cs0 ->
  mcomp_sat_priv (run1 RV32IM : M unit) s PF PA ->
  mcomp_sat_priv (run1 RV32IM : M unit) s (fun r t => PF r t /\ LoRel cs0 s t)
    (fun t => PA t /\ LoSame (getMachine (mpbase s)) (getMachine (mpbase t))).
Proof.
  intros Hnl Hu Hs H. exact (sat_lo cs0 _ _ (OK_run1 (Hw := eq_refl)) Hnl s PF PA Hu Hs H).
Qed.

Print Assumptions NoLoSt_of_hw.
Print Assumptions sat_lo.
Print Assumptions run1_lo.
