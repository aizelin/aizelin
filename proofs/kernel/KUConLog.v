(** * Interruptions, phase 2, (c2) point (1) : le journal d'un nœud de la phase utilisateur est croissant.

    Conception (note 29e relais).  Le journal du consommateur change dans sa phase (PMP [cfgP1], qui admet le port) :
    [KLogU.sat_log] ne s'y applique pas.  Ici, sans [NoMMIO] :
    - [run1_logx] : une instruction du mode U, sous toute PMP, étend le journal : [getLog t = k ++ getLog s]
      ([LExt]) ; seuls les accès MMIO (chargement ou rangement) ajoutent un évènement en tête.
    - [UT_logx] : si [UT u P], tout état de [P] atteint depuis [u] par des pas du mode U a un journal qui étend celui
      de [u] (induction sur [UT], à la manière de [UT_XSI_I] sans interruption) ; mode M : l'état de [P] est atteint
      par [UT_machine] et garde le journal.
    - [logx_dicho] : si le journal de départ [lg0] est étendu par [log u], et [log u] étendu par le journal final
      [F] avec [|F| <= |lg0| + 1], alors [log u = lg0] ou [log u = F] : le journal d'un nœud est « avant le [sw] au
      port » ou « après », sans analyse des pc. *)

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

Require Import KCompile KImageStat KImageEx KImageHex KImageHex2 KReset KHwMem KHwMie KHwInvI KUserPC KIrqPhase KIrqDrive.
Require Import KChain6 KChain8 KUCon KStepIA KNodeInv KUserAl KNodeInvA KLogU KMemU KNodeInvL KMemHi.

Open Scope Z_scope. Open Scope list_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** [l'] Ã©tend [l] : des Ã©vÃ¨nements ont Ã©tÃ© ajoutÃ©s en tÃªte. *)
Definition LExt (l l' : list LogItem) : Prop := exists k, l' = k ++ l.

Lemma LExt_refl l : LExt l l. Proof. exists nil. reflexivity. Qed.
Lemma LExt_trans l1 l2 l3 : LExt l1 l2 -> LExt l2 l3 -> LExt l1 l3.
Proof. intros (k & ->) (k' & ->). exists (k' ++ k). rewrite List.app_assoc. reflexivity. Qed.

Lemma storex n c (a : word) (v : bits (8 * Z.of_nat n)) (b : RiscvMachine) Q :
  MinimalMMIO.store n c a v b Q ->
  MinimalMMIO.store n c a v b (fun b' => Q b' /\ LExt (getLog b) (getLog b')).
Proof.
  intros H. unfold MinimalMMIO.store in *.
  destruct (Memory.store_bytes n (getMem b) a v) as [m'|].
  - destruct b. exact (conj H (ex_intro _ nil eq_refl)).
  - unfold MinimalMMIO.nonmem_store in *. destruct H as (A & B & C).
    destruct b. exact (conj A (conj B (conj C (ex_intro _ (_ :: nil) eq_refl)))).
Qed.

Lemma loadx n s (a : word) (mach : RiscvMachine) (P : bits (8 * Z.of_nat n) -> RiscvMachine -> Prop) :
  ((s = Fetch -> isXAddr4 a mach.(getXAddrs)) /\ match Memory.load_bytes n mach.(getMem) a with
   | Some v => P v mach | None => MinimalMMIO.nonmem_load n s a mach P end) ->
  ((s = Fetch -> isXAddr4 a mach.(getXAddrs)) /\ match Memory.load_bytes n mach.(getMem) a with
   | Some v => P v mach /\ LExt (getLog mach) (getLog mach)
   | None => MinimalMMIO.nonmem_load n s a mach (fun v m => P v m /\ LExt (getLog mach) (getLog m)) end).
Proof.
  intros [F Hm]. split; [exact F|].
  destruct (Memory.load_bytes n mach.(getMem) a) as [v|].
  - exact (conj Hm (ex_intro _ nil eq_refl)).
  - unfold MinimalMMIO.nonmem_load in *. destruct Hm as (A & B & E & C).
    destruct mach. exact (conj A (conj B (conj E (fun v Hv => conj (C v Hv) (ex_intro _ (_ :: nil) eq_refl))))).
Qed.

Lemma interpret_action_logx p (b : RiscvMachine) PF PA :
  okP p -> MinimalMMIO.interpret_action p b PF PA ->
  MinimalMMIO.interpret_action p b (fun r b' => PF r b' /\ LExt (getLog b) (getLog b')) (fun b' => PA b' /\ LExt (getLog b) (getLog b')).
Proof.
  intros Hok H.
  destruct p; cbn [okP MinimalMMIO.interpret_action] in *; try contradiction;
    first [ exact (loadx _ _ _ _ _ H)
          | exact (storex _ _ _ _ _ _ H)
          | (refine (conj H (ex_intro _ nil _)); destruct b; reflexivity) ].
Qed.

Lemma def_logx a (b : RiscvMachine) c m PF PA :
  okP a ->
  MinimalMMIO.interpret_action a b (fun r b' => PF r (mkPrivMachine b' c m)) (fun b' => PA (mkPrivMachine b' c m)) ->
  MinimalMMIO.interpret_action a b
    (fun r b' => PF r (mkPrivMachine b' c m) /\ LExt (getLog b) (getLog b') /\ m = m)
    (fun b' => PA (mkPrivMachine b' c m) /\ LExt (getLog b) (getLog b')).
Proof.
  intros Hok H.
  eapply MinimalMMIO.interpret_action_weaken_post; [ | | exact (interpret_action_logx a b _ _ Hok H) ].
  - intros r b' (Hp & Hl). exact (conj Hp (conj Hl eq_refl)).
  - intros b' Hb'. exact Hb'.
Qed.

Lemma gated_logx (P : riscv_primitive) src at_ (a : word) (n : nat) (b : RiscvMachine) c PF PA :
  okP P ->
  (if pmp_gate src c User at_ (regToZ_unsigned a) (Z.of_nat n)
   then MinimalMMIO.interpret_action P b (fun r b' => PF r (mkPrivMachine b' c User)) (fun b' => PA (mkPrivMachine b' c User))
   else PA (pmp_fault (mkPrivMachine b c User) at_ a)) ->
  (if pmp_gate src c User at_ (regToZ_unsigned a) (Z.of_nat n)
   then MinimalMMIO.interpret_action P b
          (fun r b' => PF r (mkPrivMachine b' c User) /\ LExt (getLog b) (getLog b') /\ User = User)
          (fun b' => PA (mkPrivMachine b' c User) /\ LExt (getLog b) (getLog b'))
   else PA (pmp_fault (mkPrivMachine b c User) at_ a) /\ LExt (getLog b) (getLog (pbase (pmp_fault (mkPrivMachine b c User) at_ a)))).
Proof.
  intros Hok H.
  destruct (pmp_gate src c User at_ (regToZ_unsigned a) (Z.of_nat n)) eqn:Hg.
  - exact (def_logx P b c User PF PA Hok H).
  - refine (conj H _). destruct b. exact (ex_intro _ nil eq_refl).
Qed.

Lemma interpret_priv_logx a (s : PrivMachine) PF PA :
  pmode s = User -> okA a ->
  interpret_priv a s PF PA ->
  interpret_priv a s (fun r t => PF r t /\ LExt (getLog (pbase s)) (getLog (pbase t)) /\ pmode t = pmode s)
                     (fun t => PA t /\ LExt (getLog (pbase s)) (getLog (pbase t))).
Proof.
  intros Hu Hok H.
  destruct s as [b c m]. cbn [pcsrs pmode pbase] in *. subst m.
  destruct a as [r | r v | s a | s a | s a | s a | s a w | s a w | s a w | s a w | a | a | a | f | f v | | m | i j | ev | | a | | | T];
    cbn [okA okP] in Hok; try contradiction; cbn [interpret_priv pcsrs pmode pbase] in H |- *.
  all: cbv [withBase] in H |- *; cbn [pcsrs pmode pbase] in *.
  all: try (cbn [MinimalMMIO.interpret_action] in H; contradiction).
  all: try (exact (gated_logx (LoadByte s a) s (ld_access s) a 1%nat b c _ _ Hok H)).
  all: try (exact (gated_logx (LoadHalf s a) s (ld_access s) a 2%nat b c _ _ Hok H)).
  all: try (exact (gated_logx (LoadWord s a) s (ld_access s) a 4%nat b c _ _ Hok H)).
  all: try (exact (gated_logx (StoreByte s a w) s Store a 1%nat b c _ _ Hok H)).
  all: try (exact (gated_logx (StoreHalf s a w) s Store a 2%nat b c _ _ Hok H)).
  all: try (exact (gated_logx (StoreWord s a w) s Store a 4%nat b c _ _ Hok H)).
  all: try (eapply def_logx; [ exact I | exact H ]).
  - (* GetCSRField *)
    destruct (regs_get c f) as [x|]; [ | exact H ].
    exact (conj H (conj (LExt_refl _) eq_refl)).
  - (* SetCSRField *)
    destruct (regs_set c f v) as [r|]; [ | exact H ].
    exact (conj H (conj (LExt_refl _) eq_refl)).
  - (* GetPrivMode *)
    exact (conj H (conj (LExt_refl _) eq_refl)).
  - (* EndCycleEarly *)
    destruct H as [Ht H]. refine (conj Ht (conj H _)).
    cbv [finalize_trap]. cbn [pbase]. destruct b. exact (ex_intro _ nil eq_refl).
Qed.

(** [LRelX s t] : [t] est un Ã©tat de mÃªme mode que [s], de journal Ã©tendu. *)
Definition LRelX (s t : MPrivMachine) : Prop :=
  LExt (getLog (getMachine (mpbase s))) (getLog (getMachine (mpbase t))) /\ mpmode t = mpmode s.

Lemma LRelX_refl s : LRelX s s. Proof. exact (conj (LExt_refl _) eq_refl). Qed.
Lemma LRelX_trans s1 s2 s3 : LRelX s1 s2 -> LRelX s2 s3 -> LRelX s1 s3.
Proof. intros (A1 & A2) (B1 & B2). exact (conj (LExt_trans _ _ _ A1 B1) (eq_trans B2 A2)). Qed.

Lemma sat_logx {A} Q (m : M A) : OkQ Q m ->
  forall s (PF : A -> MPrivMachine -> Prop) PA, mpmode s = User ->
  mcomp_sat_priv m s PF PA ->
  mcomp_sat_priv m s (fun r t => PF r t /\ LRelX s t)
    (fun t => PA t /\ LExt (getLog (getMachine (mpbase s))) (getLog (getMachine (mpbase t)))).
Proof.
  intros Hm. induction Hm as [x Hx | f p k Hp Hk IH | f k Hk IH | f e k]; intros s PF PA Hu H.
  - exact (conj H (LRelX_refl s)).
  - cbv [mcomp_sat_priv free.interpret] in H |- *. cbn [free.interpret_fix free.interpret_body] in H |- *.
    cbv [interp_action_priv] in H |- *.
    pose proof (interpret_priv_logx (snd (f, p)) (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) _ _ Hu (okP_okA p Hp) H) as H1.
    eapply (interpret_priv_weaken_post _ _ _ _ _); [ | | exact H1 ].
    + intros r q (Hq & Hl & Hmo).
      cbn [pbase pcsrs pmode] in Hl, Hmo.
      pose proof (IH r (rewrap (f, p) s q) PF PA (eq_trans Hmo Hu) Hq) as Hk'.
      eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact Hk' ].
      * intros v t (Hv & (Ht1 & Ht2)). refine (conj Hv _).
        refine (conj (LExt_trans _ _ _ _ Ht1) (eq_trans Ht2 _)).
        -- cbn [rewrap mpbase getMachine pbase]. exact Hl.
        -- cbn [rewrap mpmode pmode]. exact Hmo.
      * intros t (Ht & Ht2). refine (conj Ht (LExt_trans _ _ _ _ Ht2)).
        cbn [rewrap mpbase getMachine pbase]. exact Hl.
    + intros q (Hq & Hl). exact (conj Hq Hl).
  - cbv [mcomp_sat_priv free.interpret] in H |- *. cbn [free.interpret_fix free.interpret_body] in H |- *.
    cbv [interp_action_priv] in H |- *. cbn [interpret_priv snd] in H |- *.
    rewrite Hu in H |- *.
    pose proof (IH (rewrap (f, GetPrivMode) s (mkPrivMachine (mpbase s) (mpcsrs s) User)) PF PA eq_refl) as H1.
    cbn [rewrap mpbase mpcsrs mpmode] in H1, H.
    pose proof (H1 H) as H2.
    eapply (free.interpret_weaken_post interp_action_priv interp_action_priv_weaken_post); [ | | exact H2 ].
    + intros v t (Hv & (Ht1 & Ht2)). refine (conj Hv (conj Ht1 (eq_trans Ht2 (eq_sym Hu)))).
    + intros t (Ht & Ht2). exact (conj Ht Ht2).
  - cbv [mcomp_sat_priv free.interpret] in H |- *. cbn [free.interpret_fix free.interpret_body] in H |- *.
    cbv [interp_action_priv] in H |- *.
    pose proof (interpret_priv_logx (snd (f, EndCycleEarly e)) (mkPrivMachine (getMachine (mpbase s)) (mpcsrs s) (mpmode s)) _ _ Hu I H) as H1.
    cbn [interpret_priv snd] in H1 |- *.
    destruct H1 as [Ht (Hp & Hl)]. refine (conj Ht (conj Hp _)).
    cbn [rewrap mpbase getMachine pbase] in Hl |- *. exact Hl.
Qed.

(** Une instruction du mode U Ã©tend le journal (sous toute PMP). *)
Lemma run1_logx (s : MPrivMachine) PF PA :
  mpmode s = User ->
  mcomp_sat_priv (run1 RV32IM : M unit) s PF PA ->
  mcomp_sat_priv (run1 RV32IM : M unit) s (fun r t => PF r t /\ LRelX s t)
    (fun t => PA t /\ LExt (getLog (getMachine (mpbase s))) (getLog (getMachine (mpbase t)))).
Proof. intros Hu H. exact (sat_logx _ _ (OK_run1 (Hw := eq_refl)) s PF PA Hu H). Qed.

Print Assumptions run1_logx.

(** Le journal ne fait que croÃ®tre le long de [UT] : de tout nÅ“ud [s] (de journal Ã©tendant [B]) Ã  tout Ã©tat d'arrivÃ©e. *)
Lemma UT_logx_gen s P : UT s P -> forall B, LExt B (getLog (getMachine (mpbase s))) ->
  UT s (fun t => P t /\ LExt B (getLog (getMachine (mpbase t)))).
Proof.
  unfold UT. intros H. induction H as [s P HP | s P mid Hs Hmid IH]; intros B HB.
  - apply runsToNonDet.runsToDone. exact (conj HP HB).
  - destruct Hs as [Hu Hs].
    eapply (runsToNonDet.runsToStep _ _ _ (fun t => mid t /\ LExt B (getLog (getMachine (mpbase t))))).
    + refine (conj Hu _).
      pose proof (run1_logx s _ _ Hu Hs) as H1.
      eapply sat_weaken; [ | | exact H1 ].
      * intros r t (Ht & (Hl & _)). exact (conj Ht (LExt_trans _ _ _ HB Hl)).
      * intros t (Ht & Hl). exact (conj Ht (LExt_trans _ _ _ HB Hl)).
    + intros t (Ht & Hl). exact (IH t Ht B Hl).
Qed.

Lemma UT_logx s P : UT s P -> UT s (fun t => P t /\ LExt (getLog (getMachine (mpbase s))) (getLog (getMachine (mpbase t)))).
Proof. intros H. exact (UT_logx_gen s P H _ (LExt_refl _)). Qed.

(** Dichotomie : un journal intermÃ©diaire entre [lg0] et [F], quand [F] ajoute au plus un Ã©vÃ¨nement Ã  [lg0], vaut l'un des deux. *)
Lemma logx_dicho lg0 lu F : LExt lg0 lu -> LExt lu F -> (length F <= S (length lg0))%nat -> lu = lg0 \/ lu = F.
Proof.
  intros (k1 & ->) (k2 & ->) Hl. rewrite List.length_app, List.length_app in Hl.
  destruct k1 as [|e1 k1]; [ left; reflexivity | ].
  destruct k2 as [|e2 k2]; [ right; reflexivity | ].
  cbn [length] in Hl. pose proof (List.length_app) as _. exfalso. cbn in Hl. lia.
Qed.

Print Assumptions UT_logx.
Print Assumptions logx_dicho.

(** [KMemHi.UT_XSI_PCNALH] sans [NoMMIO] ni [LogSame] : le journal du nœud [u] étend celui de [s0] ([LExt]), ce qui vaut
    sous toute PMP (en particulier [cfgP1], qui admet le port).  Le nœud interrompu reçoit aussi [UT u P] (de
    l'induction) : avec [UT_logx], son journal est borné par celui d'arrivée ([logx_dicho]). *)
Theorem UT_XSI_PCNALHL K mem0 xa0 s0 P Q :
  mpmode s0 = User -> HprotC K (mpcsrs s0) -> Unch mem0 xa0 s0 -> NN s0 -> AlPc s0 ->
  StConf (mpcsrs s0) -> HiNone s0 ->
  UT s0 P -> (forall t, P t -> runsTo XSI t Q) ->
  (forall u b, UT u P -> PC K s0 u -> Unch mem0 xa0 u -> NN u -> AlPc u ->
     LExt (getLog (getMachine (mpbase s0))) (getLog (getMachine (mpbase u))) -> MemLo s0 u ->
     MemHi s0 u -> HiNone u ->
     irq_taken b u -> r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) Q) ->
  runsTo XSI s0 Q.
Proof.
  intros Hm HK HU0 HN0 HA0 Hnl Hh0 HUT Hc Hi.
  refine (UT_XSI_I (fun u => PC K s0 u /\ Unch mem0 xa0 u /\ NN u /\ AlPc u
                             /\ LExt (getLog (getMachine (mpbase s0))) (getLog (getMachine (mpbase u))) /\ MemLo s0 u
                             /\ MemHi s0 u /\ HiNone u) s0 P Q HUT
            (conj (PC_refl K s0) (conj HU0 (conj HN0 (conj HA0 (conj (LExt_refl _) (conj (LoSame_refl _)
               (conj (RelM_refl _ _) Hh0))))))) _ Hc _).
  - intros u mid (Hpc & Hun & Hn & Ha & Hl & Hlo & Hhi & Hhn) Hmu Hs.
    pose proof Hpc as (_ & Hcs & Hmd).
    assert (Hps : pmpsame (mpcsrs u) (mpcsrs s0)) by (rewrite Hcs; exact (pmpsame_refl _)).
    pose proof (run1_NN u _ _ Hs) as H1.
    pose proof (run1_al (Hw := eq_refl) (mpcsrs u) u _ _ (conj Hmu eq_refl) (NA_of_NN_Al u Hn Ha) H1) as H1a.
    pose proof (run1_logx u _ _ Hmu H1a) as H1l.
    pose proof (run1_hi (mpcsrs s0) u _ _ Hnl Hmu Hps Hhn H1l) as H1m.
    pose proof (run1_upc (Hw := eq_refl) K (mpcsrs s0) u
                  (fun _ t => (((mid t /\ NN t) /\ AlPc t) /\ LRelX u t) /\ HiRel (mpcsrs s0) u t)
                  (fun t => ((mid t /\ NN t) /\ LExt (getLog (getMachine (mpbase u))) (getLog (getMachine (mpbase t))))
                            /\ Rel (r_pmpcfg0 (mpcsrs s0)) (getMachine (mpbase u)) (getMachine (mpbase t)))
                  HK (conj Hmu Hcs) H1m) as H2.
    pose proof (sat_unch (Hw := eq_refl) mem0 xa0 (run1 RV32IM : M unit) u _ _ Hun H2) as H3.
    unfold sat_step. eapply sat_weaken; [ | | exact H3 ].
    + intros r t ((((((Ht & Hn') & Ha') & (Hl' & _)) & (_ & Hm1 & _)) & Hp) & Hu).
      assert (Hhi' : MemHi s0 t) by exact (RelM_trans _ _ _ _ Hhi Hm1).
      split; [exact Ht | left; exact (conj (PC_trans K _ _ _ Hpc Hp) (conj Hu (conj Hn' (conj Ha' (conj (LExt_trans _ _ _ Hl Hl')
        (conj (MemHi_MemLo s0 t Hhi') (conj Hhi' (HiNone_dom _ _ (proj1 Hm1) Hhn))))))))].
    + intros t (((((Ht & Hn') & _) & _) & Hm' & _) & Hu). split; [exact Ht | right; exact Hm'].
  - intros u b HUu (Hpc & Hun & Hn & Ha & Hl & Hlo & Hhi & Hhn) Ht.
    exact (Hi u b HUu Hpc Hun Hn Ha Hl Hlo Hhi Hhn Ht).
Qed.

Print Assumptions UT_XSI_PCNALHL.

(** Contrat du journal d'un nœud, sous forme de [UT] : si tout état d'arrivée de [P] a le journal [F], qui ajoute au
    plus un évènement à celui de départ [lg0], le journal d'un nœud [u] (qui étend [lg0]) est [lg0] ou [F] pour tout
    état d'arrivée atteint depuis [u]. *)
Lemma UT_node_log lg0 F u P :
  (forall t, P t -> getLog (getMachine (mpbase t)) = F) -> (length F <= S (length lg0))%nat ->
  LExt lg0 (getLog (getMachine (mpbase u))) -> UT u P ->
  UT u (fun t => P t /\ (getLog (getMachine (mpbase u)) = lg0 \/ getLog (getMachine (mpbase u)) = F)).
Proof.
  intros HF Hlen Hl H. pose proof (UT_logx u P H) as H1. unfold UT in *.
  eapply runsToNonDet.runsTo_weaken; [exact H1|].
  intros t (Ht & Hx). refine (conj Ht _).
  rewrite (HF t Ht) in Hx. exact (logx_dicho _ _ _ Hl Hx Hlen).
Qed.

Print Assumptions UT_node_log.
