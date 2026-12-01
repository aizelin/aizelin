(** * Interruptions, phase 2, lot L4 : cadre mémoire d'une phase d'un autre processus et du cycle du noyau.

    Conservation de [PendingB] par une phase de [curp <> p0] puis le cycle du noyau : la mémoire de [p0] visible
    par son PMP ([Acc cs0]) et ses adresses exécutables ne bougent pas.  Ce fichier fournit les morceaux qui ne
    demandent aucune analyse de l'empreinte du noyau :
    - [xs_img2_low] : les adresses exécutables de l'image sont dans [Low] (< 0x4000) ;
    - [trapram_mem_xa] : ce que [TrapRam] (arrivée d'une phase) dit de la mémoire et des adresses exécutables ;
    - [phase_acc_frame] : une phase de configuration [h_pmpcfg0 h0 <> c0] ne change pas [Acc (of_hw hu)]
      ([acc_own_disj] de [KAccReg]) ;
    - [phase_xa_eq] : les adresses exécutables (toutes dans [Low]) sont les mêmes avant et après la phase ;
    - [kfoot_lt] : l'empreinte du noyau est au-dessous de [pr_lo P] ;
    - [cyc_high_frame] : le cycle du noyau ([CycPostI]) ne change pas la mémoire au-dessus de [pr_lo P] ;
    - [acc_hi_after_cycle] : phase puis cycle, la partie de [Acc cs0] au-dessus de [pr_lo P] (et définie) est conservée.

    Restent (voir la note de reprise) : la partie [Acc cs0] au-dessous de [pr_lo P] (octets du code et du rodata, dans
    l'empreinte du noyau), les adresses non définies au-dessus de [pr_lo P] (conservation du domaine par le cycle),
    et les adresses exécutables après le cycle. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import Kernel KCompile KChain4 KChain6 KChain8 KReset KUCon KAccReg KSafeGI KSafeGOI KCfgInj.
Require KHwMie.
Require Import processor.PrivPlatform processor.CsrSpec processor.PmpSpec processor.KernelConf processor.KernelUserNI
  processor.KernelUProd processor.KernelPmpProc processor.KernelPmpSnip processor.KernelUSysR processor.KernelPhase.
Require Import riscv.Platform.FE310ExtSpec.
Require Import coqutil.Map.Interface.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).

Section FrameL4.
  Context {UC : UCon}.
  Local Notation Mm t := (RiscvMachine.getMem (getMachine (mpbase t))).
  Local Notation Xa t := (RiscvMachine.getXAddrs (getMachine (mpbase t))).

  (** Les adresses exécutables de l'image sont au-dessous de 0x4000. *)
  Lemma xs_img2_low x : In x xs_img2 -> Low x.
  Proof.
    intros H. destruct (KHwMie.xs_img2_in x H) as (r & Hr & Hb). unfold Low.
    unfold KHwMie.xranges in Hr. cbn in Hr.
    destruct Hr as [ <- | [ <- | [ <- | [ <- | [ <- | [ <- | [ <- | [ <- | [ ] ] ] ] ] ] ] ] ]; cbn in Hb; refine (Z.lt_le_trans _ _ _ (proj2 Hb) _); cbn; lia.
  Qed.

  (** [TrapRam] : mémoire et adresses exécutables de l'état d'arrêt d'une phase. *)
  Lemma trapram_mem_xa (h0 : HW) mem0 xa0 (t : MPrivMachine) :
    TrapRam h0 mem0 xa0 t ->
    map.same_domain mem0 (Mm t) /\ (forall x, Low x -> map.get (Mm t) x = map.get mem0 x) /\
    (forall x, ~ OwnSt (h_pmpcfg0 h0) x -> map.get (Mm t) x = map.get mem0 x) /\
    (forall x, In x (Xa t) -> In x xa0) /\ (forall x, Low x -> In x xa0 -> In x (Xa t)).
  Proof.
    intros (m & mc & HTS & HR).
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht & _ & _ & _ & Hmem' & Hxa' & _).
    destruct HR as (H1 & H2 & H3 & H4 & H5).
    assert (Hm : Mm t = RiscvMachine.getMem m) by (rewrite Ht; exact Hmem').
    assert (Hx : Xa t = RiscvMachine.getXAddrs m) by (rewrite Ht; exact Hxa').
    rewrite Hm, Hx. exact (conj H1 (conj H2 (conj H5 (conj H3 H4)))).
  Qed.

  (** Une phase d'un processus de configuration PMP différente de celle de [hu] ne change pas la région accessible
      de [hu]. *)
  Lemma phase_acc_frame (h0 hu : HW) mem0 xa0 (t : MPrivMachine) c0 :
    TrapRam h0 mem0 xa0 t -> PmpC c0 hu -> (c0 = cfgP0 \/ c0 = cfgP1 \/ c0 = cfgP2) -> h_pmpcfg0 h0 <> c0 ->
    forall x, Acc (of_hw hu) x -> map.get (Mm t) x = map.get mem0 x.
  Proof.
    intros HT Hp Hc Hne x Hacc. destruct (trapram_mem_xa h0 mem0 xa0 t HT) as (_ & _ & H3 & _ & _).
    apply H3. intros Hown. exact (acc_own_disj hu c0 (h_pmpcfg0 h0) x Hp Hc Hown Hne Hacc).
  Qed.

  (** Les adresses exécutables (toutes dans [Low]) sont les mêmes avant et après la phase. *)
  Lemma phase_xa_eq (h0 : HW) mem0 xa0 (t : MPrivMachine) :
    TrapRam h0 mem0 xa0 t -> (forall x, In x xa0 -> Low x) -> forall x, In x (Xa t) <-> In x xa0.
  Proof.
    intros HT Hlow x. destruct (trapram_mem_xa h0 mem0 xa0 t HT) as (_ & _ & _ & H4 & H5).
    split; [ exact (H4 x) | intros Hx; exact (H5 x (Hlow x Hx) Hx) ].
  Qed.

  (** L'empreinte du noyau est au-dessous de [pr_lo P]. *)
  Lemma kfoot_lt (P : Params) curp ctxs qs R m mc h (x : word) :
    Stat2 P -> Dyn P curp ctxs qs R m mc h -> KFoot P curp ctxs qs x -> Zmod.unsigned x < pr_lo P.
  Proof.
    intros HS2 HD HK.
    destruct HS2 as (HS & _ & _).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_lo].
    destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & _).
    refine (Hklt curp ctxs qs Hl1 Hl2 Hinv x _).
    unfold Kset. left. exact HK.
  Qed.

  (** Le cycle du noyau ne change pas la mémoire (définie) au-dessus de [pr_lo P]. *)
  Lemma cyc_high_frame (P : Params) p0 curp ctxs qs R m mc h tm sf :
    Stat2 P -> Dyn P curp ctxs qs R m mc h -> CycPostI P p0 curp ctxs qs tm sf ->
    forall x : word, pr_lo P <= Zmod.unsigned x -> map.get tm x <> None -> map.get (Mm sf) x = map.get tm x.
  Proof.
    intros HS2 HD HC x Hx Hnn.
    destruct HC as (curp' & ctxs' & qs' & R' & m' & mc' & h2 & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfr & _).
    assert (Hm : Mm sf = RiscvMachine.getMem m') by (rewrite Hs; reflexivity).
    rewrite Hm. apply Hfr; [ | exact Hnn ].
    intros HK. pose proof (kfoot_lt P curp ctxs qs R m mc h x HS2 HD HK). lia.
  Qed.

  (** Phase d'un autre processus puis cycle du noyau : la partie définie de [Acc cs0] au-dessus de [pr_lo P] est celle
      de la mémoire de départ. *)
  Lemma acc_hi_after_cycle (P : Params) p0 curp ctxs qs R (m0 : RiscvMachine.RiscvMachine) mc0 h0
    (t sf : MPrivMachine) (hu : HW) c0 :
    Stat2 P -> Dyn P curp ctxs qs R m0 mc0 h0 ->
    TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t ->
    CycPostI P p0 curp ctxs qs (Mm t) sf ->
    PmpC c0 hu -> (c0 = cfgP0 \/ c0 = cfgP1 \/ c0 = cfgP2) -> h_pmpcfg0 h0 <> c0 ->
    forall x : word, Acc (of_hw hu) x -> pr_lo P <= Zmod.unsigned x -> map.get (RiscvMachine.getMem m0) x <> None ->
      map.get (Mm sf) x = map.get (RiscvMachine.getMem m0) x.
  Proof.
    intros HS2 HD HT HC Hp Hc Hne x Hacc Hx Hnn.
    pose proof (phase_acc_frame h0 hu _ _ t c0 HT Hp Hc Hne x Hacc) as E1.
    rewrite <- E1 in Hnn.
    exact (eq_trans (cyc_high_frame P p0 curp ctxs qs R m0 mc0 h0 (Mm t) sf HS2 HD HC x Hx Hnn) E1).
  Qed.
  (** Au-dessus de [pr_lo P], aucune empreinte admissible du noyau. *)
  Lemma kfoot_hi_not (P : Params) (HS2 : Stat2 P) curp2 ctxs2 qs2 (x : word) :
    length ctxs2 = (36 * pr_npn P)%nat -> length qs2 = pr_nen P ->
    (forall uf, In uf qs2 -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) ->
    pr_lo P <= Zmod.unsigned x -> ~ KFoot P curp2 ctxs2 qs2 x.
  Proof.
    intros Hl1 Hl2 Hinv Hx HK.
    destruct HS2 as (HS & _ & _).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbn [pr_lo pr_npn pr_nen pr_capn] in *.
    destruct HS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hklt).
    refine (Z.lt_irrefl _ (Z.le_lt_trans _ _ _ Hx (Hklt curp2 ctxs2 qs2 Hl1 Hl2 Hinv x _))).
    unfold Kset. left. exact HK.
  Qed.

  (** Au-dessus de [pr_lo P], le cycle du noyau ne crée ni ne perd aucun octet défini : la mémoire d'arrivée est celle
      du trap, domaine compris ([cyc_high_frame] ne couvrait que les octets définis). *)
  Lemma cyc_hi_eq (P : Params) p0 curp ctxs qs R m mc h tm sf :
    Stat2 P -> Dyn P curp ctxs qs R m mc h -> CycPostI P p0 curp ctxs qs tm sf ->
    forall x : word, pr_lo P <= Zmod.unsigned x -> map.get (Mm sf) x = map.get tm x.
  Proof.
    intros HS2 HD HC x Hx.
    destruct (map.get tm x) as [v|] eqn:E.
    - pose proof (cyc_high_frame P p0 curp ctxs qs R m mc h tm sf HS2 HD HC x Hx ltac:(rewrite E; discriminate)) as H.
      rewrite E in H. exact H.
    - destruct (map.get (Mm sf) x) as [w|] eqn:E2; [ | reflexivity ].
      exfalso.
      destruct HC as (curp' & ctxs' & qs' & R' & m' & mc' & h2 & Hs & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfr & Hdom & _).
      assert (Hm : Mm sf = RiscvMachine.getMem m') by (rewrite Hs; reflexivity).
      refine (Hdom x (fun c2 x2 q2 Hl1 Hl2 Hq => kfoot_hi_not P HS2 c2 x2 q2 x Hl1 Hl2 Hq Hx) _ E).
      rewrite <- Hm, E2. discriminate.
  Qed.

  (** Phase d'un autre processus puis cycle du noyau : la partie de [Acc cs0] au-dessus de [pr_lo P] est celle de la
      mémoire de départ, sans hypothèse de domaine. *)
  Lemma acc_hi_after_cycle_eq (P : Params) p0 curp ctxs qs R (m0 : RiscvMachine.RiscvMachine) mc0 h0
    (t sf : MPrivMachine) (hu : HW) c0 :
    Stat2 P -> Dyn P curp ctxs qs R m0 mc0 h0 ->
    TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t ->
    CycPostI P p0 curp ctxs qs (Mm t) sf ->
    PmpC c0 hu -> (c0 = cfgP0 \/ c0 = cfgP1 \/ c0 = cfgP2) -> h_pmpcfg0 h0 <> c0 ->
    forall x : word, Acc (of_hw hu) x -> pr_lo P <= Zmod.unsigned x ->
      map.get (Mm sf) x = map.get (RiscvMachine.getMem m0) x.
  Proof.
    intros HS2 HD HT HC Hp Hc Hne x Hacc Hx.
    pose proof (phase_acc_frame h0 hu _ _ t c0 HT Hp Hc Hne x Hacc) as E1.
    exact (eq_trans (cyc_hi_eq P p0 curp ctxs qs R m0 mc0 h0 (Mm t) sf HS2 HD HC x Hx) E1).
  Qed.

  (** La même, la configuration de [p0] étant celle de son contexte et les configurations distinctes ([CfgInj]). *)
  Lemma acc_hi_after_cycle_inj (P : Params) p0 curp ctxs qs R (m0 : RiscvMachine.RiscvMachine) mc0 h0
    (t sf : MPrivMachine) (hu : HW) :
    Stat2 P -> Dyn P curp ctxs qs R m0 mc0 h0 -> CfgInj (pr_npn P) ctxs -> (p0 < pr_npn P)%nat -> W2N curp <> p0 ->
    PmpC (cfg_of_snip (Zmod.unsigned (nth (36 * p0) ctxs (bits.of_Z 32 0)))) hu ->
    TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t ->
    CycPostI P p0 curp ctxs qs (Mm t) sf ->
    forall x : word, Acc (of_hw hu) x -> pr_lo P <= Zmod.unsigned x ->
      map.get (Mm sf) x = map.get (RiscvMachine.getMem m0) x.
  Proof.
    intros HS2 HD HI Hp0 Hne Hp HT HC.
    destruct (Dyn_cfg_ne P curp ctxs qs R m0 mc0 h0 p0 HD HI Hp0 Hne) as (Hne' & Hc).
    exact (acc_hi_after_cycle_eq P p0 curp ctxs qs R m0 mc0 h0 t sf hu _ HS2 HD HT HC Hp Hc Hne').
  Qed.
End FrameL4.

Print Assumptions xs_img2_low.
Print Assumptions phase_acc_frame.
Print Assumptions phase_xa_eq.
Print Assumptions acc_hi_after_cycle.
Print Assumptions cyc_hi_eq.
Print Assumptions acc_hi_after_cycle_inj.
