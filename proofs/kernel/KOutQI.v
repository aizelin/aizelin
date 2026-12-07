(** * (b2-i) : l'automate étendu [AutoQI] (producteur interrompu et repris), c2 point (4). *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import bedrock2.NotationsCustomEntry coqutil.Macros.WithBaseName.
Require Import compiler.ExprImp compiler.NameGen compiler.Pipeline.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import compiler.util.Common.
Require Import riscv.Platform.MinimalLogging bedrock2.MetricLogging riscv.Platform.MetricMinimal.
Require Import riscv.Utility.Utility riscv.Utility.Encode coqutil.Map.SortedList coqutil.Tactics.fwd.
Require Import compiler.MemoryLayout compiler.StringNameGen riscv.Utility.InstructionCoercions.
Require Import riscv.Platform.MetricRiscvMachine riscv.Spec.LeakageOfInstr.
Require Import compiler.MMIO bedrock2.FE310CSemantics coqutil.Map.SortedListZ.
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys processor.KernelUIdle.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR processor.KernelPmpProc coqutil.Byte riscv.Utility.runsToNonDet.

Require Import processor.KernelPmpProc processor.KernelUSysR processor.KernelProg processor.KernelAnd.
Require Import riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import KStepIGF KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV KUConNodeP KOutP KOutQ KStepIF KGoodIB KHwInvI.

Require Import KLoopI KSafeGI KCfgInj KExitCsr KIrqCycle KGood2I KNodeInv KUserAl KNodeInvA KSafeGOI KStepIA KTrapG KChain6. 
Require Import KOutQW.
Require Import KOutQS KOutQT.
Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation ic k := (Z.of_nat (k mod 20)).
Local Notation sPP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

(** * L'automate étendu [AutoQI]

    Un état est un multiplet [(t, cp, hv, qn, py, pp)] : [t] = processus courant, [cp] = pc de reprise du consommateur
    (0x3000 au tout début, 0x3078 avant [recv], 0x3068 après), [hv] = le consommateur tient un message à imprimer ([r11 = msgw (ic k)])
    et non la sentinelle [-1], [qn] = longueur de la file (0 ou 1), [py] = le prochain [ecall] du producteur est le [yield] (0x2094),
    sinon l'envoi (0x2074), [pp] = pc de reprise du processus 2.  L'indice du prochain message à envoyer vaut [ic (k + hv + qn)] :
    il se lit [px8 n j] sur le contexte du producteur, quel que soit son pc [n] (sauvé par une interruption ou par un [ecall]).
    La liste [RL] des multiplets atteignables a été calculée par parcours (producteur : [ecall] ou tour perdu par interruption). *)

Definition TT := (nat * Z * bool * nat * bool * Z)%type.

Definition RL : list TT := [
  (1%nat, 0x3068, true, 0%nat, false, 0x1C08);
  (1%nat, 0x3068, false, 0%nat, false, 0x1C08);
  (1%nat, 0x3078, false, 0%nat, false, 0x1C10);
  (1%nat, 0x3078, false, 1%nat, false, 0x1C10);
  (1%nat, 0x3068, true, 0%nat, true, 0x1C08);
  (1%nat, 0x3068, true, 1%nat, true, 0x1C08);
  (1%nat, 0x3068, false, 0%nat, true, 0x1C08);
  (1%nat, 0x3068, false, 1%nat, true, 0x1C08);
  (1%nat, 0x3078, false, 0%nat, true, 0x1C10);
  (1%nat, 0x3000, false, 1%nat, true, 0x1C00);
  (1%nat, 0x3078, false, 1%nat, true, 0x1C10);
  (2%nat, 0x3068, true, 0%nat, false, 0x1C10);
  (2%nat, 0x3068, false, 0%nat, false, 0x1C10);
  (2%nat, 0x3078, false, 0%nat, false, 0x1C08);
  (2%nat, 0x3068, true, 0%nat, true, 0x1C00);
  (2%nat, 0x3068, true, 0%nat, true, 0x1C10);
  (2%nat, 0x3068, false, 0%nat, true, 0x1C10);
  (2%nat, 0x3078, false, 0%nat, true, 0x1C08);
  (2%nat, 0x3078, false, 1%nat, true, 0x1C08);
  (0%nat, 0x3068, true, 0%nat, false, 0x1C08);
  (0%nat, 0x3068, false, 0%nat, false, 0x1C08);
  (0%nat, 0x3078, false, 0%nat, false, 0x1C10);
  (0%nat, 0x3068, true, 0%nat, true, 0x1C08);
  (0%nat, 0x3068, false, 0%nat, true, 0x1C08);
  (0%nat, 0x3078, false, 0%nat, true, 0x1C10);
  (0%nat, 0x3078, false, 1%nat, true, 0x1C10) ].

Definition Rch (t : nat) (cp : Z) (hv : bool) (qn : nat) (py : bool) (pp : Z) : Prop := In (t, cp, hv, qn, py, pp) RL.

Definition ppn (pp : Z) : Z := if Z.eqb pp 0x1C08 then 0x1C10 else 0x1C08.

Definition nxt (a : TT) : TT :=
  match a with (t, cp, hv, qn, py, pp) =>
    match t with
    | O => (1%nat, cp, hv, (if py then qn else S qn), negb py, pp)
    | S O => if Z.eqb cp 0x3068 then (2%nat, 0x3078, false, qn, py, pp) else (2%nat, 0x3068, Nat.ltb 0 qn, 0%nat, py, pp)
    | _ => (0%nat, cp, hv, qn, py, ppn pp)
    end
  end.

Ltac rch := unfold Rch, RL; cbn [In]; repeat first [ (left; reflexivity) | reflexivity | right ].

Lemma RL_closed a : In a RL -> In (nxt a) RL.
Proof.
  unfold RL. cbn [In]. intro H.
  repeat (destruct H as [<- | H]; [ vm_compute; repeat first [ (left; reflexivity) | reflexivity | right ] | ]).
  contradiction.
Qed.

Lemma Rch_P cp hv qn py pp : Rch 0%nat cp hv qn py pp -> Rch 1%nat cp hv (if py then qn else S qn) (negb py) pp.
Proof. intros H. exact (RL_closed _ H). Qed.

Lemma Rch_CR cp hv qn py pp : Rch 1%nat cp hv qn py pp -> cp <> 0x3068 -> Rch 2%nat 0x3068 (Nat.ltb 0 qn) 0%nat py pp.
Proof.
  intros H Hn. pose proof (RL_closed _ H) as H'. cbn [nxt] in H'.
  assert (E : Z.eqb cp 0x3068 = false) by (apply Z.eqb_neq; exact Hn). rewrite E in H'. exact H'.
Qed.

Lemma Rch_CH hv qn py pp : Rch 1%nat 0x3068 hv qn py pp -> Rch 2%nat 0x3078 false qn py pp.
Proof. intros H. exact (RL_closed _ H). Qed.

Lemma Rch_I cp hv qn py pp : Rch 2%nat cp hv qn py pp -> Rch 0%nat cp hv qn py (ppn pp).
Proof. intros H. exact (RL_closed _ H). Qed.

(** Faits purs, contrôlés par calcul sur [RL]. *)
Definition factb (a : TT) : bool :=
  match a with (t, cp, hv, qn, py, pp) =>
    Nat.ltb t 3 && (Nat.eqb qn 0 || Nat.eqb qn 1) && (Z.eqb cp 0x3000 || Z.eqb cp 0x3068 || Z.eqb cp 0x3078) &&
    (Z.eqb pp 0x1C00 || Z.eqb pp 0x1C08 || Z.eqb pp 0x1C10) && (Z.eqb cp 0x3068 || negb hv) && (negb (Nat.eqb t 0) || py || Nat.eqb qn 0) &&
    (negb (Nat.eqb t 2) || Nat.eqb qn 0 || Z.eqb cp 0x3078)
  end.

Lemma RL_facts : forallb factb RL = true.
Proof. vm_compute. reflexivity. Qed.

Lemma Rch_facts t cp hv qn py pp : Rch t cp hv qn py pp ->
  (t < 3)%nat /\ (qn = 0%nat \/ qn = 1%nat) /\ (cp = 0x3000 \/ cp = 0x3068 \/ cp = 0x3078) /\
  (pp = 0x1C00 \/ pp = 0x1C08 \/ pp = 0x1C10) /\ (cp <> 0x3068 -> hv = false) /\
  (t = 0%nat -> py = false -> qn = 0%nat) /\ (t = 2%nat -> qn = 0%nat \/ cp = 0x3078).
Proof.
  intros H. pose proof (proj1 (forallb_forall _ _) RL_facts _ H) as F. unfold factb in F.
  rewrite !Bool.andb_true_iff, !Bool.orb_true_iff in F.
  destruct F as ((((((F1 & F2) & F3) & F4) & F5) & F6) & F7).
  rewrite ?Nat.ltb_lt, ?Nat.eqb_eq, ?Z.eqb_eq in *.
  refine (conj F1 (conj F2 (conj _ (conj _ (conj _ (conj _ _)))))).
  - destruct F3 as [ [E | E] | E]; [left | right; left | right; right]; exact E.
  - destruct F4 as [ [E | E] | E]; [left | right; left | right; right]; exact E.
  - intros Hn. destruct F5 as [E | E]; [exfalso; exact (Hn E) | destruct hv; [discriminate E | reflexivity] ].
  - intros Ht Hn. destruct py; [discriminate Hn | ]. destruct F6 as [ [E | E] | E]; [rewrite Ht in E; discriminate E | discriminate E | exact E].
  - intros Ht. destruct F7 as [ [E | E] | E]; [rewrite Ht in E; discriminate E | left; exact E | right; exact E].
Qed.

Definition b2n (b : bool) : nat := if b then 1%nat else 0%nat.
Definition hvreg (k : nat) (hv : bool) : word := if hv then msgw (ic k) else ZToReg (-1).
Definition siteI (py : bool) : Z := if py then 0x2094 else 0x2074.
Definition qcont (k : nat) (hv : bool) (qn : nat) : list word := match qn with O => [] | S _ => [msgw (ic (k + b2n hv))] end.

Definition QIfld (k : nat) (curp : word) (ctxs : list word) (qs : list (list word * list word))
  (m0 : RiscvMachine.RiscvMachine) (cp : Z) (hv : bool) (qn : nat) (py : bool) (pp : Z) : Prop :=
  (W2N curp = 1%nat -> RiscvMachine.getPc m0 = pcZ cp /\ (cp = 0x3068 -> getReg (RiscvMachine.getRegs m0) 11 = hvreg k hv)) /\
  (W2N curp <> 1%nat -> ctxw ctxs 1 32 = pcZ cp /\ (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg k hv)) /\
  (W2N curp = 2%nat -> RiscvMachine.getPc m0 = pcZ pp) /\
  (W2N curp <> 2%nat -> ctxw ctxs 2 32 = pcZ pp) /\
  (W2N curp = 0%nat -> exists n j, RiscvMachine.getPc m0 = pcZ n /\ ProdPcOK n (getReg (RiscvMachine.getRegs m0) 8) j /\
       ProdRegsW n (RiscvMachine.getRegs m0) j /\ psite n = siteI py /\ px8 n j = ic (k + (b2n hv + qn))) /\
  (W2N curp <> 0%nat -> exists n j, PCtxW ctxs n j /\ psite n = siteI py /\ px8 n j = ic (k + (b2n hv + qn))) /\
  q0of qs = qcont k hv qn.

Definition AutoQI (k : nat) (curp : word) (ctxs : list word) (qs : list (list word * list word))
  (m0 : RiscvMachine.RiscvMachine) : Prop :=
  exists cp hv qn py pp, Rch (W2N curp) cp hv qn py pp /\ QIfld k curp ctxs qs m0 cp hv qn py pp.

Definition QInfoI (k : nat) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    RiscvMachine.getLog m0 = outlog k /\ AutoQI k curp ctxs qs m0.

Definition GoodOQI (k : nat) (s : MPrivMachine) : Prop := QQIF cs_img s /\ QInfoI k s.

(** [GoodOQIbase] : comme [GoodOQWbase], avec les faits de l'état que demande le pas. *)
Definition GoodOQIbase (k : nat) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
    RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
    CtxAllI (pr_npn imgP) 0%nat ctxs /\ PmpPc (RiscvMachine.getPc m0) h0 /\
    (W2N curp <> 0%nat -> USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8)) /\
    RiscvMachine.getLog m0 = outlog k /\ AutoQI k curp ctxs qs m0.

Lemma GoodOQIbase_QInfoI k s : GoodOQIbase k s -> QInfoI k s.
Proof.
  intros (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & _ & _ & _ & _ & _ & _ & Hl & HA).
  exists curp, ctxs, qs, R, m0, mc0, h0. exact (conj Hs (conj HD (conj Hl HA))).
Qed.

Lemma mk_goodI k' curp' ctxs' qs' R' m mc h2 cp hv qn py pp :
  Dyn imgP curp' ctxs' qs' R' m mc h2 -> PmpAny h2 -> UHi (RiscvMachine.getMem m) ->
  RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) ->
  CtxAllI (pr_npn imgP) 0%nat ctxs' -> PmpPc (RiscvMachine.getPc m) h2 ->
  (W2N curp' <> 0%nat -> USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8)) ->
  RiscvMachine.getLog m = outlog k' -> Rch (W2N curp') cp hv qn py pp -> QIfld k' curp' ctxs' qs' m cp hv qn py pp ->
  GoodOQIbase k' (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User).
Proof.
  intros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10. exists curp', ctxs', qs', R', m, mc, h2.
  refine (conj eq_refl (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 _))))))))).
  exists cp, hv, qn, py, pp. exact (conj H9 H10).
Qed.


(** * Assemblage de [QIfld] selon le processus courant *)

Lemma QI_c1 k curp ctxs qs m0 cp hv qn py pp :
  W2N curp = 1%nat -> RiscvMachine.getPc m0 = pcZ cp ->
  (cp = 0x3068 -> getReg (RiscvMachine.getRegs m0) 11 = hvreg k hv) -> ctxw ctxs 2 32 = pcZ pp ->
  (exists n j, PCtxW ctxs n j /\ psite n = siteI py /\ px8 n j = ic (k + (b2n hv + qn))) ->
  q0of qs = qcont k hv qn -> QIfld k curp ctxs qs m0 cp hv qn py pp.
Proof.
  intros Hc Hpc Hr Hc2 HP Hq. unfold QIfld.
  refine (conj (fun _ => conj Hpc Hr) (conj (fun H => False_ind _ (H Hc)) (conj (fun E => _) (conj (fun _ => Hc2)
    (conj (fun E => _) (conj (fun _ => HP) Hq)))))); exfalso; lia.
Qed.

Lemma QI_c2 k curp ctxs qs m0 cp hv qn py pp :
  W2N curp = 2%nat -> RiscvMachine.getPc m0 = pcZ pp -> ctxw ctxs 1 32 = pcZ cp ->
  (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg k hv) ->
  (exists n j, PCtxW ctxs n j /\ psite n = siteI py /\ px8 n j = ic (k + (b2n hv + qn))) ->
  q0of qs = qcont k hv qn -> QIfld k curp ctxs qs m0 cp hv qn py pp.
Proof.
  intros Hc Hpc Hc1 Hr HP Hq. unfold QIfld.
  refine (conj (fun E => _) (conj (fun _ => conj Hc1 Hr) (conj (fun _ => Hpc) (conj (fun H => False_ind _ (H Hc))
    (conj (fun E => _) (conj (fun _ => HP) Hq)))))); exfalso; lia.
Qed.

Lemma QI_c0 k curp ctxs qs m0 cp hv qn py pp :
  W2N curp = 0%nat ->
  (exists n j, RiscvMachine.getPc m0 = pcZ n /\ ProdPcOK n (getReg (RiscvMachine.getRegs m0) 8) j /\
       ProdRegsW n (RiscvMachine.getRegs m0) j /\ psite n = siteI py /\ px8 n j = ic (k + (b2n hv + qn))) ->
  ctxw ctxs 1 32 = pcZ cp -> (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg k hv) -> ctxw ctxs 2 32 = pcZ pp ->
  q0of qs = qcont k hv qn -> QIfld k curp ctxs qs m0 cp hv qn py pp.
Proof.
  intros Hc HR Hc1 Hr Hc2 Hq. unfold QIfld.
  refine (conj (fun E => _) (conj (fun _ => conj Hc1 Hr) (conj (fun E => _) (conj (fun _ => Hc2)
    (conj (fun _ => HR) (conj (fun H => False_ind _ (H Hc)) Hq)))))); exfalso; lia.
Qed.

(** Les contextes sauvés d'un producteur, selon son site. *)
Lemma SA_fld ctxs j a e : PSavedAfterW ctxs j -> j = ic a -> S a = e ->
  exists n j', PCtxW ctxs n j' /\ psite n = siteI true /\ px8 n j' = ic e.
Proof.
  intros (n & HP & Hs) Hj He. exists n, j. subst e. refine (conj HP (conj Hs _)).
  rewrite (px8_of_psite n j Hs), Hj. exact (nextz_mod a).
Qed.

Lemma SB_fld ctxs x a e : PSavedBeforeW ctxs x -> x = ic a -> a = e ->
  exists n j, PCtxW ctxs n j /\ psite n = siteI false /\ px8 n j = ic e.
Proof. intros (n & j & HP & Hs & Hx) E He. subst e. exists n, j. exact (conj HP (conj Hs (eq_trans Hx E))). Qed.

Lemma qcont1 k : qcont k false 1 = [msgw (ic k)].
Proof. cbn. rewrite Nat.add_0_r. reflexivity. Qed.

Lemma qcont0 k hv : qcont k hv 0 = [].
Proof. reflexivity. Qed.

Lemma ic_cong (a b : nat) : a = b -> ic a = ic b.
Proof. intros ->. reflexivity. Qed.

(** * Passage depuis [AutoQW] (hors de l'état A) *)
Lemma AutoQW_QI k curp ctxs qs m0 : AutoQW k curp ctxs qs m0 ->
  (W2N curp = 0%nat /\ RiscvMachine.getPc m0 = pcZ 0x2000 /\ k = 0%nat /\ q0of qs = [] /\
   ctxw ctxs 1 32 = pcZ 0x3000 /\ ctxw ctxs 2 32 = pcZ 0x1C00) \/ AutoQI k curp ctxs qs m0.
Proof.
  intros [H | H].
  - unfold AutoQW0 in H. cbv zeta in H.
    destruct H as [H | [H | [H | [H | [H | [H | H] ] ] ] ] ].
    + left. exact H.
    + right. destruct H as (Hc & Hpc & Hk & Hq & HPS & Hc2). subst k.
      exists 0x3000, false, 1%nat, true, 0x1C00. rewrite Hc. split; [rch|].
      refine (QI_c1 0%nat curp ctxs qs m0 0x3000 false 1%nat true 0x1C00 Hc Hpc (fun E => ltac:(exfalso; lia)) Hc2 _
                (eq_trans Hq (eq_sym (qcont1 0%nat)))).
      exact (SA_fld ctxs _ 0%nat _ HPS eq_refl eq_refl).
    + right. destruct H as (Hc & Hpc & Hq & HPS & Hc1 & Hc11).
      exists 0x3068, true, 0%nat, true, 0x1C00. rewrite Hc. split; [rch|].
      refine (QI_c2 k curp ctxs qs m0 0x3068 true 0%nat true 0x1C00 Hc Hpc Hc1 (fun _ => Hc11) _ Hq).
      refine (SA_fld ctxs _ k _ HPS eq_refl _); cbn; lia.
    + right. destruct H as (Hc & Hpc & Hr11 & Hq & HPS & Hc2).
      exists 0x3068, true, 0%nat, false, 0x1C08. rewrite Hc. split; [rch|].
      refine (QI_c1 k curp ctxs qs m0 0x3068 true 0%nat false 0x1C08 Hc Hpc (fun _ => Hr11) Hc2 _ Hq).
      refine (SB_fld ctxs _ (S k) _ HPS (nextz_mod k) _); cbn; lia.
    + right. destruct H as (Hc & Hpc & Hq & HPS & Hc1).
      exists 0x3078, false, 0%nat, false, 0x1C08. rewrite Hc. split; [rch|].
      refine (QI_c2 k curp ctxs qs m0 0x3078 false 0%nat false 0x1C08 Hc Hpc Hc1 (fun E => ltac:(exfalso; lia)) _ Hq).
      refine (SB_fld ctxs _ k _ HPS eq_refl _); cbn; lia.
    + right. destruct H as (Hc & Hpc & Hq & HPS & Hc2).
      exists 0x3078, false, 1%nat, true, 0x1C10. rewrite Hc. split; [rch|].
      refine (QI_c1 k curp ctxs qs m0 0x3078 false 1%nat true 0x1C10 Hc Hpc (fun E => ltac:(exfalso; lia)) Hc2 _
                (eq_trans Hq (eq_sym (qcont1 k)))).
      refine (SA_fld ctxs _ k _ HPS eq_refl _); cbn; lia.
    + right. destruct H as (Hc & Hpc & Hq & HPS & Hc1 & Hc11).
      exists 0x3068, true, 0%nat, true, 0x1C10. rewrite Hc. split; [rch|].
      refine (QI_c2 k curp ctxs qs m0 0x3068 true 0%nat true 0x1C10 Hc Hpc Hc1 (fun _ => Hc11) _ Hq).
      refine (SA_fld ctxs _ k _ HPS eq_refl _); cbn; lia.
  - right. destruct H as (n & j & Hpc & HOK & HRW & Hc & Hq & Hcase).
    destruct Hcase as [ (Hps & Hj & Hc1 & Hc11 & Hc2) | (Hps & Hpx & Hc1 & Hc2) ].
    + exists 0x3068, true, 0%nat, true, 0x1C08. rewrite Hc. split; [rch|].
      refine (QI_c0 k curp ctxs qs m0 0x3068 true 0%nat true 0x1C08 Hc _ Hc1 (fun _ => Hc11) Hc2 Hq).
      exists n, j. refine (conj Hpc (conj HOK (conj HRW (conj Hps _)))).
      exact (eq_trans (px8_of_psite n j Hps) (eq_trans (f_equal nextz Hj) (eq_trans (nextz_mod k)
        (ic_cong (S k) (k + (b2n true + 0%nat)) ltac:(cbn; lia))))).
    + exists 0x3078, false, 0%nat, false, 0x1C10. rewrite Hc. split; [rch|].
      refine (QI_c0 k curp ctxs qs m0 0x3078 false 0%nat false 0x1C10 Hc _ Hc1 (fun E => ltac:(exfalso; lia)) Hc2 Hq).
      exists n, j. refine (conj Hpc (conj HOK (conj HRW (conj Hps _)))).
      exact (eq_trans Hpx (ic_cong k (k + (b2n false + 0%nat)) ltac:(cbn; lia))).
Qed.

Definition AstateW (k : nat) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    RiscvMachine.getLog m0 = outlog k /\
    (W2N curp = 0%nat /\ RiscvMachine.getPc m0 = pcZ 0x2000 /\ k = 0%nat /\ q0of qs = [] /\
     ctxw ctxs 1 32 = pcZ 0x3000 /\ ctxw ctxs 2 32 = pcZ 0x1C00).

(** Tout [GoodOQW] est dans l'état A (prologue, étape (b3)) ou dans [GoodOQI]. *)
Lemma GoodOQW_QI k s : GoodOQW k s -> AstateW k s \/ GoodOQI k s.
Proof.
  intros (HQ & curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hl & HA).
  destruct (AutoQW_QI _ _ _ _ _ HA) as [HA' | HA'].
  - left. exists curp, ctxs, qs, R, m0, mc0, h0. exact (conj Hs (conj HD (conj Hl HA'))).
  - right. refine (conj HQ _). exists curp, ctxs, qs, R, m0, mc0, h0. exact (conj Hs (conj HD (conj Hl HA'))).
Qed.

Print Assumptions GoodOQW_QI.
