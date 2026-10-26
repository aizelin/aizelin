(** * T14.4 (2) : l'invariant des états atteignables du pipeline [p4mm]

    (A) Un registre garde son genre : prédicat syntaxique [RegSafeL] sur les corps d'actions (toute écriture d'un
    registre de la liste est du genre déclaré), transporté le long des pas ([regsafeL_sem], [substepsInd_kinds],
    [step_kinds]) ; appliqué aux registres que les invariants de Kami ne couvrent pas (BTB, mémoire).
    (B) Les invariants publics de Kami ([fetchICache_inv], [fetchDecode_inv], les huit invariants de [p3st],
    [procDec_inv]) s'appliquent aux images de l'état par les fonctions d'états de la chaîne de raffinements, dont
    [KamiPipeRelD.PipeRel] porte l'atteignabilité ; ils sont traduits en faits sur les registres réels. *)

From Coq Require Import Bool String List ZArith Lia.
Require Import Kami.Lib.CommonTactics Kami.Lib.ilist Kami.Lib.Word.
Require Import Kami.Lib.Struct Kami.Lib.FMap Kami.Lib.StringEq Kami.Lib.Indexer Kami.Lib.Reflection.
Require Import Kami.Syntax Kami.Semantics Kami.SemFacts Kami.Notations Kami.Tactics Kami.ModularFacts.
Require Import Kami.PrimFifo Kami.PrimBram.
Require Import Kami.Ex.MemTypes Kami.Ex.MemAsync Kami.Ex.NativeFifo Kami.Ex.Btb.
Require Import Kami.Ex.SC Kami.Ex.IsaRv32 Kami.Ex.ProcDec Kami.Ex.ProcThreeStage Kami.Ex.ProcFetch Kami.Ex.ProcFetchDecode.
Require Import Kami.Ex.ProcFInl Kami.Ex.ProcFInv Kami.Ex.ProcFCorrect.
Require Import Kami.Ex.ProcFDInl Kami.Ex.ProcFDInv Kami.Ex.ProcFDCorrect.
Require Import Kami.Ex.ProcThreeStInl Kami.Ex.ProcThreeStInv Kami.Ex.ProcThreeStDec.
Require Import Kami.Ex.ProcDecInl Kami.Ex.ProcDecInv Kami.Ex.ProcDecSC.
Require Import Kami.Ex.ProcFourStDec Kami.Ex.ProcMemCorrect Kami.Ex.SCMMInl.
Require Import processor.KamiProc.
Require Import processor.KamiPipeRel processor.KamiPipeRelA processor.KamiPipeRelB processor.KamiPipeRelC processor.KamiPipeRelD.
Require Import processor.KamiPipeInvC.
Import ListNotations.

Local Open Scope Z_scope.
Local Notation nwidth := (Z.to_nat width).

Section PipeInv.
  Context {instrMemSizeLg memSizeLg: Z}.
  Hypothesis (Hiaddr: 3 <= instrMemSizeLg <= 30).
  Variables (memInit: MemInit (Z.to_nat memSizeLg))
            (rv32MMIO: AbsMMIO nwidth).

  Definition p4mm := KamiProc.p4mm Hiaddr memInit rv32MMIO.
  Local Notation niaddr := (Z.to_nat instrMemSizeLg).

  Definition rulesB := Eval simpl in (getRules p4mm).
  Lemma rules_eq: getRules p4mm = rulesB.
  Proof. reflexivity. Qed.
  Definition defsB := Eval simpl in (getDefsBodies p4mm).
  Lemma defsB_eq: getDefsBodies p4mm = defsB.
  Proof. reflexivity. Qed.

  (** ** (A) Un registre garde son genre *)

  (** [KindOk l r k] : si [r] figure dans [l], c'est avec le genre [k] (forme décidée par [discriminate]). *)
  Fixpoint KindOk (l: list (string * FullKind)) (r: string) (k: FullKind): Prop :=
    match l with
    | nil => True
    | (r', K) :: l' => (r = r' -> k = K) /\ KindOk l' r k
    end.

  Lemma kindOk_in l r k K: KindOk l r k -> In (r, K) l -> k = K.
  Proof.
    induction l as [|[r' K'] l IH]; simpl; intros Hok Hin; [contradiction|].
    destruct Hok as [H1 H2]. destruct Hin as [E | Hin]; [inversion E; subst; apply H1; reflexivity | exact (IH H2 Hin)].
  Qed.

  (** Toute écriture d'un registre [r] de la liste [l] est du genre associé. *)
  Fixpoint RegSafeL (l: list (string * FullKind)) {k} (a: ActionT type k) : Prop :=
    match a with
    | @MCall _ _ _ _ _ cont => forall v, RegSafeL l (cont v)
    | @Let_ _ _ _ _ cont => forall v, RegSafeL l (cont v)
    | @ReadNondet _ _ _ cont => forall v, RegSafeL l (cont v)
    | @ReadReg _ _ _ _ cont => forall v, RegSafeL l (cont v)
    | @WriteReg _ _ r k' _ cont => KindOk l r k' /\ RegSafeL l cont
    | @IfElse _ _ _ _ a1 a2 cont => RegSafeL l a1 /\ RegSafeL l a2 /\ (forall v, RegSafeL l (cont v))
    | @Assert_ _ _ _ cont => RegSafeL l cont
    | @Displ _ _ _ cont => RegSafeL l cont
    | @Return _ _ _ => True
    end.

  Definition KindOf (l: list (string * FullKind)) (u: RegsT) :=
    forall r K, In (r, K) l -> M.find r u = None \/ exists v, M.find r u = Some (existT _ K v).

  Lemma regsafeL_sem (l: list (string * FullKind)) (o: RegsT) k (a: ActionT type k) u cs (rv: type k) :
    RegSafeL l a -> SemAction o a u cs rv -> KindOf l u.
  Proof.
    intros HS HA. induction HA; simpl in HS; unfold KindOf in *; intros r0 K0 HK0.
    - exact (IHHA (HS _) r0 K0 HK0).
    - exact (IHHA (HS _) r0 K0 HK0).
    - exact (IHHA (HS _) r0 K0 HK0).
    - exact (IHHA (HS _) r0 K0 HK0).
    - destruct HS as [Hk HS]. subst.
      match goal with |- context [M.add ?rr _ _] => destruct (string_dec rr r0) as [E | Hne] end.
      + subst. pose proof (kindOk_in _ _ _ _ Hk HK0). subst. right. eexists. rewrite M.find_add_1. reflexivity.
      + rewrite M.find_add_2 by (intro E; apply Hne; exact (eq_sym E)). exact (IHHA HS r0 K0 HK0).
    - destruct HS as (HS1 & HS2 & HS3). subst. rewrite M.find_union.
      destruct (IHHA1 HS1 r0 K0 HK0) as [E1 | (b1 & E1)]; rewrite E1; [exact (IHHA2 (HS3 _) r0 K0 HK0) | right; eexists; reflexivity].
    - destruct HS as (HS1 & HS2 & HS3). subst. rewrite M.find_union.
      destruct (IHHA1 HS2 r0 K0 HK0) as [E1 | (b1 & E1)]; rewrite E1; [exact (IHHA2 (HS3 _) r0 K0 HK0) | right; eexists; reflexivity].
    - exact (IHHA HS r0 K0 HK0).
    - exact (IHHA HS r0 K0 HK0).
    - left. apply M.find_empty.
  Qed.

  Lemma kindOf_empty l: KindOf l (M.empty _).
  Proof. unfold KindOf; intros; left; apply M.find_empty. Qed.

  Lemma kindOf_union l u1 u2: KindOf l u1 -> KindOf l u2 -> KindOf l (M.union u1 u2).
  Proof.
    unfold KindOf; intros H1 H2 r K HK. rewrite M.find_union.
    destruct (H1 r K HK) as [E | (v & E)]; rewrite E; [exact (H2 r K HK) | right; eexists; reflexivity].
  Qed.

  (** Les 31 registres de [p4mm] et leurs genres (relevés par [Eval simpl] sur [getRegInits p4mm]). *)
  Definition kindsL : list (string * FullKind) :=
    [("pc"%string, SyntaxKind (Pc nwidth));
     ("pinit"%string, SyntaxKind Bool);
     ("pinitRq"%string, SyntaxKind Bool);
     ("pinitRqOfs"%string, SyntaxKind (Bit niaddr));
     ("pinitRsOfs"%string, SyntaxKind (Bit niaddr));
     ("fEpoch"%string, SyntaxKind Bool);
     ("pcUpdated"%string, SyntaxKind Bool);
     ("bram.pgm"%string, SyntaxKind (Vector (Data rv32InstBytes) niaddr));
     ("readVal.pgm"%string, PrimBram.bramReadValK (Data rv32InstBytes) type);
     ("btbTargets"%string, SyntaxKind (Vector (Bit nwidth) 3));
     ("btbTags"%string, SyntaxKind (Vector (Bit (nwidth - 3)) 3));
     ("btbValid"%string, SyntaxKind (Vector Bool 3));
     ("elt.f2d"%string, SyntaxKind (Struct (@f2dEltI nwidth rv32InstBytes)));
     ("full.f2d"%string, SyntaxKind Bool);
     ("rf"%string, SyntaxKind (Vector (Data rv32DataBytes) rv32RfIdx));
     ("sbFlags"%string, SyntaxKind (Vector Bool rv32RfIdx));
     ("elt.d2e"%string, SyntaxKind (Struct (@d2eEltI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx)));
     ("full.d2e"%string, SyntaxKind Bool);
     ("elt.w2d"%string, SyntaxKind (ProcThreeStage.w2dElt nwidth));
     ("full.w2d"%string, SyntaxKind Bool);
     ("eEpoch"%string, SyntaxKind Bool);
     ("elt.e2w"%string, SyntaxKind (Struct (@e2wEltI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx)));
     ("full.e2w"%string, SyntaxKind Bool);
     ("stall"%string, SyntaxKind Bool);
     ("stalled"%string, SyntaxKind (Struct (@d2eEltI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx)));
     ("lastPc"%string, SyntaxKind (Pc nwidth));
     ("priv"%string, SyntaxKind rv32PrivK);
     ("mtip"%string, SyntaxKind Bool);
     ("elt.rqFromProc"%string, NativeFifo.listEltK (Struct (MemAsync.RqFromProc nwidth rv32DataBytes)) type);
     ("elt.rsToProc"%string, NativeFifo.listEltK (Struct (MemAsync.RsToProc rv32DataBytes)) type);
     ("mem"%string, SyntaxKind (Vector (Bit BitsPerByte) (Z.to_nat memSizeLg)))].

  Ltac regsafe_body :=
    simpl;
    unfold PrimFifo.fifoEnq, PrimFifo.fifoDeq, PrimFifo.fifoIsFull, PrimFifo.fifoClear,
      PrimBram.bramPutRq, PrimBram.bramGetRs, NativeFifo.nativeEnq, NativeFifo.nativeDeq,
      ProcThreeStage.commitPcP, ProcThreeStage.commitPc;
    simpl;
    repeat first [ progress intros | split | exact I | discriminate | reflexivity ].

  Lemma p4mm_rules_safe: forall (r: string) (a: Action Void),
      In {| attrName := r; attrType := a |} (getRules p4mm) -> RegSafeL kindsL (a type).
  Proof.
    intros r a Hin. rewrite rules_eq in Hin; unfold rulesB in Hin; simpl in Hin.
    repeat (destruct Hin as [Hin | Hin]; [inversion Hin; subst; regsafe_body |]); contradiction.
  Qed.

  Lemma p4mm_defs_safe: forall (f: DefMethT),
      In f (getDefsBodies p4mm) -> forall argV, RegSafeL kindsL (projT2 (attrType f) type argV).
  Proof.
    intros f Hin argV. rewrite defsB_eq in Hin; unfold defsB in Hin; simpl in Hin.
    repeat (destruct Hin as [Hin | Hin]; [subst f; regsafe_body |]); contradiction.
  Qed.

  Lemma substepsInd_kinds: forall o u l, SubstepsInd p4mm o u l -> KindOf kindsL u.
  Proof.
    induction 1 as [| u l Hss IH su scs sul Hsub Hcc uu ll Huu Hll]; [apply kindOf_empty|].
    subst uu. apply kindOf_union; [exact IH|].
    inversion Hsub; subst; try apply kindOf_empty.
    - eapply regsafeL_sem; [|eassumption]. eapply p4mm_rules_safe; eassumption.
    - eapply regsafeL_sem; [|eassumption]. eapply p4mm_defs_safe; eassumption.
  Qed.

  Definition HasKinds (l: list (string * FullKind)) (o: RegsT) :=
    forall r K, In (r, K) l -> exists v, M.find r o = Some (existT _ K v).

  Lemma step_kinds: forall o u l, Step p4mm o u l -> HasKinds kindsL o -> HasKinds kindsL (M.union u o).
  Proof.
    intros o u l Hstep Ho. apply step_consistent in Hstep. inversion Hstep; subst.
    pose proof (substepsInd_kinds _ _ _ HSubSteps) as Hu.
    unfold HasKinds in *; intros r K HK. rewrite M.find_union.
    destruct (Hu r K HK) as [E | (v & E)]; rewrite E; [exact (Ho r K HK) | eexists; reflexivity].
  Qed.

  (** L'état initial : lecture dans [initRegs] par [makeMap_find], sans réduire la carte (31 registres). *)
  Lemma getAttribute_in {A} (l: list (Attribute A)) (a: Attribute A):
    NoDup (namesOf l) -> In a l -> getAttribute (attrName a) l = Some a.
  Proof.
    unfold namesOf. induction l as [|b l IH]; simpl; intros Hnd Hin; [contradiction|].
    inversion Hnd as [|? ? Hnb Hnd']; subst.
    destruct Hin as [E | Hin].
    - subst b. rewrite string_eq_true. reflexivity.
    - destruct (string_eq (attrName a) (attrName b)) eqn:E.
      + symmetry in E. apply string_eq_dec_eq in E. exfalso. apply Hnb. rewrite <- E. apply in_map. exact Hin.
      + exact (IH Hnd' Hin).
  Qed.

  Lemma makeMap_find_in (regs: list (Attribute (sigT ConstFullT))) r K (c: ConstFullT K):
    NoDup (namesOf regs) -> In {| attrName := r; attrType := existT _ K c |} regs ->
    M.find r (makeMap (fullType type) evalConstFullT regs) = Some (existT _ K (evalConstFullT c)).
  Proof.
    intros Hnd Hin. rewrite makeMap_find by exact Hnd.
    pose proof (getAttribute_in _ _ Hnd Hin) as E. simpl in E. rewrite E. reflexivity.
  Qed.

  Lemma init_kinds: HasKinds kindsL (initRegs (getRegInits p4mm)).
  Proof.
    assert (Hnd: NoDup (namesOf (rawInitRegs (getRegInits p4mm)))).
    { rewrite <- rawInitRegs_namesOf. apply Reflection.noDupStr_NoDup. reflexivity. }
    unfold HasKinds; intros r K HK; simpl in HK.
    repeat (destruct HK as [HK|HK];
            [inversion HK; subst; eexists; unfold initRegs; erewrite makeMap_find_in;
             [reflexivity | exact Hnd | simpl; repeat (first [left; reflexivity | right])] |]); contradiction.
  Qed.

  Lemma reachable_kinds: forall o, reachable o p4mm -> HasKinds kindsL o.
  Proof.
    intros o (sigma & Hb). inversion Hb as [a n Hms]. subst. clear Hb.
    remember (initRegs (getRegInits p4mm)) as o0 eqn:Ho0.
    induction Hms as [o1 o2 Heq | o a2 n Hms IH u l Hstep].
    - subst o2. rewrite Ho0. apply init_kinds.
    - exact (step_kinds _ _ _ Hstep (IH Ho0)).
  Qed.

  (** ** (B) Les invariants de Kami, transportés sur l'état réel de [p4mm]

      [KamiPipeRelD.p4mm_reachable_rel] donne, pour tout état atteignable [o], un état [s] de [proc] avec [PipeRel o s] ;
      [PipeRel] est la composition des relations des quatre niveaux, dont chacune porte l'atteignabilité du sous-état
      intermédiaire dans le module inliné correspondant : [oFI] (fetch + cache, restriction de [o]),
      [s9 = thetaA oFI ∪ (f2d, décodeur)], [s6 = thetaB s9 ∪ (reste du pipeline)], [s3 = thetaC s6 ∪ (files mémoire)].
      Les invariants publics de Kami s'appliquent à ces sous-états ; les registres hors de l'image des fonctions
      d'états sont lus directement dans [o] ([M.restrict]), ceux de l'image sont identifiés en réduisant la fonction
      d'états par les [M.find] que l'invariant fournit. *)

  Local Notation d2eEltK := (Struct (@d2eEltI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx)).
  Local Notation e2wEltK := (Struct (@e2wEltI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx)).
  Local Notation e2wDecInst := (@e2wDecInstI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eOpType := (@d2eOpTypeI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eDst := (@d2eDstI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation d2eEpoch := (@d2eEpochI nwidth nwidth rv32InstBytes rv32DataBytes rv32RfIdx type).
  Local Notation sbK := (SyntaxKind (Vector Bool rv32RfIdx)).
  Local Notation dec := (IsaRv32.rv32Dec nwidth).
  Local Notation rqK := (NativeFifo.listEltK (Struct (MemAsync.RqFromProc nwidth rv32DataBytes)) type).
  Local Notation rsK := (NativeFifo.listEltK (Struct (MemAsync.RsToProc rv32DataBytes)) type).
  Local Notation f2dK := (SyntaxKind (Struct (@f2dEltI nwidth rv32InstBytes))).
  Local Notation f2dEpoch := (@f2dEpochI nwidth rv32InstBytes type).
  Local Notation ofsK := (SyntaxKind (Bit niaddr)).

  (** [InFlight i fullv eltv] : l'étage est occupé par un Ld/Nm de destination [i] (forme de [KamiPipeInvC.inFlight]). *)
  Definition InFlight (i: fullType type (SyntaxKind (Bit rv32RfIdx))) (fullv: bool) (eltv: fullType type (SyntaxKind d2eEltK)) :=
    fullv = true /\ (evalExpr (d2eOpType eltv) = opLd \/ evalExpr (d2eOpType eltv) = opNm) /\ evalExpr (d2eDst eltv) = i.

  (** Les faits sur l'état réel dont le progrès a besoin. *)
  Record KInv (o: RegsT) : Prop :=
    { kpinit: bool; Hkpinit: M.find "pinit"%string o = Some (existT _ (SyntaxKind Bool) kpinit);
      kpinitRq: bool; HkpinitRq: M.find "pinitRq"%string o = Some (existT _ (SyntaxKind Bool) kpinitRq);
      kstall: bool; Hkstall: M.find "stall"%string o = Some (existT _ (SyntaxKind Bool) kstall);
      kinq: fullType type rqK; Hkinq: M.find "elt.rqFromProc"%string o = Some (existT _ rqK kinq);
      koutq: fullType type rsK; Hkoutq: M.find "elt.rsToProc"%string o = Some (existT _ rsK koutq);
      kw2df: bool; Hkw2df: M.find "full.w2d"%string o = Some (existT _ (SyntaxKind Bool) kw2df);
      kd2ef: bool; Hkd2ef: M.find "full.d2e"%string o = Some (existT _ (SyntaxKind Bool) kd2ef);
      kd2e: fullType type (SyntaxKind d2eEltK); Hkd2e: M.find "elt.d2e"%string o = Some (existT _ (SyntaxKind d2eEltK) kd2e);
      ke2wf: bool; Hke2wf: M.find "full.e2w"%string o = Some (existT _ (SyntaxKind Bool) ke2wf);
      ke2w: fullType type (SyntaxKind e2wEltK); Hke2w: M.find "elt.e2w"%string o = Some (existT _ (SyntaxKind e2wEltK) ke2w);
      kstalled: fullType type (SyntaxKind d2eEltK); Hkstalled: M.find "stalled"%string o = Some (existT _ (SyntaxKind d2eEltK) kstalled);
      ksb: fullType type sbK; Hksb: M.find "sbFlags"%string o = Some (existT _ sbK ksb);
      kfEpoch: bool; HkfEpoch: M.find "fEpoch"%string o = Some (existT _ (SyntaxKind Bool) kfEpoch);
      keEpoch: bool; HkeEpoch: M.find "eEpoch"%string o = Some (existT _ (SyntaxKind Bool) keEpoch);
      kf2df: bool; Hkf2df: M.find "full.f2d"%string o = Some (existT _ (SyntaxKind Bool) kf2df);
      kf2d: fullType type f2dK; Hkf2d: M.find "elt.f2d"%string o = Some (existT _ f2dK kf2d);

      (* chargement du programme (ProcDecInv) *)
      Hinit_stall: kpinit = false -> kstall = false;
      Hinit_cnt: kpinit = false -> kpinitRq = true -> kinq = nil -> koutq = nil -> False;
      (* files mémoire et attente (ProcDecInv) *)
      Hrun: kpinit = true ->
            (kstall = false /\ kinq = nil /\ koutq = nil) \/
            (kstall = true /\ length kinq = 1%nat /\ koutq = nil) \/
            (kstall = true /\ kinq = nil /\ length koutq = 1%nat);
      (* époques (ProcThreeStInv) *)
      Hstall_w2d: kstall = true -> kw2df = false;
      Hw2d_ep1: kw2df = false -> kfEpoch = keEpoch;
      Hw2d_ep2: kfEpoch = keEpoch -> kw2df = false;
      Hw2d_d2e: kw2df = true -> kd2ef = true -> evalExpr (d2eEpoch kd2e) = kfEpoch;
      Hw2d_e2w: kw2df = true -> ke2wf = true -> evalExpr (d2eEpoch (evalExpr (e2wDecInst ke2w))) = kfEpoch;
      (* f2d (ProcFDInv) *)
      Hf2d_ep: kf2df = true -> evalExpr (f2dEpoch kf2d) = kfEpoch;
      (* décodage (ProcThreeStInv + décodeur rv32) *)
      He2w_op: ke2wf = true ->
               evalExpr (d2eOpType (evalExpr (e2wDecInst ke2w))) = opLd \/
               evalExpr (d2eOpType (evalExpr (e2wDecInst ke2w))) = opSt \/
               evalExpr (d2eOpType (evalExpr (e2wDecInst ke2w))) = opNm;
      (* tableau de bord et attente mémoire (KamiPipeInvC) *)
      Hsb: forall i, ksb i = true ->
                     InFlight i kd2ef kd2e \/ InFlight i ke2wf (evalExpr (e2wDecInst ke2w)) \/ InFlight i kstall kstalled;
      Hstalled_op: kstall = true -> evalExpr (d2eOpType kstalled) = opLd \/ evalExpr (d2eOpType kstalled) = opSt }.

  (** Le décodeur rv32 ne produit que trois types d'opérations. *)
  Lemma rv32_optype_cases: forall (rawInst: fullType type (SyntaxKind (Data rv32InstBytes))),
      evalExpr (@getOptype _ _ _ _ dec type rawInst) = opLd \/
      evalExpr (@getOptype _ _ _ _ dec type rawInst) = opSt \/
      evalExpr (@getOptype _ _ _ _ dec type rawInst) = opNm.
  Proof.
    intros. simpl. repeat (destruct (weq _ _)); auto.
  Qed.

  (** Lecture à travers les restrictions ([regsA]/[regsB] = [M.restrict]). *)
  Ltac regs_to_o H :=
    unfold regsB, regsA in H;
    repeat (rewrite M.restrict_find in H; destruct (in_dec _ _ _) in H; [|discriminate]).

  (** Réduction d'une fonction d'états de Kami appliquée à un sous-état dont les [M.find] sont connus. *)
  Ltac theta_red th rm H :=
    rewrite M.find_union in H;
    unfold th, rm in H;
    cbv [withPrefix prefixSymbol append] in H;
    repeat match goal with [Hx: M.find _ _ = Some _ |- _] => rewrite Hx in H end;
    repeat rewrite kind_eq in H; unfold eq_rect_r, eq_rect, eq_sym in H;
    repeat first [rewrite M.find_add_1 in H | rewrite M.find_add_2 in H by discriminate | rewrite M.find_empty in H].

  Ltac some_existT H :=
    let E := fresh "E" in inversion H as [E]; apply Eqdep.EqdepTheory.inj_pair2 in E; subst.

  (** Deux lectures d'un même registre d'un même état donnent la même valeur. *)
  Ltac unify_finds :=
    repeat match goal with
           | [H1: M.find ?k ?m = Some (existT _ _ ?a), H2: M.find ?k ?m = Some (existT _ _ ?b) |- _] =>
             tryif constr_eq a b then fail
             else (rewrite H1 in H2; let E := fresh "E" in inversion H2 as [E]; apply Eqdep.EqdepTheory.inj_pair2 in E; subst b)
           end.

  Lemma p4mm_kinv: forall o, reachable o p4mm -> KInv o.
  Proof.
    intros o Hre.
    destruct (p4mm_reachable_rel Hre) as [s [HR _]].
    unfold PipeRel, RtotalP, Rcomp in HR. destruct HR as [s1 [HR1 _]].
    unfold RABCDm, Rmod in HR1. destruct HR1 as [s2 [HR2 _]].
    unfold RABCD, Rcomp in HR2. destruct HR2 as [s3 [HR3 HRD]].
    unfold RDP, RD', Rcomp, Rinl in HRD. destruct HRD as [s5 [[Heq5 [_ HreD]] _]].
    unfold RABCm, Rmod in HR3. destruct HR3 as [s4 [HR4 [Heq3 _]]].
    unfold RABCP, RABC', Rcomp in HR4. destruct HR4 as [s6 [HR6 HRC]].
    unfold RC', Rcomp, Rinl in HRC. destruct HRC as [s8 [[Heq8 [_ HreC]] HRC]].
    unfold RC, Rlev in HRC. destruct HRC as [_ [_ Heq4]].
    unfold RABm, Rmod in HR6. destruct HR6 as [s7 [HR7 [Heq6 _]]].
    unfold RABC, RAB', Rcomp in HR7. destruct HR7 as [s9 [HR9 HRB]].
    unfold RB', Rcomp, Rinl in HRB. destruct HRB as [s11 [[Heq11 [_ HreB]] HRB]].
    unfold RB, Rlev in HRB. destruct HRB as [_ [_ Heq7]].
    unfold RAm, Rmod in HR9. destruct HR9 as [s10 [HR10 [Heq9 _]]].
    unfold RAB, RA', Rcomp, Rinl in HR10. destruct HR10 as [s12 [[Heq12 [_ HreA]] HRA]].
    unfold RA, Rlev in HRA. destruct HRA as [_ [_ Heq10]].
    subst s11 s8 s5 s10 s7 s4 s12 s9 s6 s3.
    pose proof (fetchICache_inv_ok HreA) as HA.
    pose proof (fun H1 H2 H3 H4 => fetchDecode_inv_ok H1 H2 H3 H4 HreB) as HB.
    specialize (HB ltac:(intros; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity)).
    pose proof (fun H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 => p3st_inv_ok H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 HreC) as HC.
    specialize (HC ltac:(intros; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity)
                   ltac:(intros; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity)
                   ltac:(intros; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity)).
    pose proof (procDec_inv_ok HreD) as HD.
    pose proof (fun H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 => p3st_prog_inv_ok H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 HreC) as HQ.
    specialize (HQ ltac:(intros; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity)
                   ltac:(intros; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity)
                   ltac:(intros; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity) ltac:(intros; reflexivity)).
    clear HreA HreB HreC HreD Hre.
    destruct HQ as [sbv7 Hsbv7 d2eeltv7 Hd2eeltv7 d2efullv7 Hd2efullv7 e2weltv7 He2weltv7 e2wfullv7 He2wfullv7
                    stallv7 Hstallv7 stalledv7 Hstalledv7 [HQ1 HQ2]].
    destruct HA as [pcvA HpcvA pinitvA HpinitvA pinitRqvA HpinitRqvA pinitRqOfsvA HpinitRqOfsvA pinitRsOfsvA HpinitRsOfsvA
                    fepochvA HfepochvA pcuvA HpcuvA bramvA HbramvA breadvA HbreadvA _ _].
    destruct HB as [pcvB HpcvB pinitvB HpinitvB pinitRqvB HpinitRqvB pinitRqOfsvB HpinitRqOfsvB pinitRsOfsvB HpinitRsOfsvB
                    pgmvB HpgmvB fepochvB HfepochvB f2dfullvB Hf2dfullvB f2deltvB Hf2deltvB _ HinvB1].
    destruct HC as [HCp [_ [_ [HCd [_ [_ [HCe HCpc]]]]]]].
    destruct HCd as [pgmvC HpgmvC rfvC HrfvC d2eeltv2 Hd2eeltv2 d2efullv2 Hd2efullv2 e2weltv2 He2weltv2 e2wfullv2 He2wfullv2 _ HCdec].
    destruct HCe as [fepochv5 Hfepochv5 d2eeltv5 Hd2eeltv5 d2efullv5 Hd2efullv5 w2deltvC Hw2deltvC w2dfullv5 Hw2dfullv5
                     e2weltv5 He2weltv5 e2wfullv5 He2wfullv5 stallv5 Hstallv5 stalledv5 Hstalledv5 eepochv5 Heepochv5 HCep].
    destruct HCpc as [pcvC HpcvC fepochv6 Hfepochv6 d2eeltv6 Hd2eeltv6 d2efullv6 Hd2efullv6 w2dfullv6 Hw2dfullv6
                      e2weltv6 He2weltv6 e2wfullv6 He2wfullv6 stallv6 Hstallv6 stalledv6 Hstalledv6 eepochv6 Heepochv6 _].
    destruct HCp as [pinitvC HpinitvC pinitRqvC HpinitRqvC pinitRqOfsvC HpinitRqOfsvC pinitRsOfsvC HpinitRsOfsvC
                     fepochvC HfepochvC sbvC HsbvC d2eeltvC Hd2eeltvC d2efullvC Hd2efullvC w2dfullvC Hw2dfullvC
                     eepochvC HeepochvC e2weltvC He2weltvC e2wfullvC He2wfullvC stallvC HstallvC stalledvC HstalledvC
                     privvC HprivvC mtipvC HmtipvC _ _ _ _].
    destruct HD as [pcvD HpcvD rfvD HrfvD privvD HprivvD pinitvD HpinitvD pinitRqvD HpinitRqvD pinitRqOfsvD HpinitRqOfsvD
                    pinitRsOfsvD HpinitRsOfsvD pgmvD HpgmvD stallvD HstallvD ieltvD HieltvD oeltvD HoeltvD HinvD].
    cbv [withPrefix prefixSymbol append] in *.
    unify_finds.
    (* Niveau A → o *)
    assert (Epinit: M.find "pinit"%string o = Some (existT _ _ pinitvA)) by (regs_to_o HpinitvA; exact HpinitvA).
    assert (EpinitRq: M.find "pinitRq"%string o = Some (existT _ _ pinitRqvA)) by (regs_to_o HpinitRqvA; exact HpinitRqvA).
    assert (EfEpoch: M.find "fEpoch"%string o = Some (existT _ _ fepochvA)) by (regs_to_o HfepochvA; exact HfepochvA).
    (* Niveau B : registres hors de thetaA → o ; identifications *)
    assert (Ef2df: M.find "full.f2d"%string o = Some (existT _ _ f2dfullvB)).
    { theta_red thetaA fetchICache_regMap Hf2dfullvB. regs_to_o Hf2dfullvB. exact Hf2dfullvB. }
    assert (Ef2d: M.find "elt.f2d"%string o = Some (existT _ _ f2deltvB)).
    { theta_red thetaA fetchICache_regMap Hf2deltvB. regs_to_o Hf2deltvB. exact Hf2deltvB. }
    assert (EfB: fepochvB = fepochvA).
    { theta_red thetaA fetchICache_regMap HfepochvB. some_existT HfepochvB. reflexivity. }
    assert (EpB: pinitvB = pinitvA).
    { theta_red thetaA fetchICache_regMap HpinitvB. some_existT HpinitvB. reflexivity. }
    (* Niveau C : registres hors de thetaB → o ; identifications *)
    assert (Estall: M.find "stall"%string o = Some (existT _ _ stallvC)).
    { theta_red thetaB fetchDecode_regMap HstallvC. regs_to_o HstallvC. exact HstallvC. }
    assert (Ew2df: M.find "full.w2d"%string o = Some (existT _ _ w2dfullvC)).
    { theta_red thetaB fetchDecode_regMap Hw2dfullvC. regs_to_o Hw2dfullvC. exact Hw2dfullvC. }
    assert (Ed2ef: M.find "full.d2e"%string o = Some (existT _ _ d2efullvC)).
    { theta_red thetaB fetchDecode_regMap Hd2efullvC. regs_to_o Hd2efullvC. exact Hd2efullvC. }
    assert (Ed2e: M.find "elt.d2e"%string o = Some (existT _ _ d2eeltvC)).
    { theta_red thetaB fetchDecode_regMap Hd2eeltvC. regs_to_o Hd2eeltvC. exact Hd2eeltvC. }
    assert (Ee2wf: M.find "full.e2w"%string o = Some (existT _ _ e2wfullvC)).
    { theta_red thetaB fetchDecode_regMap He2wfullvC. regs_to_o He2wfullvC. exact He2wfullvC. }
    assert (Ee2w: M.find "elt.e2w"%string o = Some (existT _ _ e2weltvC)).
    { theta_red thetaB fetchDecode_regMap He2weltvC. regs_to_o He2weltvC. exact He2weltvC. }
    assert (Estalled: M.find "stalled"%string o = Some (existT _ _ stalledvC)).
    { theta_red thetaB fetchDecode_regMap HstalledvC. regs_to_o HstalledvC. exact HstalledvC. }
    assert (Esb: M.find "sbFlags"%string o = Some (existT _ _ sbvC)).
    { theta_red thetaB fetchDecode_regMap HsbvC. regs_to_o HsbvC. exact HsbvC. }
    assert (EeEpoch: M.find "eEpoch"%string o = Some (existT _ _ eepochvC)).
    { theta_red thetaB fetchDecode_regMap HeepochvC. regs_to_o HeepochvC. exact HeepochvC. }
    assert (EfC: fepochvC = fepochvB).
    { theta_red thetaB fetchDecode_regMap HfepochvC. some_existT HfepochvC. reflexivity. }
    assert (EpC: pinitvC = pinitvB).
    { theta_red thetaB fetchDecode_regMap HpinitvC. some_existT HpinitvC. reflexivity. }
    (* Niveau D : files hors de thetaC → o ; identifications *)
    assert (Einq: M.find "elt.rqFromProc"%string o = Some (existT _ _ ieltvD)).
    { theta_red thetaC p3st_pdec_regMap HieltvD. regs_to_o HieltvD. exact HieltvD. }
    assert (Eoutq: M.find "elt.rsToProc"%string o = Some (existT _ _ oeltvD)).
    { theta_red thetaC p3st_pdec_regMap HoeltvD. regs_to_o HoeltvD. exact HoeltvD. }
    assert (EsD: stallvD = stallvC).
    { theta_red thetaC p3st_pdec_regMap HstallvD. some_existT HstallvD. reflexivity. }
    assert (EpD: pinitvD = pinitvC).
    { theta_red thetaC p3st_pdec_regMap HpinitvD. some_existT HpinitvD. reflexivity. }
    assert (EpRqD: pinitRqvD = pinitRqvC).
    { theta_red thetaC p3st_pdec_regMap HpinitRqvD. some_existT HpinitRqvD. reflexivity. }
    assert (EpRqC: pinitRqvC = pinitRqvB).
    { theta_red thetaB fetchDecode_regMap HpinitRqvC. some_existT HpinitRqvC. reflexivity. }
    assert (EpRqB: pinitRqvB = pinitRqvA).
    { theta_red thetaA fetchICache_regMap HpinitRqvB. some_existT HpinitRqvB. reflexivity. }
    subst stallvD pinitvD pinitRqvD pinitvC pinitRqvC pinitvB pinitRqvB fepochvC fepochvB.
    (* Les faits *)
    unfold p3st_epochs_inv_body in HCep.
    destruct HCep as (HE1 & HE2 & HE3 & HE4 & HE5 & HE6 & HE7 & HE8 & HE9 & HE10 & HE11).
    unfold fetchDecode_inv_body in HinvB1.
    unfold p3st_decode_inv_body in HCdec.
    destruct HinvD as [HD0 HD1].
    refine (Build_KInv o _ Epinit _ EpinitRq _ Estall _ Einq _ Eoutq _ Ew2df _ Ed2ef _ Ed2e _ Ee2wf _ Ee2w
                       _ Estalled _ Esb _ EfEpoch _ EeEpoch _ Ef2df _ Ef2d _ _ _ _ _ _ _ _ _ _ _ _).
    - intros Hp. specialize (HD0 Hp). destruct HD0 as [_ [_ Hs]]. exact Hs.
    - intros Hp Hrq Hi Ho. specialize (HD0 Hp). destruct HD0 as [_ [Hc _]].
      unfold pgm_init_rq_rs_inv in Hc. subst ieltvD oeltvD pinitRqvA. simpl in Hc.
      pose proof (wordToNat_bound pinitRsOfsvD). lia.
    - intros Hp. specialize (HD1 Hp). unfold fifo_empty_inv, fifo_not_empty_inv in HD1.
      destruct HD1 as [H1 | [[H1 _] | H1]]; [left | right; left | right; right]; tauto.
    - exact HE8.
    - exact HE2.
    - exact HE1.
    - intros Hw Hd. specialize (HE5 Hw). destruct HE5 as [H5 _]. exact (H5 Hd).
    - intros Hw He. specialize (HE5 Hw). destruct HE5 as [_ H5]. exact (H5 He).
    - intros Hf. specialize (HinvB1 Hf). destruct HinvB1 as [_ [_ H]]. exact H.
    - intros He. specialize (HCdec He). destruct HCdec as [[_ [Hop _]] _].
      match type of Hop with _ = ?r => replace (evalExpr (d2eOpType (evalExpr (e2wDecInst e2weltvC)))) with r by (symmetry; exact Hop) end.
      apply rv32_optype_cases.
    - intros i Hi. specialize (HQ1 i Hi). unfold KamiPipeInvC.inFlight in HQ1. unfold InFlight. exact HQ1.
    - exact HQ2.
  Qed.
End PipeInv.
