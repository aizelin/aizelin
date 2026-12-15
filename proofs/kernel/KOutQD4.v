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
Require Import KSiteExt KCfgInj KUserPC.
Require Import KImageHex KImageHex2 KReset KFinalC KStepIAA KUtRel KUtRelC KIrqTransportC KTrapAnyR KStepIB KStepIC KSiteExtImg KIrqMem KIrqPend KMemU KNodeInvL KResumeB KFrameL4c KStepID KStepIBn KStepIF KStepIG KIsoMem KMemHi KHiNone KFrameL4 KSafeO KSafeGI KSafeGOI KGoodIB KNodeInv KNodeInvA KUserAl KXProg KStepIGH KLogU KXsProg KTrapG KStepI KStepIA KGood2I KLoopI KHwInvI KHwMem KHwMie KIrqPhase KIrqDrive.
Require Import processor.KernelUnch processor.KernelUserNI processor.KernelPmpSnip.
Require Import KOutQW.
Require Import KOutQS KOutQT KOutQI KOutQI2 KOutQI3 KOutQK.
Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.
Require Import KUConProl KUConProlQI KOutQJ KOutQN KHwOutD KOutQD KOutQL.
Require Import KOutQD7.
Open Scope Z_scope. Close Scope ilist_scope. Close Scope string_scope.
Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation ic k := (Z.of_nat (k mod 20)).

(** * Lot D, étape 2 : les cas de tour de [AutoQI] sur [RchX]/[QIfldX] (avant le premier envoi). *)

(** ** [RchX] : copies de [Rch_facts], [Rch_CR/CH/RR/RS], [Rch_send] *)
Lemma RchX_facts t py cp hv rp rv q0n q1n : RchX t py cp hv rp rv q0n q1n ->
  (t < 3)%nat /\ (q0n = 0%nat \/ q0n = 1%nat) /\ (q1n <= 1)%nat /\
  (cp = 0x3000 \/ cp = 0x3068 \/ cp = 0x3078) /\ (rp = 0x1C00 \/ rp = 0x1C10 \/ rp = 0x1C24) /\
  (cp <> 0x3068 -> hv = false) /\ (rp <> 0x1C10 -> rv = false) /\ (t = 0%nat -> py = false -> q0n = 0%nat).
Proof.
  intros [H | H].
  - exact (Rch_facts _ _ _ _ _ _ _ _ H).
  - unfold RLX0 in H. cbn [In] in H.
    repeat (destruct H as [E | H]; [ inversion E; subst; clear E;
      repeat split; try lia; try (intros; discriminate); try (left; reflexivity); try (right; left; reflexivity); try (right; right; reflexivity) | ]).
    contradiction.
Qed.
Lemma RchX_CR py cp hv rp rv q0n q1n : RchX 1%nat py cp hv rp rv q0n q1n -> cp <> 0x3068 ->
  RchX 2%nat py 0x3068 (Nat.ltb 0 q1n) rp rv q0n 0%nat.
Proof.
  intros H Hn. pose proof (RchX_nxt (1%nat, py, cp, hv, rp, rv, q0n, q1n) H) as H'. cbn [nxt] in H'.
  assert (E : Z.eqb cp 0x3068 = false) by (apply Z.eqb_neq; exact Hn). rewrite E in H'.
  apply in_app_or in H'. exact H'.
Qed.
Lemma RchX_CH py hv rp rv q0n q1n : RchX 1%nat py 0x3068 hv rp rv q0n q1n -> RchX 2%nat py 0x3078 false rp rv q0n q1n.
Proof.
  intros H. pose proof (RchX_nxt (1%nat, py, 0x3068, hv, rp, rv, q0n, q1n) H) as H'.
  change (nxt (1%nat, py, 0x3068, hv, rp, rv, q0n, q1n)) with (2%nat, py, 0x3078, false, rp, rv, q0n, q1n) in H'.
  apply in_app_or in H'. exact H'.
Qed.
Lemma RchX_RR py cp hv rp rv q0n q1n : RchX 2%nat py cp hv rp rv q0n q1n -> (rp <> 0x1C10 \/ rv = false) ->
  RchX 0%nat py cp hv 0x1C10 (Nat.ltb 0 q0n) 0%nat q1n.
Proof.
  intros H Hn. pose proof (RchX_nxt (2%nat, py, cp, hv, rp, rv, q0n, q1n) H) as H'. cbn [nxt] in H'.
  assert (E : Z.eqb rp 0x1C10 && rv = false).
  { destruct Hn as [Hn | ->]; [rewrite (proj2 (Z.eqb_neq _ _) Hn); reflexivity | apply Bool.andb_false_r]. }
  rewrite E in H'. apply in_app_or in H'. exact H'.
Qed.
Lemma RchX_RS py cp hv q0n q1n : RchX 2%nat py cp hv 0x1C10 true q0n q1n -> RchX 0%nat py cp hv 0x1C24 false q0n 1%nat.
Proof.
  intros H. pose proof (RchX_nxt (2%nat, py, cp, hv, 0x1C10, true, q0n, q1n) H) as H'.
  change (nxt (2%nat, py, cp, hv, 0x1C10, true, q0n, q1n)) with (0%nat, py, cp, hv, 0x1C24, false, q0n, 1%nat) in H'.
  apply in_app_or in H'. exact H'.
Qed.
Lemma RchX_send py cp hv q0n q1n : RchX 2%nat py cp hv 0x1C10 true q0n q1n -> q1n = 0%nat.
Proof.
  intros [H | H]; [ exact (Rch_send _ _ _ _ _ H) | ].
  unfold RLX0 in H. cbn [In] in H. repeat (destruct H as [E | H]; [ discriminate E | ]). contradiction.
Qed.

(** ** [QIfldX] : [QIfld] où le producteur (sauvé ou courant) peut être dans le prologue *)
Definition ProdFldX (k : nat) (ctxs : list word) (py : bool) (hv : bool) (q1n : nat) (rv : bool) (q0n : nat) : Prop :=
  (exists n j, PCtxW ctxs n j /\ psite n = siteI py /\ px8 n j = ic (pidx k hv q1n rv q0n)) \/ (exists n, PrologCtx ctxs n).

Definition QIfldX (k : nat) (curp : word) (ctxs : list word) (qs : list (list word * list word))
  (m0 : RiscvMachine.RiscvMachine) (py : bool) (cp : Z) (hv : bool) (rp : Z) (rv : bool) (q0n : nat) (q1n : nat) : Prop :=
  (W2N curp = 1%nat -> RiscvMachine.getPc m0 = pcZ cp /\ (cp = 0x3068 -> getReg (RiscvMachine.getRegs m0) 11 = hvreg k hv)) /\
  (W2N curp <> 1%nat -> ctxw ctxs 1 32 = pcZ cp /\ (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg k hv)) /\
  (W2N curp = 2%nat -> RiscvMachine.getPc m0 = pcZ rp /\ (rp = 0x1C10 -> getReg (RiscvMachine.getRegs m0) 11 = rvreg k hv q1n rv)) /\
  (W2N curp <> 2%nat -> ctxw ctxs 2 32 = pcZ rp /\ (rp = 0x1C10 -> ctxw ctxs 2 11 = rvreg k hv q1n rv)) /\
  (W2N curp = 0%nat -> (exists n j, RiscvMachine.getPc m0 = pcZ n /\ ProdPcOK n (getReg (RiscvMachine.getRegs m0) 8) j /\
       ProdRegsW n (RiscvMachine.getRegs m0) j /\ psite n = siteI py /\ px8 n j = ic (pidx k hv q1n rv q0n)) \/
       (exists n regs, RiscvMachine.getPc m0 = pcZ n /\ ProlPc n /\ ProlRegs n regs /\ (forall r, In r save_regs -> getReg regs r = getReg (RiscvMachine.getRegs m0) r) /\ getReg regs 2 = getReg (RiscvMachine.getRegs m0) 2)) /\
  (W2N curp <> 0%nat -> ProdFldX k ctxs py hv q1n rv q0n) /\
  q0of qs = q0cont k hv q1n rv q0n /\ q1of qs = q1w k hv q1n.

Definition AutoXI (k : nat) (curp : word) (ctxs : list word) (qs : list (list word * list word))
  (m0 : RiscvMachine.RiscvMachine) : Prop :=
  exists py cp hv rp rv q0n q1n, RchX (W2N curp) py cp hv rp rv q0n q1n /\ QIfldX k curp ctxs qs m0 py cp hv rp rv q0n q1n.

Definition GoodXbase (k : nat) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
    RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
    CtxAllI (pr_npn imgP) 0%nat ctxs /\ PmpPc (RiscvMachine.getPc m0) h0 /\
    (W2N curp <> 0%nat -> USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8)) /\
    RiscvMachine.getLog m0 = outlog k /\ AutoXI k curp ctxs qs m0.

(** Lien d'arrivée : le multiplet [a] de [RchX] est celui du couple (processus courant, état) ; [GoodXbaseT k a s] = [GoodXbase k s] avec le multiplet nommé.
    Les lemmes de tour concluent avec [a = nxt (multiplet de départ)] (cf. [RchX_nxt] de KHwOutD : [nxt a] reste dans [RL ++ RLX0]). *)
Definition AutoXT (k : nat) (curp : word) (ctxs : list word) (qs : list (list word * list word))
  (m0 : RiscvMachine.RiscvMachine) (a : TT) : Prop :=
  match a with (t, py, cp, hv, rp, rv, q0n, q1n) =>
    t = W2N curp /\ RchX t py cp hv rp rv q0n q1n /\ QIfldX k curp ctxs qs m0 py cp hv rp rv q0n q1n end.

Definition GoodXbaseT (k : nat) (a : TT) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
    RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
    CtxAllI (pr_npn imgP) 0%nat ctxs /\ PmpPc (RiscvMachine.getPc m0) h0 /\
    (W2N curp <> 0%nat -> USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8)) /\
    RiscvMachine.getLog m0 = outlog k /\ AutoXT k curp ctxs qs m0 a.

Lemma GoodXbaseT_GoodXbase k a s : GoodXbaseT k a s -> GoodXbase k s.
Proof.
  intros (curp & ctxs & qs & R & m0 & mc0 & h0 & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10).
  destruct a as [ [ [ [ [ [ [t py] cp] hv] rp] rv] q0n] q1n]. destruct H10 as (Ht & HR & HQ). subst t.
  exists curp, ctxs, qs, R, m0, mc0, h0.
  refine (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 _))))))))).
  exists py, cp, hv, rp, rv, q0n, q1n. exact (conj HR HQ).
Qed.

Lemma mk_goodX k' curp' ctxs' qs' R' m mc h2 py cp hv rp rv q0n q1n :
  Dyn imgP curp' ctxs' qs' R' m mc h2 -> PmpAny h2 -> UHi (RiscvMachine.getMem m) ->
  RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) ->
  CtxAllI (pr_npn imgP) 0%nat ctxs' -> PmpPc (RiscvMachine.getPc m) h2 ->
  (W2N curp' <> 0%nat -> USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8)) ->
  RiscvMachine.getLog m = outlog k' -> RchX (W2N curp') py cp hv rp rv q0n q1n -> QIfldX k' curp' ctxs' qs' m py cp hv rp rv q0n q1n ->
  GoodXbase k' (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User).
Proof.
  intros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10. exists curp', ctxs', qs', R', m, mc, h2.
  refine (conj eq_refl (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 _))))))))).
  exists py, cp, hv, rp, rv, q0n, q1n. exact (conj H9 H10).
Qed.

Lemma mk_goodXT {a} k' curp' ctxs' qs' R' m mc h2 py cp hv rp rv q0n q1n :
  Dyn imgP curp' ctxs' qs' R' m mc h2 -> PmpAny h2 -> UHi (RiscvMachine.getMem m) ->
  RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) ->
  CtxAllI (pr_npn imgP) 0%nat ctxs' -> PmpPc (RiscvMachine.getPc m) h2 ->
  (W2N curp' <> 0%nat -> USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8)) ->
  RiscvMachine.getLog m = outlog k' -> RchX (W2N curp') py cp hv rp rv q0n q1n -> QIfldX k' curp' ctxs' qs' m py cp hv rp rv q0n q1n ->
  (W2N curp', py, cp, hv, rp, rv, q0n, q1n) = a ->
  GoodXbaseT k' a (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User).
Proof.
  intros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 Ha. subst a. exists curp', ctxs', qs', R', m, mc, h2.
  refine (conj eq_refl (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 _))))))))).
  exact (conj eq_refl (conj H9 H10)).
Qed.

Ltac lkX Hc Hcur := rewrite ?Hcur, ?Hc; cbv beta iota delta [nxt];
  first [ reflexivity | rewrite ?Bool.andb_false_r; reflexivity
        | (match goal with H : ?c <> _ |- context [Z.eqb ?c _] => rewrite (proj2 (Z.eqb_neq _ _) H); reflexivity end) ].

Lemma QIX_c2 k curp ctxs qs m0 py cp hv rp rv q0n q1n :
  W2N curp = 2%nat -> RiscvMachine.getPc m0 = pcZ rp -> (rp = 0x1C10 -> getReg (RiscvMachine.getRegs m0) 11 = rvreg k hv q1n rv) ->
  ctxw ctxs 1 32 = pcZ cp -> (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg k hv) ->
  ProdFldX k ctxs py hv q1n rv q0n ->
  q0of qs = q0cont k hv q1n rv q0n -> q1of qs = q1w k hv q1n -> QIfldX k curp ctxs qs m0 py cp hv rp rv q0n q1n.
Proof.
  intros Hc Hpc Hr2 Hc1 Hr HP Hq0 Hq1. unfold QIfldX.
  refine (conj (fun E => _) (conj (fun _ => conj Hc1 Hr) (conj (fun _ => conj Hpc Hr2) (conj (fun H => False_ind _ (H Hc))
    (conj (fun E => _) (conj (fun _ => HP) (conj Hq0 Hq1))))))); exfalso; lia.
Qed.

Lemma QIX_c1 k curp ctxs qs m0 py cp hv rp rv q0n q1n :
  W2N curp = 1%nat -> RiscvMachine.getPc m0 = pcZ cp ->
  (cp = 0x3068 -> getReg (RiscvMachine.getRegs m0) 11 = hvreg k hv) ->
  ctxw ctxs 2 32 = pcZ rp -> (rp = 0x1C10 -> ctxw ctxs 2 11 = rvreg k hv q1n rv) ->
  ProdFldX k ctxs py hv q1n rv q0n ->
  q0of qs = q0cont k hv q1n rv q0n -> q1of qs = q1w k hv q1n -> QIfldX k curp ctxs qs m0 py cp hv rp rv q0n q1n.
Proof.
  intros Hc Hpc Hr Hc2 Hr2 HP Hq0 Hq1. unfold QIfldX.
  refine (conj (fun _ => conj Hpc Hr) (conj (fun H => False_ind _ (H Hc)) (conj (fun E => _) (conj (fun _ => conj Hc2 Hr2)
    (conj (fun E => _) (conj (fun _ => HP) (conj Hq0 Hq1))))))); exfalso; lia.
Qed.

Lemma QIX_c0 k curp ctxs qs m0 py cp hv rp rv q0n q1n :
  W2N curp = 0%nat ->
  ((exists n j, RiscvMachine.getPc m0 = pcZ n /\ ProdPcOK n (getReg (RiscvMachine.getRegs m0) 8) j /\ ProdRegsW n (RiscvMachine.getRegs m0) j /\ psite n = siteI py /\ px8 n j = ic (pidx k hv q1n rv q0n)) \/
   (exists n regs, RiscvMachine.getPc m0 = pcZ n /\ ProlPc n /\ ProlRegs n regs /\ (forall r, In r save_regs -> getReg regs r = getReg (RiscvMachine.getRegs m0) r) /\ getReg regs 2 = getReg (RiscvMachine.getRegs m0) 2)) ->
  ctxw ctxs 1 32 = pcZ cp -> (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg k hv) ->
  ctxw ctxs 2 32 = pcZ rp -> (rp = 0x1C10 -> ctxw ctxs 2 11 = rvreg k hv q1n rv) ->
  q0of qs = q0cont k hv q1n rv q0n -> q1of qs = q1w k hv q1n -> QIfldX k curp ctxs qs m0 py cp hv rp rv q0n q1n.
Proof.
  intros Hc HR Hc1 Hr Hc2 Hr2 Hq0 Hq1. unfold QIfldX.
  refine (conj (fun E => _) (conj (fun _ => conj Hc1 Hr) (conj (fun E => _) (conj (fun _ => conj Hc2 Hr2)
    (conj (fun _ => HR) (conj (fun H => False_ind _ (H Hc)) (conj Hq0 Hq1))))))); exfalso; lia.
Qed.

(** ** Le contexte du prologue survit à un tour qui ne touche pas au processus 0 *)
Lemma PrologCtx_same ctxs ctxs' n :
  (forall k, (k < 36)%nat -> nth (36 * 0 + k) ctxs' (bits.of_Z 32 0) = nth (36 * 0 + k) ctxs (bits.of_Z 32 0)) ->
  PrologCtx ctxs n -> PrologCtx ctxs' n.
Proof.
  intros Hs (H32 & Hp & R & HRs & H2 & HR).
  refine (conj (eq_trans (Hs 32%nat ltac:(lia)) H32) (conj Hp (ex_intro _ R (conj _ (conj _ HR))))).
  - intros r Hr. exact (eq_trans (HRs r Hr) (eq_sym (Hs (Z.to_nat r) (save_lt r Hr)))).
  - exact (eq_trans H2 (eq_sym (Hs 2%nat ltac:(lia)))).
Qed.

Lemma ProdFldX_same k ctxs ctxs' py hv q1n rv q0n :
  (forall k, (k < 36)%nat -> nth (36 * 0 + k) ctxs' (bits.of_Z 32 0) = nth (36 * 0 + k) ctxs (bits.of_Z 32 0)) ->
  ProdFldX k ctxs py hv q1n rv q0n -> ProdFldX k ctxs' py hv q1n rv q0n.
Proof.
  intros Hs [(n & j & HP & Hsite & Hpx) | (n & HP)].
  - left. exists n, j. exact (conj (PCtxW_same ctxs ctxs' n j Hs HP) (conj Hsite Hpx)).
  - right. exists n. exact (PrologCtx_same ctxs ctxs' n Hs HP).
Qed.

Lemma ProdFldX_conv k1 k2 ctxs ctxs' py hv1 q1n1 rv1 q0n1 hv2 q1n2 rv2 q0n2 :
  (forall k, (k < 36)%nat -> nth (36 * 0 + k) ctxs' (bits.of_Z 32 0) = nth (36 * 0 + k) ctxs (bits.of_Z 32 0)) ->
  (forall n j, px8 n j = ic (pidx k1 hv1 q1n1 rv1 q0n1) -> px8 n j = ic (pidx k2 hv2 q1n2 rv2 q0n2)) ->
  ProdFldX k1 ctxs py hv1 q1n1 rv1 q0n1 -> ProdFldX k2 ctxs' py hv2 q1n2 rv2 q0n2.
Proof.
  intros Hs Hc [(n & j & HP & Hsite & Hpx) | (n & HP)].
  - left. exists n, j. exact (conj (PCtxW_same ctxs ctxs' n j Hs HP) (conj Hsite (Hc _ _ Hpx))).
  - right. exists n. exact (PrologCtx_same ctxs ctxs' n Hs HP).
Qed.

(** Reprise du producteur dans le prologue (analogue de [KOutQS.resume_prod]). *)
Lemma resume_prol ctxs ctxs' n (regs : regsT) pc :
  (forall k, (k < 36)%nat -> nth (36 * 0 + k) ctxs' (bits.of_Z 32 0) = nth (36 * 0 + k) ctxs (bits.of_Z 32 0)) ->
  PrologCtx ctxs n ->
  pc = ZToReg (Z.land (Zmod.unsigned (nth (36 * 0 + 32) ctxs' (bits.of_Z 32 0))) (-4)) ->
  (forall r, In r save_regs -> getReg regs r = nth (36 * 0 + Z.to_nat r) ctxs' (bits.of_Z 32 0)) ->
  getReg regs 2 = nth (36 * 0 + 2) ctxs' (bits.of_Z 32 0) ->
  pc = pcZ n /\ ProlPc n /\ exists R0, ProlRegs n R0 /\ (forall r, In r save_regs -> getReg R0 r = getReg regs r) /\ getReg R0 2 = getReg regs 2.
Proof.
  intros Hs HP Hpc Hr Hsp. pose proof (PrologCtx_same _ _ _ Hs HP) as HP'.
  destruct HP' as (H32 & Hp & R & HRs & H2 & HR).
  assert (Hal : Z.land n 3 = 0) by (destruct Hp as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | -> ] ] ] ] ] ] ] ]; reflexivity).
  assert (Hrg : 0 <= n < 2 ^ 32) by (destruct Hp as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | -> ] ] ] ] ] ] ] ]; lia).
  refine (conj _ (conj Hp (ex_intro _ R (conj HR (conj _ (eq_trans H2 (eq_sym Hsp))))))).
  - rewrite Hpc. change (nth (36 * 0 + 32) ctxs' (bits.of_Z 32 0)) with (ctxw ctxs' 0 32). rewrite H32.
    unfold pcZ. rewrite unsigned_ZToReg32 by lia. rewrite (land_m4_aligned n Hal). reflexivity.
  - intros r Hrr. exact (eq_trans (HRs r Hrr) (eq_sym (Hr r Hrr))).
Qed.

(** ** Les cas de tour *)
Lemma case_XR k curp ctxs qs R m0 mc0 h0 t s' py cp hv rp rv q0n q1n :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 1%nat -> RchX 1%nat py cp hv rp rv q0n q1n -> cp <> 0x3068 ->
  QIfldX k curp ctxs qs m0 py cp hv rp rv q0n q1n ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodXbaseT k (nxt (W2N curp, py, cp, hv, rp, rv, q0n, q1n)) s'.
Proof.
  intros HD Hc HR Hcp HQ HTV Hlog HNW.
  destruct (RchX_facts _ _ _ _ _ _ _ _ HR) as (_ & Hq0n & Hq1n & Hcp3 & HP3 & Hhv & _).
  pose proof (Hhv Hcp) as Hhv'.
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  destruct (Q1 Hc) as (Hpc0 & _). destruct (Q4 ltac:(lia)) as (Hc2 & Hr2).
  pose proof (Q6 ltac:(lia)) as HPS.
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  assert (Hpc3 : RiscvMachine.getPc m0 = pcZ 0x3000 \/ RiscvMachine.getPc m0 = pcZ 0x3078).
  { rewrite Hpc0. destruct Hcp3 as [-> | [-> | ->] ]; [left; reflexivity | exfalso; apply Hcp; reflexivity | right; reflexivity]. }
  destruct (V4 Hpc3) as (-> & (H17 & _) & (H10 & H11)).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_recv E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
  assert (Hnew : q1of qs' = [] /\ q0of qs' = q0of qs /\ ctxw ctxs' 1 11 = hvreg k (Nat.ltb 0 q1n) /\
      (forall q, (q < 3)%nat -> q <> 1%nat -> ctxw ctxs' q 11 = ctxw E q 11)).
  { subst hv. assert (Hq1o : q1n = 0%nat \/ q1n = 1%nat) by lia. destruct Hq1o as [Hz | Hz].
    - subst q1n.
      destruct (agree_recv_empty ctxs' E qs' qs Hag Q8) as (A & B & C). refine (conj A (conj B (conj _ _))).
      + exact (eq_trans (C 1%nat ltac:(lia)) (eq_trans E11 H11)).
      + intros q Hq Hne. exact (C q Hq).
    - subst q1n.
      assert (Hq1v : q1of qs = [msgw (ic k)]) by (rewrite Q8; cbv [q1w b2n]; rewrite Nat.add_0_r; reflexivity).
      destruct (agree_recv ctxs' E qs' qs (msgw (ic k)) Hag Hq1v) as (A & B & C & D). exact (conj A (conj B (conj C D))). }
  destruct Hnew as (Hq1' & Hq0' & H11' & Hl).
  subst s'.
  match goal with |- GoodXbaseT _ ?a0 _ => refine (mk_goodXT (a := a0) k curp' ctxs' qs' R' m mc h2 py 0x3068 (Nat.ltb 0 q1n) rp rv q0n 0%nat HD' Hpm Hhi Hnp HCI
            (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _ _ ltac:(lkX Hc Hcur')) end.
  - rewrite Hcur'. exact (RchX_CR py cp hv rp rv q0n q1n HR Hcp).
  - refine (QIX_c2 k curp' ctxs' qs' m py 0x3068 (Nat.ltb 0 q1n) rp rv q0n 0%nat Hcur' _ _ _ _ _ _ _).
    + rewrite Hpc, Hcur'. kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. exact (al_pp rp HP3).
    + intros Hrp. rewrite R11, Hcur'. rewrite <- (rvreg_CR k hv q1n rv Hhv' Hq1n). exact (eq_trans (Hl 2%nat ltac:(lia) ltac:(lia)) (eq_trans (HEo 2%nat 11%nat ltac:(lia) ltac:(lia)) (Hr2 Hrp))).
    + rewrite H32, HE32. try reflexivity.
    + intros _. exact H11'.
    + refine (ProdFldX_conv _ _ ctxs ctxs' _ _ _ _ _ _ _ _ _ Hsame _ HPS). intros n0 j0 Hpx0. rewrite <- (pidx_CR k hv q1n rv q0n Hhv' Hq1n). exact Hpx0.
    + rewrite Hq0', Q7. exact (q0cont_CR k hv q1n rv q0n Hhv' Hq1n).
    + rewrite Hq1'. reflexivity.
Qed.

Lemma case_XH k curp ctxs qs R m0 mc0 h0 t s' py hv rp rv q0n q1n :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 1%nat -> RchX 1%nat py 0x3068 hv rp rv q0n q1n ->
  QIfldX k curp ctxs qs m0 py 0x3068 hv rp rv q0n q1n -> RiscvMachine.getLog m0 = outlog k ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) ->
  NextWI imgP 0%nat curp ctxs qs t s' -> GoodXbaseT (k + b2n hv) (nxt (W2N curp, py, 0x3068, hv, rp, rv, q0n, q1n)) s'.
Proof.
  intros HD Hc HR HQ Hl0 HTV Hlog HNW.
  destruct (RchX_facts _ _ _ _ _ _ _ _ HR) as (_ & Hq0n & Hq1n & Hcp3 & HP3 & _).
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  destruct (Q1 Hc) as (Hpc0 & Hr11'). pose proof (Hr11' eq_refl) as Hr11. destruct (Q4 ltac:(lia)) as (Hc2 & Hr2).
  pose proof (Q6 ltac:(lia)) as HPS.
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog (k + b2n hv)).
  { assert (E1 : RiscvMachine.getLog m = logOf s') by (rewrite Hs'; reflexivity).
    rewrite E1, Hlog, Hl0. unfold phase_log. rewrite Hpc0, reg_eqb_refl32, Hr11.
    destruct hv; cbn [hvreg b2n].
    - replace (k + 1)%nat with (S k) by lia. reflexivity.
    - rewrite Nat.add_0_r. unfold cons_out. rewrite reg_eqb_refl32. reflexivity. }
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  destruct (V5 Hpc0) as (-> & (H17 & _) & _).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_yield E 1 (eq_trans E17 H17)) in Hag.
  destruct (agree_yield ctxs' E qs' qs 1 Hag) as (Hq0' & Hq1' & Hloc).
  subst s'.
  match goal with |- GoodXbaseT _ ?a0 _ => refine (mk_goodXT (a := a0) (k + b2n hv) curp' ctxs' qs' R' m mc h2 py 0x3078 false rp rv q0n q1n HD' Hpm Hhi Hnp HCI
            (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _ _ ltac:(lkX Hc Hcur')) end.
  - rewrite Hcur'. exact (RchX_CH py hv rp rv q0n q1n HR).
  - assert (Hn78 : (0x3078 = 0x3068 -> False)%Z) by (intro E0; lia).
    refine (QIX_c2 (k + b2n hv) curp' ctxs' qs' m py 0x3078 false rp rv q0n q1n Hcur' _ _ _ (fun E0 => False_ind _ (Hn78 E0)) _ _ _).
    + rewrite Hpc, Hcur'. kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. exact (al_pp rp HP3).
    + intros Hrp. rewrite R11, Hcur', <- rvreg_shift.
      exact (eq_trans (Hloc 2%nat ltac:(lia)) (eq_trans (HEo 2%nat 11%nat ltac:(lia) ltac:(lia)) (Hr2 Hrp))).
    + rewrite H32, HE32. try reflexivity.
    + refine (ProdFldX_conv _ _ ctxs ctxs' _ _ _ _ _ _ _ _ _ Hsame _ HPS). intros n0 j0 Hpx0. rewrite <- pidx_shift. exact Hpx0.
    + rewrite Hq0', Q7. exact (q0cont_shift k hv q1n rv q0n).
    + rewrite Hq1', Q8. exact (q1w_shift k hv q1n).
Qed.

Lemma case_XRR k curp ctxs qs R m0 mc0 h0 t s' py cp hv rp rv q0n q1n :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 2%nat -> RchX 2%nat py cp hv rp rv q0n q1n -> (rp <> 0x1C10 \/ rv = false) ->
  QIfldX k curp ctxs qs m0 py cp hv rp rv q0n q1n ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> X2Fact (pr_cbase imgP) (pr_npn imgP) curp s' -> GoodXbaseT k (nxt (W2N curp, py, cp, hv, rp, rv, q0n, q1n)) s'.
Proof.
  intros HD Hc HR Hn HQ HTV Hlog HNW HX.
  destruct (RchX_facts _ _ _ _ _ _ _ _ HR) as (_ & Hq0n & Hq1n & Hcp3 & HP3 & Hhv & Hrvf & _).
  assert (Hrv : rv = false) by (destruct Hn as [Hn | Hn]; [exact (Hrvf Hn) | exact Hn]). subst rv.
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  destruct (Q2 ltac:(lia)) as (Hc1 & Hr1). destruct (Q3 Hc) as (Hpc0 & Hr11).
  pose proof (Q6 ltac:(lia)) as HPS0.
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  assert (Hp1 : pcE = 0x1C0C /\ RelRecvRp r).
  { destruct HP3 as [E0 | [E0 | E0] ].
    - exact (V6 (or_introl (eq_trans Hpc0 (f_equal pcZ E0)))).
    - assert (Hrb : Utility.reg_eqb (getReg (RiscvMachine.getRegs m0) 11) (ZToReg (-1)) = true)
        by (rewrite (Hr11 E0); exact (reg_eqb_refl32 _)).
      exact (proj1 (V7 (eq_trans Hpc0 (f_equal pcZ E0))) Hrb).
    - exact (V6 (or_intror (eq_trans Hpc0 (f_equal pcZ E0)))). }
  destruct Hp1 as (-> & H17 & H10 & H11).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 0%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_recv_r E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
  assert (Hnew : q0of qs' = [] /\ q1of qs' = q1of qs /\ ctxw ctxs' 2 11 = rvreg k hv q1n (Nat.ltb 0 q0n) /\
      (forall q, (q < 3)%nat -> q <> 2%nat -> ctxw ctxs' q 11 = ctxw E q 11)).
  { destruct Hq0n as [Hz | Hz]; subst q0n.
    - destruct (agree_recv_r_empty ctxs' E qs' qs Hag Q7) as (A & B & C). refine (conj A (conj B (conj _ _))).
      + exact (eq_trans (C 2%nat ltac:(lia)) (eq_trans E11 H11)).
      + intros q Hq Hne. exact (C q Hq).
    - assert (Hq0v : q0of qs = [msgw (ic (k + (b2n hv + q1n)))]).
      { rewrite Q7. cbv [q0cont]. replace (b2n false) with 0%nat by reflexivity. rewrite Nat.add_0_r. reflexivity. }
      destruct (agree_recv_r ctxs' E qs' qs _ Hag Hq0v) as (A & B & C & D). exact (conj A (conj B (conj C D))). }
  destruct Hnew as (Hq0' & Hq1' & H11' & Hl).
  destruct HPS0 as [(n & j & HPS & Hsite & Hpx) | (n & HPC)].
  {
  pose proof (PCtxW_same ctxs ctxs' n j Hsame HPS) as HP'.
  rewrite Hcur' in Hpc, Hregs.
  destruct (resume_prod ctxs ctxs' n j (RiscvMachine.getRegs m) (RiscvMachine.getPc m) Hsame HPS Hpc Hregs) as (Hpcn & Hok & Hrw).
  pose proof (PCtxW_range ctxs n j HPS) as (Hnr & _).
  subst s'.
  match goal with |- GoodXbaseT _ ?a0 _ => refine (mk_goodXT (a := a0) k curp' ctxs' qs' R' m mc h2 py cp hv 0x1C10 (Nat.ltb 0 q0n) 0%nat q1n HD' Hpm Hhi Hnp HCI _
            (fun H => False_ind _ (H Hcur')) Hlg _ _ ltac:(lkX Hc Hcur')) end.
  - rewrite Hpcn. exact (resume_pmp ctxs' curp' qs' R' m mc h2 n HD' Hcur' HCI (proj1 HP') ltac:(lia)).
  - rewrite Hcur'. exact (RchX_RR py cp hv rp false q0n q1n HR Hn).
  - refine (QIX_c0 k curp' ctxs' qs' m py cp hv 0x1C10 (Nat.ltb 0 q0n) 0%nat q1n Hcur' _ _ _ _ _ _ _).
    + left. exists n, j. refine (conj Hpcn (conj Hok (conj Hrw (conj Hsite _)))). rewrite <- (pidx_RR k hv q1n q0n ltac:(destruct Hq0n; lia)). exact Hpx.
    + cold Hkeep HEo 1%nat 32%nat Hc1.
    + intros Hcp. exact (eq_trans (Hl 1%nat ltac:(lia) ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) (Hr1 Hcp))).
    + rewrite H32, HE32. try reflexivity.
    + intros _. exact H11'.
    + rewrite Hq0'. reflexivity.
    + rewrite Hq1'. exact Q8.
  }
  {
  assert (Hsp : getReg (RiscvMachine.getRegs m) 2 = ctxw ctxs' (W2N curp') 2) by (rewrite Hs' in HX; refine (x2fact_sp curp curp' ctxs' qs' R' m mc h2 HD' _ HX); rewrite Hc, Hcur'; reflexivity).
  pose proof (PrologCtx_same ctxs ctxs' n Hsame HPC) as HP'.
  rewrite Hcur' in Hpc, Hregs.
  destruct (resume_prol ctxs ctxs' n (RiscvMachine.getRegs m) (RiscvMachine.getPc m) Hsame HPC Hpc Hregs (eq_trans Hsp (f_equal (fun w => ctxw ctxs' w 2) Hcur'))) as (Hpcn & Hpn & R0 & HR0 & Hag0 & Hsp0).
  assert (Hnr : 0x2000 <= n < 0x3000) by (unfold ProlPc in Hpn; lia).
  subst s'.
  match goal with |- GoodXbaseT _ ?a0 _ => refine (mk_goodXT (a := a0) k curp' ctxs' qs' R' m mc h2 py cp hv 0x1C10 (Nat.ltb 0 q0n) 0%nat q1n HD' Hpm Hhi Hnp HCI _
            (fun H => False_ind _ (H Hcur')) Hlg _ _ ltac:(lkX Hc Hcur')) end.
  - rewrite Hpcn. exact (resume_pmp ctxs' curp' qs' R' m mc h2 n HD' Hcur' HCI (proj1 HP') ltac:(lia)).
  - rewrite Hcur'. exact (RchX_RR py cp hv rp false q0n q1n HR Hn).
  - refine (QIX_c0 k curp' ctxs' qs' m py cp hv 0x1C10 (Nat.ltb 0 q0n) 0%nat q1n Hcur' _ _ _ _ _ _ _).
    + right. exists n, R0. exact (conj Hpcn (conj Hpn (conj HR0 (conj Hag0 Hsp0)))).
    + cold Hkeep HEo 1%nat 32%nat Hc1.
    + intros Hcp. exact (eq_trans (Hl 1%nat ltac:(lia) ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) (Hr1 Hcp))).
    + rewrite H32, HE32. try reflexivity.
    + intros _. exact H11'.
    + rewrite Hq0'. reflexivity.
    + rewrite Hq1'. exact Q8.
  }
Qed.

Lemma case_XRS k curp ctxs qs R m0 mc0 h0 t s' py cp hv q0n q1n :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 2%nat -> RchX 2%nat py cp hv 0x1C10 true q0n q1n ->
  QIfldX k curp ctxs qs m0 py cp hv 0x1C10 true q0n q1n ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> X2Fact (pr_cbase imgP) (pr_npn imgP) curp s' -> GoodXbaseT k (nxt (W2N curp, py, cp, hv, 0x1C10, true, q0n, q1n)) s'.
Proof.
  intros HD Hc HR HQ HTV Hlog HNW HX.
  pose proof (RchX_send py cp hv q0n q1n HR) as Hq1z. subst q1n.
  destruct (RchX_facts _ _ _ _ _ _ _ _ HR) as (_ & Hq0n & _ & Hcp3 & HP3 & _).
  destruct HQ as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  destruct (Q2 ltac:(lia)) as (Hc1 & Hr1). destruct (Q3 Hc) as (Hpc0 & Hr11'). pose proof (Hr11' eq_refl) as Hr11.
  pose proof (Q6 ltac:(lia)) as HPS0.
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  assert (Hne : Utility.reg_eqb (getReg (RiscvMachine.getRegs m0) 11) (ZToReg (-1)) = false)
    by (rewrite Hr11; apply msgw_ne_mod).
  destruct (V7 Hpc0) as (_ & Hf). destruct (Hf Hne) as (-> & H17 & H10 & H11).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 0%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_send_r E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
  destruct (agree_send_r ctxs' E qs' qs Hag Q8) as (Hq1' & Hq0' & Hl).
  destruct HPS0 as [(n & j & HPS & Hsite & Hpx) | (n & HPC)].
  {
  pose proof (PCtxW_same ctxs ctxs' n j Hsame HPS) as HP'.
  rewrite Hcur' in Hpc, Hregs.
  destruct (resume_prod ctxs ctxs' n j (RiscvMachine.getRegs m) (RiscvMachine.getPc m) Hsame HPS Hpc Hregs) as (Hpcn & Hok & Hrw).
  pose proof (PCtxW_range ctxs n j HPS) as (Hnr & _).
  subst s'.
  assert (Hn24 : (0x1C24 = 0x1C10 -> False)%Z) by (intro E0; lia).
  match goal with |- GoodXbaseT _ ?a0 _ => refine (mk_goodXT (a := a0) k curp' ctxs' qs' R' m mc h2 py cp hv 0x1C24 false q0n 1%nat HD' Hpm Hhi Hnp HCI _
            (fun H => False_ind _ (H Hcur')) Hlg _ _ ltac:(lkX Hc Hcur')) end.
  - rewrite Hpcn. exact (resume_pmp ctxs' curp' qs' R' m mc h2 n HD' Hcur' HCI (proj1 HP') ltac:(lia)).
  - rewrite Hcur'. exact (RchX_RS py cp hv q0n 0%nat HR).
  - refine (QIX_c0 k curp' ctxs' qs' m py cp hv 0x1C24 false q0n 1%nat Hcur' _ _ _ _ (fun E0 => False_ind _ (Hn24 E0)) _ _).
    + left. exists n, j. refine (conj Hpcn (conj Hok (conj Hrw (conj Hsite _)))). rewrite <- pidx_RS. exact Hpx.
    + cold Hkeep HEo 1%nat 32%nat Hc1.
    + intros Hcp. exact (eq_trans (Hl 1%nat ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) (Hr1 Hcp))).
    + rewrite H32, HE32. try reflexivity.
    + rewrite Hq0', Q7. exact (q0cont_RS k hv q0n).
    + rewrite Hq1'. cbv [q1w]. f_equal. refine (eq_trans E11 (eq_trans H11 (eq_trans Hr11 _))).
      cbv [rvreg]. rewrite Nat.add_0_r. reflexivity.
  }
  {
  assert (Hsp : getReg (RiscvMachine.getRegs m) 2 = ctxw ctxs' (W2N curp') 2) by (rewrite Hs' in HX; refine (x2fact_sp curp curp' ctxs' qs' R' m mc h2 HD' _ HX); rewrite Hc, Hcur'; reflexivity).
  pose proof (PrologCtx_same ctxs ctxs' n Hsame HPC) as HP'.
  rewrite Hcur' in Hpc, Hregs.
  destruct (resume_prol ctxs ctxs' n (RiscvMachine.getRegs m) (RiscvMachine.getPc m) Hsame HPC Hpc Hregs (eq_trans Hsp (f_equal (fun w => ctxw ctxs' w 2) Hcur'))) as (Hpcn & Hpn & R0 & HR0 & Hag0 & Hsp0).
  assert (Hnr : 0x2000 <= n < 0x3000) by (unfold ProlPc in Hpn; lia).
  subst s'.
  assert (Hn24 : (0x1C24 = 0x1C10 -> False)%Z) by (intro E0; lia).
  match goal with |- GoodXbaseT _ ?a0 _ => refine (mk_goodXT (a := a0) k curp' ctxs' qs' R' m mc h2 py cp hv 0x1C24 false q0n 1%nat HD' Hpm Hhi Hnp HCI _
            (fun H => False_ind _ (H Hcur')) Hlg _ _ ltac:(lkX Hc Hcur')) end.
  - rewrite Hpcn. exact (resume_pmp ctxs' curp' qs' R' m mc h2 n HD' Hcur' HCI (proj1 HP') ltac:(lia)).
  - rewrite Hcur'. exact (RchX_RS py cp hv q0n 0%nat HR).
  - refine (QIX_c0 k curp' ctxs' qs' m py cp hv 0x1C24 false q0n 1%nat Hcur' _ _ _ _ (fun E0 => False_ind _ (Hn24 E0)) _ _).
    + right. exists n, R0. exact (conj Hpcn (conj Hpn (conj HR0 (conj Hag0 Hsp0)))).
    + cold Hkeep HEo 1%nat 32%nat Hc1.
    + intros Hcp. exact (eq_trans (Hl 1%nat ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) (Hr1 Hcp))).
    + rewrite H32, HE32. try reflexivity.
    + rewrite Hq0', Q7. exact (q0cont_RS k hv q0n).
    + rewrite Hq1'. cbv [q1w]. f_equal. refine (eq_trans E11 (eq_trans H11 (eq_trans Hr11 _))).
      cbv [rvreg]. rewrite Nat.add_0_r. reflexivity.
  }
Qed.

Lemma cons_nextXT k curp ctxs qs R m0 mc0 h0 t s' a :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> (W2N curp <> 0)%nat -> AutoXT k curp ctxs qs m0 a -> RiscvMachine.getLog m0 = outlog k ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) ->
  NextWI imgP 0%nat curp ctxs qs t s' -> X2Fact (pr_cbase imgP) (pr_npn imgP) curp s' -> GoodXbaseT k (nxt a) s' \/ GoodXbaseT (S k) (nxt a) s'.
Proof.
  intros HD Hne HA Hlog HQt Hl HN HX.
  assert (Hnot3 : forall pc, pc <> pcZ 0x3068 -> Utility.reg_eqb pc (pcZ 0x3068) = false).
  { intros pc Hne'. cbv [Utility.reg_eqb MkMachineWidth.MachineWidth_XLEN].
    destruct (Zmod.eqb pc (pcZ 0x3068)) eqn:E; [|reflexivity].
    exfalso. apply Hne'. exact (proj1 (Zmod.eqb_eq _ _) E). }
  assert (Hl0 : forall pc0 : word, pc0 <> pcZ 0x3068 -> RiscvMachine.getPc m0 = pc0 -> logOf s' = outlog k).
  { intros pc0 Hne' Hpc. rewrite Hl, Hlog, Hpc. unfold phase_log. rewrite (Hnot3 _ Hne'). reflexivity. }
  destruct a as [ [ [ [ [ [ [t0 py] cp] hv] rp] rv] q0n] q1n]. destruct HA as (Ht0 & HR & HQ). subst t0.
  destruct (RchX_facts _ _ _ _ _ _ _ _ HR) as (Ht3 & Hq0n & Hq1n & Hcp3 & HP3 & Hhv & Hrvf & Hq0z).
  pose proof HQ as HQ0.
  destruct HQ0 as (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8).
  assert (Hcur3 : (W2N curp = 1%nat \/ W2N curp = 2%nat)%nat) by lia.
  destruct Hcur3 as [Hc | Hc].
  - rewrite Hc in HR.
    destruct (Z.eq_dec cp 0x3068) as [Hcp | Hcp].
    + subst cp.
      pose proof (case_XH k curp ctxs qs R m0 mc0 h0 t s' py hv rp rv q0n q1n HD Hc HR HQ Hlog HQt Hl HN) as Hg.
      destruct hv; cbn [b2n] in Hg.
      * right. replace (k + 1)%nat with (S k) in Hg by lia. exact Hg.
      * left. rewrite Nat.add_0_r in Hg. exact Hg.
    + destruct (Q1 Hc) as (Hpc0 & _).
      assert (Hnot : RiscvMachine.getPc m0 <> pcZ 0x3068).
      { rewrite Hpc0. apply pcZ_neq; destruct Hcp3 as [E | [E | E] ]; lia. }
      left. refine (case_XR k curp ctxs qs R m0 mc0 h0 t s' py cp hv rp rv q0n q1n HD Hc HR Hcp HQ HQt _ HN).
      refine (Hl0 _ _ eq_refl). exact Hnot.
  - rewrite Hc in HR.
    destruct (Q3 Hc) as (Hpc0 & _).
    assert (Hnot : RiscvMachine.getPc m0 <> pcZ 0x3068).
    { rewrite Hpc0. apply pcZ_neq; destruct HP3 as [E | [E | E] ]; lia. }
    destruct (Z.eq_dec rp 0x1C10) as [Hrp | Hrp]; [ destruct rv eqn:Hrv | ].
    + subst rp. left. refine (case_XRS k curp ctxs qs R m0 mc0 h0 t s' py cp hv q0n q1n HD Hc HR HQ HQt _ HN HX).
      refine (Hl0 _ _ eq_refl). exact Hnot.
    + left. refine (case_XRR k curp ctxs qs R m0 mc0 h0 t s' py cp hv rp false q0n q1n HD Hc HR (or_intror eq_refl) HQ HQt _ HN HX).
      refine (Hl0 _ _ eq_refl). exact Hnot.
    + left. refine (case_XRR k curp ctxs qs R m0 mc0 h0 t s' py cp hv rp rv q0n q1n HD Hc HR (or_introl Hrp) HQ HQt _ HN HX).
      refine (Hl0 _ _ eq_refl). exact Hnot.
Qed.

Lemma cons_nextX k curp ctxs qs R m0 mc0 h0 t s' :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> (W2N curp <> 0)%nat -> AutoXI k curp ctxs qs m0 -> RiscvMachine.getLog m0 = outlog k ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) ->
  NextWI imgP 0%nat curp ctxs qs t s' -> X2Fact (pr_cbase imgP) (pr_npn imgP) curp s' -> GoodXbase k s' \/ GoodXbase (S k) s'.
Proof.
  intros HD Hne (py & cp & hv & rp & rv & q0n & q1n & HR & HQ) Hlog HQt Hl HN HX.
  destruct (cons_nextXT k curp ctxs qs R m0 mc0 h0 t s' (W2N curp, py, cp, hv, rp, rv, q0n, q1n) HD Hne (conj eq_refl (conj HR HQ)) Hlog HQt Hl HN HX) as [H | H];
    [ left | right ]; exact (GoodXbaseT_GoodXbase _ _ _ H).
Qed.

Print Assumptions case_XR.
Print Assumptions case_XH.
Print Assumptions case_XRR.
Print Assumptions case_XRS.
Print Assumptions cons_nextXT.
Print Assumptions cons_nextX.
