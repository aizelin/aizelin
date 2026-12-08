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

(** * L'automate étendu [AutoQI] (producteur → file 0 → relais → file 1 → consommateur)

    Un état est un multiplet [(t, py, cp, hv, rp, rv, q0n, q1n)] : [t] = processus courant ; [py] = le prochain [ecall] du producteur
    est le [yield] (0x2094), sinon l'envoi (0x2074) ; [cp] = pc de reprise du consommateur (0x3000 au début, 0x3078 avant [recv],
    0x3068 après) ; [hv] = le consommateur tient un message à imprimer (r11 = [msgw]), sinon la sentinelle −1 ; [rp] = pc de reprise
    du relais (0x1C00 au début, 0x1C10 après [recv] : envoie, 0x1C24 après l'envoi : reçoit) ; [rv] = le relais tient un message réel
    dans a1 (au pc 0x1C10), sinon la sentinelle ; [q0n] = longueur de la file 0 (0 ou 1) ; [q1n] = file 1 (au plus un élément ;
    [true] = message réel, [false] = sentinelle).  Les messages réels en vol sont rangés dans l'ordre consommateur, file 1, relais,
    file 0 : l'indice du prochain message du producteur vaut [k + (hv + #réels de q1n + rv + q0n)].  [RL] est calculée par parcours
    (script [scripts/qi-rl-coq.py] : producteur interrompu à un pc quelconque = tour perdu ; l'état initial A en est exclu). *)

Definition TT := (nat * bool * Z * bool * Z * bool * nat * nat)%type.

Definition RL : list TT := [
  (0%nat, false, 0x3068, false, 0x1C10, false, 0%nat, 0%nat);
  (0%nat, false, 0x3068, false, 0x1C24, false, 0%nat, 1%nat);
  (0%nat, false, 0x3068, true, 0x1C10, false, 0%nat, 0%nat);
  (0%nat, false, 0x3068, true, 0x1C24, false, 0%nat, 1%nat);
  (0%nat, false, 0x3078, false, 0x1C10, false, 0%nat, 0%nat);
  (0%nat, false, 0x3078, false, 0x1C10, false, 0%nat, 1%nat);
  (0%nat, false, 0x3078, false, 0x1C24, false, 0%nat, 1%nat);
  (0%nat, true, 0x3068, false, 0x1C10, false, 0%nat, 0%nat);
  (0%nat, true, 0x3068, false, 0x1C10, true, 0%nat, 0%nat);
  (0%nat, true, 0x3068, false, 0x1C24, false, 0%nat, 1%nat);
  (0%nat, true, 0x3068, true, 0x1C10, false, 0%nat, 0%nat);
  (0%nat, true, 0x3068, true, 0x1C10, true, 0%nat, 0%nat);
  (0%nat, true, 0x3068, true, 0x1C24, false, 0%nat, 1%nat);
  (0%nat, true, 0x3078, false, 0x1C10, false, 0%nat, 0%nat);
  (0%nat, true, 0x3078, false, 0x1C10, false, 0%nat, 1%nat);
  (0%nat, true, 0x3078, false, 0x1C10, true, 0%nat, 0%nat);
  (0%nat, true, 0x3078, false, 0x1C10, true, 0%nat, 1%nat);
  (0%nat, true, 0x3078, false, 0x1C24, false, 0%nat, 1%nat);
  (1%nat, false, 0x3068, false, 0x1C10, false, 0%nat, 0%nat);
  (1%nat, false, 0x3068, false, 0x1C10, true, 0%nat, 0%nat);
  (1%nat, false, 0x3068, false, 0x1C24, false, 0%nat, 1%nat);
  (1%nat, false, 0x3068, true, 0x1C10, false, 0%nat, 0%nat);
  (1%nat, false, 0x3068, true, 0x1C10, true, 0%nat, 0%nat);
  (1%nat, false, 0x3068, true, 0x1C24, false, 0%nat, 1%nat);
  (1%nat, false, 0x3078, false, 0x1C10, false, 0%nat, 0%nat);
  (1%nat, false, 0x3078, false, 0x1C10, false, 0%nat, 1%nat);
  (1%nat, false, 0x3078, false, 0x1C10, true, 0%nat, 0%nat);
  (1%nat, false, 0x3078, false, 0x1C10, true, 0%nat, 1%nat);
  (1%nat, false, 0x3078, false, 0x1C24, false, 0%nat, 1%nat);
  (1%nat, true, 0x3000, false, 0x1C00, false, 1%nat, 0%nat);
  (1%nat, true, 0x3068, false, 0x1C10, false, 0%nat, 0%nat);
  (1%nat, true, 0x3068, false, 0x1C10, false, 1%nat, 0%nat);
  (1%nat, true, 0x3068, false, 0x1C10, true, 0%nat, 0%nat);
  (1%nat, true, 0x3068, false, 0x1C24, false, 0%nat, 1%nat);
  (1%nat, true, 0x3068, false, 0x1C24, false, 1%nat, 1%nat);
  (1%nat, true, 0x3068, true, 0x1C10, false, 0%nat, 0%nat);
  (1%nat, true, 0x3068, true, 0x1C10, false, 1%nat, 0%nat);
  (1%nat, true, 0x3068, true, 0x1C10, true, 0%nat, 0%nat);
  (1%nat, true, 0x3068, true, 0x1C24, false, 0%nat, 1%nat);
  (1%nat, true, 0x3068, true, 0x1C24, false, 1%nat, 1%nat);
  (1%nat, true, 0x3078, false, 0x1C10, false, 0%nat, 0%nat);
  (1%nat, true, 0x3078, false, 0x1C10, false, 0%nat, 1%nat);
  (1%nat, true, 0x3078, false, 0x1C10, false, 1%nat, 0%nat);
  (1%nat, true, 0x3078, false, 0x1C10, false, 1%nat, 1%nat);
  (1%nat, true, 0x3078, false, 0x1C10, true, 0%nat, 0%nat);
  (1%nat, true, 0x3078, false, 0x1C10, true, 0%nat, 1%nat);
  (1%nat, true, 0x3078, false, 0x1C24, false, 0%nat, 1%nat);
  (1%nat, true, 0x3078, false, 0x1C24, false, 1%nat, 1%nat);
  (2%nat, false, 0x3068, false, 0x1C10, false, 0%nat, 0%nat);
  (2%nat, false, 0x3068, false, 0x1C10, true, 0%nat, 0%nat);
  (2%nat, false, 0x3068, true, 0x1C10, false, 0%nat, 0%nat);
  (2%nat, false, 0x3068, true, 0x1C10, true, 0%nat, 0%nat);
  (2%nat, false, 0x3068, true, 0x1C24, false, 0%nat, 0%nat);
  (2%nat, false, 0x3078, false, 0x1C10, false, 0%nat, 0%nat);
  (2%nat, false, 0x3078, false, 0x1C10, true, 0%nat, 0%nat);
  (2%nat, false, 0x3078, false, 0x1C24, false, 0%nat, 1%nat);
  (2%nat, true, 0x3068, false, 0x1C00, false, 1%nat, 0%nat);
  (2%nat, true, 0x3068, false, 0x1C10, false, 0%nat, 0%nat);
  (2%nat, true, 0x3068, false, 0x1C10, false, 1%nat, 0%nat);
  (2%nat, true, 0x3068, false, 0x1C10, true, 0%nat, 0%nat);
  (2%nat, true, 0x3068, true, 0x1C10, false, 0%nat, 0%nat);
  (2%nat, true, 0x3068, true, 0x1C10, false, 1%nat, 0%nat);
  (2%nat, true, 0x3068, true, 0x1C10, true, 0%nat, 0%nat);
  (2%nat, true, 0x3068, true, 0x1C24, false, 0%nat, 0%nat);
  (2%nat, true, 0x3068, true, 0x1C24, false, 1%nat, 0%nat);
  (2%nat, true, 0x3078, false, 0x1C10, false, 0%nat, 0%nat);
  (2%nat, true, 0x3078, false, 0x1C10, false, 1%nat, 0%nat);
  (2%nat, true, 0x3078, false, 0x1C10, true, 0%nat, 0%nat);
  (2%nat, true, 0x3078, false, 0x1C24, false, 0%nat, 1%nat);
  (2%nat, true, 0x3078, false, 0x1C24, false, 1%nat, 1%nat) ].

Definition Rch (t : nat) (py : bool) (cp : Z) (hv : bool) (rp : Z) (rv : bool) (q0n : nat) (q1n : nat) : Prop :=
  In (t, py, cp, hv, rp, rv, q0n, q1n) RL.

(** Un tour sans interruption. *)
Definition nxt (a : TT) : TT :=
  match a with (t, py, cp, hv, rp, rv, q0n, q1n) =>
    match t with
    | O => (1%nat, negb py, cp, hv, rp, rv, (if py then q0n else 1%nat), q1n)
    | S O => if Z.eqb cp 0x3068 then (2%nat, py, 0x3078, false, rp, rv, q0n, q1n)
             else (2%nat, py, 0x3068, Nat.ltb 0 q1n, rp, rv, q0n, 0%nat)
    | _ => if Z.eqb rp 0x1C10 && rv then (0%nat, py, cp, hv, 0x1C24, false, q0n, 1%nat)
           else (0%nat, py, cp, hv, 0x1C10, Nat.ltb 0 q0n, 0%nat, q1n)
    end
  end.

Ltac rch := unfold Rch, RL; cbn [In]; repeat first [ (left; reflexivity) | reflexivity | right ].

Lemma RL_closed a : In a RL -> In (nxt a) RL.
Proof.
  unfold RL. cbn [In]. intro H.
  repeat (destruct H as [<- | H]; [ vm_compute; repeat first [ (left; reflexivity) | reflexivity | right ] | ]).
  contradiction.
Qed.

Lemma Rch_P py cp hv rp rv q0n q1n : Rch 0%nat py cp hv rp rv q0n q1n ->
  Rch 1%nat (negb py) cp hv rp rv (if py then q0n else 1%nat) q1n.
Proof. intros H. exact (RL_closed _ H). Qed.

(** Consommateur � 0x3000 ou 0x3078 : [recv] sur la file 1. *)
Lemma Rch_CR py cp hv rp rv q0n q1n : Rch 1%nat py cp hv rp rv q0n q1n -> cp <> 0x3068 ->
  Rch 2%nat py 0x3068 (Nat.ltb 0 q1n) rp rv q0n 0%nat.
Proof.
  intros H Hn. pose proof (RL_closed _ H) as H'. cbn [nxt] in H'.
  assert (E : Z.eqb cp 0x3068 = false) by (apply Z.eqb_neq; exact Hn). rewrite E in H'. exact H'.
Qed.

(** Consommateur � 0x3068 : imprime puis c�de. *)
Lemma Rch_CH py hv rp rv q0n q1n : Rch 1%nat py 0x3068 hv rp rv q0n q1n -> Rch 2%nat py 0x3078 false rp rv q0n q1n.
Proof. intros H. exact (RL_closed _ H). Qed.

(** Relais � 0x1C00, 0x1C24, ou 0x1C10 sans message (sentinelle) : [recv] sur la file 0. *)
Lemma Rch_RR py cp hv rp rv q0n q1n : Rch 2%nat py cp hv rp rv q0n q1n -> (rp <> 0x1C10 \/ rv = false) ->
  Rch 0%nat py cp hv 0x1C10 (Nat.ltb 0 q0n) 0%nat q1n.
Proof.
  intros H Hn. pose proof (RL_closed _ H) as H'. cbn [nxt] in H'.
  assert (E : Z.eqb rp 0x1C10 && rv = false).
  { destruct Hn as [Hn | ->]; [rewrite (proj2 (Z.eqb_neq _ _) Hn); reflexivity | apply Bool.andb_false_r]. }
  rewrite E in H'. exact H'.
Qed.

(** Relais � 0x1C10 avec un message : envoie sur la file 1. *)
Lemma Rch_RS py cp hv q0n q1n : Rch 2%nat py cp hv 0x1C10 true q0n q1n -> Rch 0%nat py cp hv 0x1C24 false q0n 1%nat.
Proof. intros H. exact (RL_closed _ H). Qed.

(** Faits purs, contrôlés par calcul sur [RL]. *)
Definition factb (a : TT) : bool :=
  match a with (t, py, cp, hv, rp, rv, q0n, q1n) =>
    Nat.ltb t 3 && (Nat.eqb q0n 0 || Nat.eqb q0n 1) && (Nat.leb q1n 1) &&
    (Z.eqb cp 0x3000 || Z.eqb cp 0x3068 || Z.eqb cp 0x3078) &&
    (Z.eqb rp 0x1C00 || Z.eqb rp 0x1C10 || Z.eqb rp 0x1C24) &&
    (Z.eqb cp 0x3068 || negb hv) && (Z.eqb rp 0x1C10 || negb rv) &&
    (negb (Nat.eqb t 0) || py || Nat.eqb q0n 0)
  end.

Lemma RL_facts : forallb factb RL = true.
Proof. vm_compute. reflexivity. Qed.

Lemma Rch_facts t py cp hv rp rv q0n q1n : Rch t py cp hv rp rv q0n q1n ->
  (t < 3)%nat /\ (q0n = 0%nat \/ q0n = 1%nat) /\ (q1n <= 1)%nat /\
  (cp = 0x3000 \/ cp = 0x3068 \/ cp = 0x3078) /\ (rp = 0x1C00 \/ rp = 0x1C10 \/ rp = 0x1C24) /\
  (cp <> 0x3068 -> hv = false) /\ (rp <> 0x1C10 -> rv = false) /\ (t = 0%nat -> py = false -> q0n = 0%nat).
Proof.
  intros H. pose proof (proj1 (forallb_forall _ _) RL_facts _ H) as F. unfold factb in F.
  rewrite !Bool.andb_true_iff, !Bool.orb_true_iff in F.
  destruct F as ((((((( F1 & F2) & F3) & F4) & F5) & F6) & F7) & F8).
  rewrite ?Nat.ltb_lt, ?Nat.leb_le, ?Nat.eqb_eq, ?Z.eqb_eq in *.
  refine (conj F1 (conj F2 (conj F3 (conj _ (conj _ (conj _ (conj _ _))))))).
  - destruct F4 as [ [E | E] | E]; [left | right; left | right; right]; exact E.
  - destruct F5 as [ [E | E] | E]; [left | right; left | right; right]; exact E.
  - intros Hn. destruct F6 as [E | E]; [exfalso; exact (Hn E) | destruct hv; [discriminate E | reflexivity] ].
  - intros Hn. destruct F7 as [E | E]; [exfalso; exact (Hn E) | destruct rv; [discriminate E | reflexivity] ].
  - intros Ht Hn. destruct py; [discriminate Hn | ]. destruct F8 as [ [E | E] | E]; [rewrite Ht in E; discriminate E | discriminate E | exact E].
Qed.

Definition b2n (b : bool) : nat := if b then 1%nat else 0%nat.
Definition hvreg (k : nat) (hv : bool) : word := if hv then msgw (ic k) else ZToReg (-1).
Definition rvreg (k : nat) (hv : bool) (q1n : nat) (rv : bool) : word :=
  if rv then msgw (ic (k + (b2n hv + q1n))) else ZToReg (-1).
Definition siteI (py : bool) : Z := if py then 0x2094 else 0x2074.
Definition pidx (k : nat) (hv : bool) (q1n : nat) (rv : bool) (q0n : nat) : nat := k + (b2n hv + q1n + b2n rv + q0n).

Definition q1w (k : nat) (hv : bool) (q1n : nat) : list word :=
  match q1n with O => [] | S _ => [msgw (ic (k + b2n hv))] end.
Definition q0cont (k : nat) (hv : bool) (q1n : nat) (rv : bool) (q0n : nat) : list word :=
  match q0n with O => [] | S _ => [msgw (ic (k + (b2n hv + q1n + b2n rv)))] end.

Definition QIfld (k : nat) (curp : word) (ctxs : list word) (qs : list (list word * list word))
  (m0 : RiscvMachine.RiscvMachine) (py : bool) (cp : Z) (hv : bool) (rp : Z) (rv : bool) (q0n : nat) (q1n : nat) : Prop :=
  (W2N curp = 1%nat -> RiscvMachine.getPc m0 = pcZ cp /\ (cp = 0x3068 -> getReg (RiscvMachine.getRegs m0) 11 = hvreg k hv)) /\
  (W2N curp <> 1%nat -> ctxw ctxs 1 32 = pcZ cp /\ (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg k hv)) /\
  (W2N curp = 2%nat -> RiscvMachine.getPc m0 = pcZ rp /\ (rp = 0x1C10 -> getReg (RiscvMachine.getRegs m0) 11 = rvreg k hv q1n rv)) /\
  (W2N curp <> 2%nat -> ctxw ctxs 2 32 = pcZ rp /\ (rp = 0x1C10 -> ctxw ctxs 2 11 = rvreg k hv q1n rv)) /\
  (W2N curp = 0%nat -> exists n j, RiscvMachine.getPc m0 = pcZ n /\ ProdPcOK n (getReg (RiscvMachine.getRegs m0) 8) j /\
       ProdRegsW n (RiscvMachine.getRegs m0) j /\ psite n = siteI py /\ px8 n j = ic (pidx k hv q1n rv q0n)) /\
  (W2N curp <> 0%nat -> exists n j, PCtxW ctxs n j /\ psite n = siteI py /\ px8 n j = ic (pidx k hv q1n rv q0n)) /\
  q0of qs = q0cont k hv q1n rv q0n /\ q1of qs = q1w k hv q1n.

Definition AutoQI (k : nat) (curp : word) (ctxs : list word) (qs : list (list word * list word))
  (m0 : RiscvMachine.RiscvMachine) : Prop :=
  exists py cp hv rp rv q0n q1n, Rch (W2N curp) py cp hv rp rv q0n q1n /\ QIfld k curp ctxs qs m0 py cp hv rp rv q0n q1n.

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

Lemma mk_goodI k' curp' ctxs' qs' R' m mc h2 py cp hv rp rv q0n q1n :
  Dyn imgP curp' ctxs' qs' R' m mc h2 -> PmpAny h2 -> UHi (RiscvMachine.getMem m) ->
  RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) ->
  CtxAllI (pr_npn imgP) 0%nat ctxs' -> PmpPc (RiscvMachine.getPc m) h2 ->
  (W2N curp' <> 0%nat -> USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8)) ->
  RiscvMachine.getLog m = outlog k' -> Rch (W2N curp') py cp hv rp rv q0n q1n -> QIfld k' curp' ctxs' qs' m py cp hv rp rv q0n q1n ->
  GoodOQIbase k' (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User).
Proof.
  intros H1 H2 H3 H4 H5 H6 H7 H8 H9 H10. exists curp', ctxs', qs', R', m, mc, h2.
  refine (conj eq_refl (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 _))))))))).
  exists py, cp, hv, rp, rv, q0n, q1n. exact (conj H9 H10).
Qed.

(** * Assemblage de [QIfld] selon le processus courant *)

Lemma QI_c1 k curp ctxs qs m0 py cp hv rp rv q0n q1n :
  W2N curp = 1%nat -> RiscvMachine.getPc m0 = pcZ cp ->
  (cp = 0x3068 -> getReg (RiscvMachine.getRegs m0) 11 = hvreg k hv) ->
  ctxw ctxs 2 32 = pcZ rp -> (rp = 0x1C10 -> ctxw ctxs 2 11 = rvreg k hv q1n rv) ->
  (exists n j, PCtxW ctxs n j /\ psite n = siteI py /\ px8 n j = ic (pidx k hv q1n rv q0n)) ->
  q0of qs = q0cont k hv q1n rv q0n -> q1of qs = q1w k hv q1n -> QIfld k curp ctxs qs m0 py cp hv rp rv q0n q1n.
Proof.
  intros Hc Hpc Hr Hc2 Hr2 HP Hq0 Hq1. unfold QIfld.
  refine (conj (fun _ => conj Hpc Hr) (conj (fun H => False_ind _ (H Hc)) (conj (fun E => _) (conj (fun _ => conj Hc2 Hr2)
    (conj (fun E => _) (conj (fun _ => HP) (conj Hq0 Hq1))))))); exfalso; lia.
Qed.

Lemma QI_c2 k curp ctxs qs m0 py cp hv rp rv q0n q1n :
  W2N curp = 2%nat -> RiscvMachine.getPc m0 = pcZ rp -> (rp = 0x1C10 -> getReg (RiscvMachine.getRegs m0) 11 = rvreg k hv q1n rv) ->
  ctxw ctxs 1 32 = pcZ cp -> (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg k hv) ->
  (exists n j, PCtxW ctxs n j /\ psite n = siteI py /\ px8 n j = ic (pidx k hv q1n rv q0n)) ->
  q0of qs = q0cont k hv q1n rv q0n -> q1of qs = q1w k hv q1n -> QIfld k curp ctxs qs m0 py cp hv rp rv q0n q1n.
Proof.
  intros Hc Hpc Hr2 Hc1 Hr HP Hq0 Hq1. unfold QIfld.
  refine (conj (fun E => _) (conj (fun _ => conj Hc1 Hr) (conj (fun _ => conj Hpc Hr2) (conj (fun H => False_ind _ (H Hc))
    (conj (fun E => _) (conj (fun _ => HP) (conj Hq0 Hq1))))))); exfalso; lia.
Qed.

Lemma QI_c0 k curp ctxs qs m0 py cp hv rp rv q0n q1n :
  W2N curp = 0%nat ->
  (exists n j, RiscvMachine.getPc m0 = pcZ n /\ ProdPcOK n (getReg (RiscvMachine.getRegs m0) 8) j /\
       ProdRegsW n (RiscvMachine.getRegs m0) j /\ psite n = siteI py /\ px8 n j = ic (pidx k hv q1n rv q0n)) ->
  ctxw ctxs 1 32 = pcZ cp -> (cp = 0x3068 -> ctxw ctxs 1 11 = hvreg k hv) ->
  ctxw ctxs 2 32 = pcZ rp -> (rp = 0x1C10 -> ctxw ctxs 2 11 = rvreg k hv q1n rv) ->
  q0of qs = q0cont k hv q1n rv q0n -> q1of qs = q1w k hv q1n -> QIfld k curp ctxs qs m0 py cp hv rp rv q0n q1n.
Proof.
  intros Hc HR Hc1 Hr Hc2 Hr2 Hq0 Hq1. unfold QIfld.
  refine (conj (fun E => _) (conj (fun _ => conj Hc1 Hr) (conj (fun E => _) (conj (fun _ => conj Hc2 Hr2)
    (conj (fun _ => HR) (conj (fun H => False_ind _ (H Hc)) (conj Hq0 Hq1))))))); exfalso; lia.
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

Lemma ic_cong (a b : nat) : a = b -> ic a = ic b.
Proof. intros ->. reflexivity. Qed.

Lemma msgw_ic_cong (a b : nat) : a = b -> msgw (ic a) = msgw (ic b).
Proof. intros ->. reflexivity. Qed.

Ltac qsimp := cbv beta iota delta [hvreg rvreg b2n q0cont q1w pidx]; rewrite ?Nat.add_0_r.
Ltac eqr H := qsimp;
  first [ exact H | (rewrite H; solve [ reflexivity | (apply msgw_ic_cong; lia) ]) | rewrite H ].
Ltac eqq H := qsimp;
  first [ (rewrite H; solve [ reflexivity | (f_equal; apply msgw_ic_cong; lia) ]) | rewrite H ].
Ltac eqp := cbv beta iota delta [pidx b2n]; lia.

(** * Passage depuis [AutoQW] (hors de l'état A) *)
Lemma AutoQW_QI k curp ctxs qs m0 : AutoQW k curp ctxs qs m0 ->
  (W2N curp = 0%nat /\ RiscvMachine.getPc m0 = pcZ 0x2000 /\ k = 0%nat /\ q0of qs = [] /\ q1of qs = [] /\
   ctxw ctxs 1 32 = pcZ 0x3000 /\ ctxw ctxs 2 32 = pcZ 0x1C00) \/ AutoQI k curp ctxs qs m0.
Proof.
  intros [H | H].
  - unfold AutoQW0 in H. cbv zeta in H.
    destruct H as [H | [H | [H | [H | [H | [H | [H | H] ] ] ] ] ] ].
    + left. exact H.
    + (* B *) right. destruct H as (Hc & Hpc & Hk & Hq0 & Hq1 & HPS & Hc2). subst k.
      exists true, 0x3000, false, 0x1C00, false, 1%nat, 0%nat. rewrite Hc. split; [rch|].
      refine (QI_c1 0%nat curp ctxs qs m0 true 0x3000 false 0x1C00 false 1%nat 0%nat Hc Hpc (fun E => ltac:(exfalso; lia)) Hc2
                (fun E => ltac:(exfalso; lia)) _ _ _).
      * refine (SA_fld ctxs _ 0%nat _ HPS eq_refl _). eqp.
      * eqq Hq0.
      * eqq Hq1.
    + (* GB *) right. destruct H as (Hc & Hpc & Hk & Hq0 & Hq1 & HPS & Hc1 & Hc11). subst k.
      exists true, 0x3068, false, 0x1C00, false, 1%nat, 0%nat. rewrite Hc. split; [rch|].
      refine (QI_c2 0%nat curp ctxs qs m0 true 0x3068 false 0x1C00 false 1%nat 0%nat Hc Hpc (fun E => ltac:(exfalso; lia)) Hc1
                (fun _ => ltac:(eqr Hc11)) _ _ _).
      * refine (SA_fld ctxs _ 0%nat _ HPS eq_refl _). eqp.
      * eqq Hq0.
      * eqq Hq1.
    + (* T5 *) right. destruct H as (Hc & Hpc & Hk & Hr11 & Hq0 & Hq1 & HPS & Hc2 & Hc211). subst k.
      exists false, 0x3068, false, 0x1C10, true, 0%nat, 0%nat. rewrite Hc. split; [rch|].
      refine (QI_c1 0%nat curp ctxs qs m0 false 0x3068 false 0x1C10 true 0%nat 0%nat Hc Hpc (fun _ => ltac:(eqr Hr11)) Hc2
                (fun _ => ltac:(eqr Hc211)) _ _ _).
      * refine (SB_fld ctxs _ 1%nat _ HPS _ _); [reflexivity | eqp].
      * eqq Hq0.
      * eqq Hq1.
    + (* S6 *) right. destruct H as (Hc & Hpc & Hr11 & Hq0 & Hq1 & HPS & Hc1).
      exists false, 0x3078, false, 0x1C10, true, 0%nat, 0%nat. rewrite Hc. split; [rch|].
      refine (QI_c2 k curp ctxs qs m0 false 0x3078 false 0x1C10 true 0%nat 0%nat Hc Hpc (fun _ => ltac:(eqr Hr11)) Hc1
                (fun E => ltac:(exfalso; lia)) _ _ _).
      * refine (SB_fld ctxs _ (S k) _ HPS eq_refl _). eqp.
      * eqq Hq0.
      * eqq Hq1.
    + (* S2 *) right. destruct H as (Hc & Hpc & Hq0 & Hq1 & HPS & Hc2).
      exists true, 0x3078, false, 0x1C24, false, 1%nat, 1%nat. rewrite Hc. split; [rch|].
      refine (QI_c1 k curp ctxs qs m0 true 0x3078 false 0x1C24 false 1%nat 1%nat Hc Hpc (fun E => ltac:(exfalso; lia)) Hc2
                (fun E => ltac:(exfalso; lia)) _ _ _).
      * refine (SA_fld ctxs _ (S k) _ HPS eq_refl _). eqp.
      * eqq Hq0.
      * eqq Hq1.
    + (* S3 *) right. destruct H as (Hc & Hpc & Hq0 & Hq1 & HPS & Hc1 & Hc11).
      exists true, 0x3068, true, 0x1C24, false, 1%nat, 0%nat. rewrite Hc. split; [rch|].
      refine (QI_c2 k curp ctxs qs m0 true 0x3068 true 0x1C24 false 1%nat 0%nat Hc Hpc (fun E => ltac:(exfalso; lia)) Hc1
                (fun _ => ltac:(eqr Hc11)) _ _ _).
      * refine (SA_fld ctxs _ (S k) _ HPS eq_refl _). eqp.
      * eqq Hq0.
      * eqq Hq1.
    + (* S5 *) right. destruct H as (Hc & Hpc & Hr11 & Hq0 & Hq1 & HPS & Hc2 & Hc211).
      exists false, 0x3068, true, 0x1C10, true, 0%nat, 0%nat. rewrite Hc. split; [rch|].
      refine (QI_c1 k curp ctxs qs m0 false 0x3068 true 0x1C10 true 0%nat 0%nat Hc Hpc (fun _ => ltac:(eqr Hr11)) Hc2
                (fun _ => ltac:(eqr Hc211)) _ _ _).
      * refine (SB_fld ctxs _ (S (S k)) _ HPS eq_refl _). eqp.
      * eqq Hq0.
      * eqq Hq1.
  - right. destruct H as (n & j & Hpc & HOK & HRW & Hc & Hq0 & Hcase).
    destruct Hcase as [ (Hps & Hj & Hq1 & Hc1 & Hc11 & Hc2 & Hc211) | [ (Hps & Hpx & Hq1 & Hc1 & Hc2) | (Hps & Hk & Hj & Hq1 & Hc1 & Hc11 & Hc2 & Hc211) ] ].
    + (* S1/S4 yield *) exists true, 0x3068, true, 0x1C10, true, 0%nat, 0%nat. rewrite Hc. split; [rch|].
      refine (QI_c0 k curp ctxs qs m0 true 0x3068 true 0x1C10 true 0%nat 0%nat Hc _ Hc1 (fun _ => ltac:(eqr Hc11)) Hc2
                (fun _ => ltac:(eqr Hc211)) _ _).
      * exists n, j. refine (conj Hpc (conj HOK (conj HRW (conj Hps _)))).
        refine (eq_trans (px8_of_psite n j Hps) (eq_trans (f_equal nextz Hj) (eq_trans (nextz_mod (S k)) (ic_cong _ _ _)))). eqp.
      * eqq Hq0.
      * eqq Hq1.
    + (* S1/S4 send *) exists false, 0x3078, false, 0x1C24, false, 0%nat, 1%nat. rewrite Hc. split; [rch|].
      refine (QI_c0 k curp ctxs qs m0 false 0x3078 false 0x1C24 false 0%nat 1%nat Hc _ Hc1 (fun E => ltac:(exfalso; lia)) Hc2
                (fun E => ltac:(exfalso; lia)) _ _).
      * exists n, j. refine (conj Hpc (conj HOK (conj HRW (conj Hps _)))).
        refine (eq_trans Hpx (ic_cong _ _ _)). eqp.
      * eqq Hq0.
      * eqq Hq1.
    + (* T4 *) subst k. exists true, 0x3068, false, 0x1C10, true, 0%nat, 0%nat. rewrite Hc. split; [rch|].
      refine (QI_c0 0%nat curp ctxs qs m0 true 0x3068 false 0x1C10 true 0%nat 0%nat Hc _ Hc1 (fun _ => ltac:(eqr Hc11)) Hc2
                (fun _ => ltac:(eqr Hc211)) _ _).
      * exists n, j. refine (conj Hpc (conj HOK (conj HRW (conj Hps _)))).
        refine (eq_trans (px8_of_psite n j Hps) (eq_trans (f_equal nextz Hj) (eq_trans (nextz_mod 0%nat) (ic_cong _ _ _)))). eqp.
      * eqq Hq0.
      * eqq Hq1.
Qed.

Definition AstateW (k : nat) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    RiscvMachine.getLog m0 = outlog k /\
    (W2N curp = 0%nat /\ RiscvMachine.getPc m0 = pcZ 0x2000 /\ k = 0%nat /\ q0of qs = [] /\ q1of qs = [] /\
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
