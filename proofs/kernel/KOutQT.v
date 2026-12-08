(** * [goodOQW_step] : le pas de l'automate du journal avec producteur sauvé à un pc de boucle quelconque (c2, point (4), étape (b1')). *)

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
Require Import KOutQS.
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

(** * Briques *)

Lemma pcZ_inj a b : 0 <= a < 2 ^ 32 -> 0 <= b < 2 ^ 32 -> pcZ a = pcZ b -> a = b.
Proof.
  intros Ha Hb E. apply (f_equal Zmod.unsigned) in E. unfold pcZ in E.
  rewrite !unsigned_ZToReg32 in E by assumption. exact E.
Qed.

Ltac pcne H := exfalso; apply pcZ_inj in H; [lia | lia | lia].

(** Contre-scénario 1 : [ra] du producteur sauvé, tiré de [CtxAll] (point sain en 0x2098 ou 0x2078). *)
Lemma ust_2098 (r1 r8 : word) : USt3 (pcZ 0x2098) r1 r8 -> r1 = pcZ 0x206c.
Proof.
  unfold USt3.
  intros [H | [ (H & _) | [ (H & H1 & _) | [H | [ (H & _) | [ (H & _) | [H | [H | H] ] ] ] ] ] ] ].
  all: try (pcne H).
  exact H1.
Qed.

Lemma ust_2078 (r1 r8 : word) : USt3 (pcZ 0x2078) r1 r8 -> r1 = pcZ 0x2048.
Proof.
  unfold USt3.
  intros [H | [ (H & H1 & _) | [ (H & _) | [H | [ (H & _) | [ (H & _) | [H | [H | H] ] ] ] ] ] ] ].
  all: try (pcne H).
  exact H1.
Qed.

Lemma prodregsw_2098 (r : regsT) i : getReg r 1 = pcZ 0x206c -> ProdRegsW 0x2098 r i.
Proof.
  intros H. unfold ProdRegsW, ProdRegs, SendPc. repeat split; intros; first [exact H | (exfalso; lia)].
Qed.

Lemma pok_2098 x8 i : 0 <= i <= 19 -> x8 = ZToReg (nextz i) -> ProdPcOK 0x2098 x8 i.
Proof. intros Hi H8. refine (conj Hi (or_intror (or_intror (or_introl (conj _ H8))))). lia. Qed.

Lemma psite_2098 : psite 0x2098 = 0x2074. Proof. reflexivity. Qed.
Lemma psite_2078 : psite 0x2078 = 0x2094. Proof. reflexivity. Qed.
Lemma px8_2098 i : px8 0x2098 i = nextz i. Proof. reflexivity. Qed.

Lemma ic_rng k : 0 <= ic k <= 19.
Proof. pose proof (Nat.mod_upper_bound k 20 ltac:(lia)). lia. Qed.

Lemma In_sr1 : In 1 save_regs. Proof. vm_compute. repeat (try (left; reflexivity); right). Qed.

Lemma save_ne32 x : In x save_regs -> (Z.to_nat x <> 32)%nat.
Proof.
  intros H. vm_compute in H.
  repeat (destruct H as [<- | H]; [first [lia | (vm_compute; lia)] | ]).
  contradiction.
Qed.

Lemma pctxw_saved n' j' ctxs' (r : regsT) :
  ctxw ctxs' 0 32 = pcZ n' ->
  (forall x, In x save_regs -> ctxw ctxs' 0 (Z.to_nat x) = getReg r x) ->
  ProdPcOK n' (getReg r 8) j' -> ProdRegsW n' r j' -> PCtxW ctxs' n' j'.
Proof.
  intros H32 Hs Hok Hrw. exact (conj H32 (ex_intro _ r (conj (fun x Hx => eq_sym (Hs x Hx)) (conj Hok Hrw)))).
Qed.

(** Les registres sauvés du processus 0 sont ceux de la trap (tous les slots, sauf pc, sont conservés par le noyau ; a1 par [agree_*]). *)
Lemma saved_slot0 (E ctxs' : list word) (r : regsT) :
  (forall q i, (q < 3)%nat -> (i < 36)%nat -> i <> 11%nat -> (q <> 0%nat \/ i <> 32%nat) -> ctxw ctxs' q i = ctxw E q i) ->
  ctxw ctxs' 0 11 = ctxw E 0 11 ->
  (forall x, In x save_regs -> ctxw E 0 (Z.to_nat x) = getReg r x) ->
  forall x, In x save_regs -> ctxw ctxs' 0 (Z.to_nat x) = getReg r x.
Proof.
  intros Hkeep H11 HEs x Hx. rewrite <- (HEs x Hx).
  destruct (Nat.eq_dec (Z.to_nat x) 11) as [E11 | N11].
  - rewrite E11. exact H11.
  - exact (Hkeep 0%nat (Z.to_nat x) ltac:(lia) (save_lt x Hx) N11 (or_intror (save_ne32 x Hx))).
Qed.

(** * Les états de base *)

Definition AutoQWn (k : nat) (curp : word) (ctxs : list word) (qs : list (list word * list word))
  (m0 : RiscvMachine.RiscvMachine) : Prop :=
  (W2N curp = 1%nat /\ RiscvMachine.getPc m0 = pcZ 0x3000 /\ k = 0%nat /\ q0of qs = [msgw 0] /\ q1of qs = [] /\
   PSavedAfterW ctxs 0 /\ ctxw ctxs 2 32 = pcZ 0x1C00) \/
  (W2N curp = 2%nat /\ RiscvMachine.getPc m0 = pcZ 0x1C00 /\ k = 0%nat /\ q0of qs = [msgw 0] /\ q1of qs = [] /\
   PSavedAfterW ctxs 0 /\ ctxw ctxs 1 32 = pcZ 0x3068 /\ ctxw ctxs 1 11 = ZToReg (-1)) \/
  (W2N curp = 1%nat /\ RiscvMachine.getPc m0 = pcZ 0x3068 /\ k = 0%nat /\ getReg (RiscvMachine.getRegs m0) 11 = ZToReg (-1) /\
   q0of qs = [] /\ q1of qs = [] /\ PSavedBeforeW ctxs (ic (S k)) /\ ctxw ctxs 2 32 = pcZ 0x1C10 /\ ctxw ctxs 2 11 = msgw (ic k)) \/
  (W2N curp = 2%nat /\ RiscvMachine.getPc m0 = pcZ 0x1C10 /\ getReg (RiscvMachine.getRegs m0) 11 = msgw (ic k) /\
   q0of qs = [] /\ q1of qs = [] /\ PSavedBeforeW ctxs (ic (S k)) /\ ctxw ctxs 1 32 = pcZ 0x3078) \/
  (W2N curp = 1%nat /\ RiscvMachine.getPc m0 = pcZ 0x3078 /\ q0of qs = [msgw (ic (S k))] /\ q1of qs = [msgw (ic k)] /\
   PSavedAfterW ctxs (ic (S k)) /\ ctxw ctxs 2 32 = pcZ 0x1C24) \/
  (W2N curp = 2%nat /\ RiscvMachine.getPc m0 = pcZ 0x1C24 /\ q0of qs = [msgw (ic (S k))] /\ q1of qs = [] /\
   PSavedAfterW ctxs (ic (S k)) /\ ctxw ctxs 1 32 = pcZ 0x3068 /\ ctxw ctxs 1 11 = msgw (ic k)) \/
  (W2N curp = 1%nat /\ RiscvMachine.getPc m0 = pcZ 0x3068 /\ getReg (RiscvMachine.getRegs m0) 11 = msgw (ic k) /\
   q0of qs = [] /\ q1of qs = [] /\ PSavedBeforeW ctxs (ic (S (S k))) /\ ctxw ctxs 2 32 = pcZ 0x1C10 /\
   ctxw ctxs 2 11 = msgw (ic (S k))) \/
  AutoPCW k curp ctxs qs m0.

Lemma AutoQWn_AutoQW k curp ctxs qs m0 : AutoQWn k curp ctxs qs m0 -> AutoQW k curp ctxs qs m0.
Proof.
  intros H. unfold AutoQW, AutoQW0. cbv zeta.
  destruct H as [H | [H | [H | [H | [H | [H | [H | H] ] ] ] ] ] ].
  - left; right; left. exact H.
  - left; right; right; left. exact H.
  - left; right; right; right; left. exact H.
  - left; right; right; right; right; left. exact H.
  - left; right; right; right; right; right; left. exact H.
  - left; right; right; right; right; right; right; left. exact H.
  - left; right; right; right; right; right; right; right. exact H.
  - right. exact H.
Qed.

(** [GoodOQWbase k s] : l'état utilisateur [s] a l'automate [AutoQW] hors de l'état A, avec les faits de l'état que demande
    le pas (PMP, mémoire haute, [NextPc], [CtxAllI] au producteur interrompu, [PmpPc], point sain du processus courant s'il
    n'est pas le producteur). *)
Definition GoodOQWbase (k : nat) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
    RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
    CtxAllI (pr_npn imgP) 0%nat ctxs /\ PmpPc (RiscvMachine.getPc m0) h0 /\
    (W2N curp <> 0%nat -> USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8)) /\
    RiscvMachine.getLog m0 = outlog k /\ AutoQWn k curp ctxs qs m0.

Lemma GoodOQWbase_QInfoW k s : GoodOQWbase k s -> QInfoW k s.
Proof.
  intros (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & _ & _ & _ & _ & _ & _ & Hl & HA).
  exists curp, ctxs, qs, R, m0, mc0, h0. exact (conj Hs (conj HD (conj Hl (AutoQWn_AutoQW _ _ _ _ _ HA)))).
Qed.

Lemma mk_good k' curp' ctxs' qs' R' m mc h2 :
  Dyn imgP curp' ctxs' qs' R' m mc h2 -> PmpAny h2 -> UHi (RiscvMachine.getMem m) ->
  RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) ->
  CtxAllI (pr_npn imgP) 0%nat ctxs' -> PmpPc (RiscvMachine.getPc m) h2 ->
  (W2N curp' <> 0%nat -> USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8)) ->
  RiscvMachine.getLog m = outlog k' -> AutoQWn k' curp' ctxs' qs' m ->
  GoodOQWbase k' (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User).
Proof.
  intros H1 H2 H3 H4 H5 H6 H7 H8 H9. exists curp', ctxs', qs', R', m, mc, h2.
  exact (conj eq_refl (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 H9))))))))).
Qed.

(** * Le résumé du noyau : [nextw_digestW] sur [NextWI] *)
Lemma nextwi_digestW (W : Z -> regsT -> Prop) curp ctxs qs R m0 mc0 h0 t s' :
  Dyn imgP curp ctxs qs R m0 mc0 h0 ->
  (exists mu mcu pcE, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ pcE /\ W pcE (RiscvMachine.getRegs mu)) ->
  NextWI imgP 0%nat curp ctxs qs t s' ->
  exists r pcE E curp' ctxs' qs' R' m mc h2,
    W pcE r /\
    (forall x, In x save_regs -> ctxw E (W2N curp) (Z.to_nat x) = getReg r x) /\
    ctxw E (W2N curp) 32 = ZToReg (Z.land (Zmod.unsigned (pcZ pcE)) (-4)) /\
    (forall q i, q <> W2N curp -> (i < 36)%nat -> ctxw E q i = ctxw ctxs q i) /\
    (s' = mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User /\ Dyn imgP curp' ctxs' qs' R' m mc h2 /\
     PmpAny h2 /\ UHi (RiscvMachine.getMem m) /\
     RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) /\
     (W2N curp' <> 0%nat -> USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8)) /\
     CtxAllI (pr_npn imgP) 0%nat ctxs' /\ (W2N curp = 0%nat -> CtxAll (pr_npn imgP) ctxs') /\
     (W2N curp' <> 0%nat -> PmpPc (RiscvMachine.getPc m) h2) /\
     (W2N curp <> 0%nat -> forall k, (k < 36)%nat -> nth (36 * 0 + k) ctxs' (bits.of_Z 32 0) = nth (36 * 0 + k) ctxs (bits.of_Z 32 0))) /\
    (W2N curp < 3)%nat /\ W2N curp' = ((W2N curp + 1) mod 3)%nat /\
    agree_abs 3 2 (absOf ctxs' qs') (stepI (absOf E qs) (decode E (W2N curp) 2)) /\
    (forall q i, (q < 3)%nat -> (i < 36)%nat -> i <> 11%nat -> (q <> W2N curp \/ i <> 32%nat) ->
       ctxw ctxs' q i = ctxw E q i) /\
    ctxw ctxs' (W2N curp) 32 = Zmod.add (ctxw E (W2N curp) 32) (bits.of_Z 32 4) /\
    RiscvMachine.getPc m = ZToReg (Z.land (Zmod.unsigned (ctxw ctxs' (W2N curp') 32)) (-4)) /\
    (forall x, In x save_regs -> getReg (RiscvMachine.getRegs m) x = ctxw ctxs' (W2N curp') (Z.to_nat x)).
Proof.
  intros HD (mu & mcu & pcE & HTS & Hpcu & HV)
    (b_in & h' & curp' & ctxs' & qs' & R' & m & mc & h2 & Ht & HG & Hq' & (Hlq & Hag) & Hck & Hpc & Hregs).
  pose proof HD as HD0. cbv [Dyn imgP] in HD.
  destruct HD as (Hl1 & Hl2 & Hcur & _).
  destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & (Hc0 & Hc1) & _ & Ht' & _ & _ & Hr' & _ & _ & _).
  rewrite Ht in Ht'. injection Ht' as Hb. cbn [mpbase getMachine] in Hr'.
  assert (Hbr : getRegs b_in = RiscvMachine.getRegs mu) by (rewrite Hb; exact Hr').
  assert (Hmepc : h_mepc h' = Z.land (Zmod.unsigned (pcZ pcE)) (-4)).
  { match goal with H : h_mepc h' = _ |- _ => rewrite H end. rewrite Hpcu. reflexivity. }
  set (p := W2N curp) in *.
  assert (Hp : (p < 3)%nat) by exact Hcur.
  assert (HlE : (36 * p + 35 <= length ctxs)%nat) by (rewrite Hl1; lia).
  assert (Hirq : irq_of (entry_ctxs p (getRegs b_in) h' ctxs) p = false).
  { apply irq_of_entry; [exact HlE|]. match goal with H : bitSlice (h_mcause h') 31 32 = _ |- _ => rewrite H end.
    rewrite riscv.Utility.BitSlice.bitSlice_alt by lia. change (2 ^ (32 - 31)) with 2. change (2 ^ 31) with 2147483648 in Hc1.
    Z.div_mod_to_equations. lia. }
    pose proof (ctxs_k_sync _ _ _ Hirq Hck) as (Htl & Htu & Htpc).
  rewrite (decode_k_sync _ _ _ Hirq) in Hag.
  assert (HlenE : length (entry_ctxs p (getRegs b_in) h' ctxs) = 108%nat) by (rewrite length_entry_ctxs by exact HlE; exact Hl1).
  destruct HG as (Hs & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl & _).
  exists (RiscvMachine.getRegs mu), pcE, (entry_ctxs p (getRegs b_in) h' ctxs), curp', ctxs', qs', R', m, mc, h2.
  refine (conj HV (conj _ (conj _ (conj _ (conj (conj Hs (conj HD' (conj Hpm (conj Hhi (conj Hnp (conj Hu (conj HCI (conj HCA (conj Hpp Hsl)))))))))
    (conj Hp (conj Hq' (conj Hag (conj _ (conj _ (conj Hpc Hregs))))))))))).
  - intros x Hx. unfold ctxw. rewrite <- Hbr. exact (nth_entry_saved p (getRegs b_in) h' ctxs x HlE Hx).
  - unfold ctxw. rewrite (nth_entry_32 p (getRegs b_in) h' ctxs HlE), Hmepc. reflexivity.
  - intros q i Hq Hi. unfold ctxw. exact (nth_entry_other p q i (getRegs b_in) h' ctxs HlE (fun E => Hq (eq_sym E)) Hi).
  - intros q i Hq Hi Hn11 Hqi. unfold ctxw. apply Htu.
    + rewrite HlenE. lia.
    + rewrite mod36 by exact Hi. exact Hn11.
    + intro E. destruct Hqi as [Hqi|Hqi]; [apply Hqi|apply Hqi]; nia.
  - unfold ctxw. exact Htpc.
Qed.

(** Préparation commune aux cas : résumé du noyau et faits sur les contextes. *)
Ltac pre_case HEs Hregs :=
  pose proof (HEs 17 In_sr17) as E17; pose proof (HEs 10 In_sr10) as E10; pose proof (HEs 11 In_sr11) as E11;
  pose proof (HEs 8 In_save_regs_8) as E8;
  pose proof (Hregs 8 In_save_regs_8) as R8; pose proof (Hregs 11 In_sr11) as R11;
  change (Z.to_nat 17) with 17%nat in E17; change (Z.to_nat 10) with 10%nat in E10;
  change (Z.to_nat 11) with 11%nat in E11, R11; change (Z.to_nat 8) with 8%nat in E8, R8.

(** * Les cas consommateur et relais *)

(** B -> GB : recv du consommateur sur une file vide (la sentinelle) *)
Lemma case_B k curp ctxs qs R m0 mc0 h0 t s' :
  Dyn imgP curp ctxs qs R m0 mc0 h0 ->
  W2N curp = 1%nat -> RiscvMachine.getPc m0 = pcZ 0x3000 -> k = 0%nat -> q0of qs = [msgw 0] -> q1of qs = [] ->
  PSavedAfterW ctxs 0 -> ctxw ctxs 2 32 = pcZ 0x1C00 ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQWbase k s'.
Proof.
  intros HD Hc Hpc0 Hk Hq0 Hq1 HPS Hc2 HTV Hlog HNW.
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  destruct (V4 (or_introl Hpc0)) as (-> & (H17 & _) & (H10 & H11)).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_recv E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
  destruct (agree_recv_empty ctxs' E qs' qs Hag Hq1) as (Hq1' & Hq0' & Hl).
  subst k. subst s'.
  refine (mk_good 0%nat curp' ctxs' qs' R' m mc h2 HD' Hpm Hhi Hnp HCI (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _).
  unfold AutoQWn; right; left.
  refine (conj Hcur' (conj _ (conj eq_refl (conj _ (conj Hq1' (conj _ (conj _ _))))))).
  - pcn5 Hpc Hcur' Hkeep HEo 2%nat Hc2.
  - rewrite Hq0'. exact Hq0.
  - destruct HPS as (n & HP & Hps). exists n. exact (conj (PCtxW_same ctxs ctxs' n 0 Hsame HP) Hps).
  - rewrite H32, HE32. reflexivity.
  - exact (eq_trans (Hl 1%nat ltac:(lia)) (eq_trans E11 H11)).
Qed.

(** GB -> T4 : recv du relais ; le producteur reprend à un pc de boucle quelconque (site 0x2094) *)
Lemma case_GB k curp ctxs qs R m0 mc0 h0 t s' :
  Dyn imgP curp ctxs qs R m0 mc0 h0 ->
  W2N curp = 2%nat -> RiscvMachine.getPc m0 = pcZ 0x1C00 -> k = 0%nat -> q0of qs = [msgw 0] -> q1of qs = [] ->
  PSavedAfterW ctxs 0 -> ctxw ctxs 1 32 = pcZ 0x3068 -> ctxw ctxs 1 11 = ZToReg (-1) ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQWbase k s'.
Proof.
  intros HD Hc Hpc0 Hk Hq0 Hq1 HPS Hc1 Hc11 HTV Hlog HNW.
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  destruct (V6 (or_introl Hpc0)) as (-> & H17 & H10 & H11).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 0%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_recv_r E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
  destruct (agree_recv_r ctxs' E qs' qs _ Hag Hq0) as (Hq0' & Hq1' & H83 & Hl).
  destruct HPS as (n & HP & Hps).
  pose proof (PCtxW_same ctxs ctxs' n 0 Hsame HP) as HP'.
  rewrite Hcur' in Hpc, Hregs.
  destruct (resume_prod ctxs ctxs' n 0 (RiscvMachine.getRegs m) (RiscvMachine.getPc m) Hsame HP Hpc Hregs) as (Hpcn & Hok & Hrw).
  pose proof (PCtxW_range ctxs n 0 HP) as (Hnr & _).
  subst k. subst s'.
  refine (mk_good 0%nat curp' ctxs' qs' R' m mc h2 HD' Hpm Hhi Hnp HCI _ (fun H => False_ind _ (H Hcur')) Hlg _).
  - rewrite Hpcn. exact (resume_pmp ctxs' curp' qs' R' m mc h2 n HD' Hcur' HCI (proj1 HP') ltac:(lia)).
  - unfold AutoQWn; right; right; right; right; right; right; right.
    exists n, 0.
    refine (conj Hpcn (conj Hok (conj Hrw (conj Hcur' (conj _ (or_intror (or_intror (conj Hps (conj eq_refl (conj eq_refl
      (conj _ (conj _ (conj _ (conj _ _)))))))))))))).
    + rewrite Hq0'. reflexivity.
    + rewrite Hq1'. exact Hq1.
    + cold Hkeep HEo 1%nat 32%nat Hc1.
    + cone2 HEo Hl 1%nat Hc11.
    + rewrite H32, HE32. reflexivity.
    + exact H83.
Qed.

(** T5 -> S6 : le consommateur cède la main (la sentinelle ne s'écrit pas) *)
Lemma case_T5 k curp ctxs qs R m0 mc0 h0 t s' :
  Dyn imgP curp ctxs qs R m0 mc0 h0 ->
  W2N curp = 1%nat -> RiscvMachine.getPc m0 = pcZ 0x3068 -> getReg (RiscvMachine.getRegs m0) 11 = ZToReg (-1) ->
  q0of qs = [] -> q1of qs = [] -> PSavedBeforeW ctxs (ic (S k)) -> ctxw ctxs 2 32 = pcZ 0x1C10 -> ctxw ctxs 2 11 = msgw (ic k) ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (outlog k) ->
  NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQWbase k s'.
Proof.
  intros HD Hc Hpc0 Hr11 Hq0 Hq1 HPS Hc2 Hc211 HTV Hlog HNW.
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (outlog k))
    by (rewrite <- Hlog, Hs'; reflexivity).
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  destruct (V5 Hpc0) as (-> & (H17 & _) & _).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_yield E 1 (eq_trans E17 H17)) in Hag.
  destruct (agree_yield ctxs' E qs' qs 1 Hag) as (Hq0' & Hq1' & Hloc).
  subst s'.
  refine (mk_good k curp' ctxs' qs' R' m mc h2 HD' Hpm Hhi Hnp HCI (Hpp ltac:(rewrite Hcur'; lia)) Hu _ _).
  - rewrite Hlg, Hpc0. unfold phase_log. rewrite reg_eqb_refl32, Hr11. unfold cons_out. rewrite reg_eqb_refl32. reflexivity.
  - unfold AutoQWn; right; right; right; left.
    refine (conj Hcur' (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
    + pcn5 Hpc Hcur' Hkeep HEo 2%nat Hc2.
    + rewrite R11, Hcur'. cone HEo Hloc 2%nat Hc211.
    + rewrite Hq0'. exact Hq0.
    + rewrite Hq1'. exact Hq1.
    + destruct HPS as (n & j & HP & Hps & Hpx). exists n, j.
      exact (conj (PCtxW_same ctxs ctxs' n j Hsame HP) (conj Hps Hpx)).
    + rewrite H32, HE32. reflexivity.
Qed.

(** S6 -> S1 : le relais envoie [msgw i] ; le producteur reprend à un pc de boucle (site 0x2074) *)
Lemma case_S6 k curp ctxs qs R m0 mc0 h0 t s' :
  Dyn imgP curp ctxs qs R m0 mc0 h0 ->
  W2N curp = 2%nat -> RiscvMachine.getPc m0 = pcZ 0x1C10 -> getReg (RiscvMachine.getRegs m0) 11 = msgw (ic k) ->
  q0of qs = [] -> q1of qs = [] -> PSavedBeforeW ctxs (ic (S k)) -> ctxw ctxs 1 32 = pcZ 0x3078 ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQWbase k s'.
Proof.
  intros HD Hc Hpc0 Hr11 Hq0 Hq1 HPS Hc1 HTV Hlog HNW.
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  assert (Hne : Utility.reg_eqb (getReg (RiscvMachine.getRegs m0) 11) (ZToReg (-1)) = false) by (rewrite Hr11; apply msgw_ne_mod).
  destruct (V7 Hpc0) as (_ & Hf). destruct (Hf Hne) as (-> & H17 & H10 & H11).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 0%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_send_r E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
  destruct (agree_send_r ctxs' E qs' qs Hag Hq1) as (Hq1' & Hq0' & Hl).
  destruct HPS as (n & j & HP & Hps & Hpx).
  pose proof (PCtxW_same ctxs ctxs' n j Hsame HP) as HP'.
  rewrite Hcur' in Hpc, Hregs.
  destruct (resume_prod ctxs ctxs' n j (RiscvMachine.getRegs m) (RiscvMachine.getPc m) Hsame HP Hpc Hregs) as (Hpcn & Hok & Hrw).
  pose proof (PCtxW_range ctxs n j HP) as (Hnr & _).
  subst s'.
  refine (mk_good k curp' ctxs' qs' R' m mc h2 HD' Hpm Hhi Hnp HCI _ (fun H => False_ind _ (H Hcur')) Hlg _).
  - rewrite Hpcn. exact (resume_pmp ctxs' curp' qs' R' m mc h2 n HD' Hcur' HCI (proj1 HP') ltac:(lia)).
  - unfold AutoQWn; right; right; right; right; right; right; right.
    exists n, j.
    refine (conj Hpcn (conj Hok (conj Hrw (conj Hcur' (conj _ (or_intror (or_introl (conj Hps (conj Hpx (conj _ (conj _ _))))))))))).
    + rewrite Hq0'. exact Hq0.
    + rewrite Hq1'. f_equal. exact (eq_trans E11 (eq_trans H11 Hr11)).
    + cold Hkeep HEo 1%nat 32%nat Hc1.
    + rewrite H32, HE32. reflexivity.
Qed.

(** S2 -> S3 : le consommateur (0x3078) reçoit [msgw i] sur l'endpoint 1 *)
Lemma case_S2 k curp ctxs qs R m0 mc0 h0 t s' :
  Dyn imgP curp ctxs qs R m0 mc0 h0 ->
  W2N curp = 1%nat -> RiscvMachine.getPc m0 = pcZ 0x3078 -> q0of qs = [msgw (ic (S k))] -> q1of qs = [msgw (ic k)] ->
  PSavedAfterW ctxs (ic (S k)) -> ctxw ctxs 2 32 = pcZ 0x1C24 ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQWbase k s'.
Proof.
  intros HD Hc Hpc0 Hq0 Hq1 HPS Hc2 HTV Hlog HNW.
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  destruct (V4 (or_intror Hpc0)) as (-> & (H17 & _) & (H10 & H11)).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_recv E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
  destruct (agree_recv ctxs' E qs' qs _ Hag Hq1) as (Hq1' & Hq0' & H47 & Hl).
  subst s'.
  refine (mk_good k curp' ctxs' qs' R' m mc h2 HD' Hpm Hhi Hnp HCI (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _).
  unfold AutoQWn; right; right; right; right; right; left.
  refine (conj Hcur' (conj _ (conj _ (conj Hq1' (conj _ (conj _ _)))))).
  - pcn5 Hpc Hcur' Hkeep HEo 2%nat Hc2.
  - rewrite Hq0'. exact Hq0.
  - destruct HPS as (n & HP & Hps). exists n. exact (conj (PCtxW_same ctxs ctxs' n _ Hsame HP) Hps).
  - rewrite H32, HE32. reflexivity.
  - exact H47.
Qed.

(** S3 -> S4 : le relais reçoit [msgw i1] sur l'endpoint 0 ; le producteur reprend à un pc de boucle (site 0x2094) *)
Lemma case_S3 k curp ctxs qs R m0 mc0 h0 t s' :
  Dyn imgP curp ctxs qs R m0 mc0 h0 ->
  W2N curp = 2%nat -> RiscvMachine.getPc m0 = pcZ 0x1C24 -> q0of qs = [msgw (ic (S k))] -> q1of qs = [] ->
  PSavedAfterW ctxs (ic (S k)) -> ctxw ctxs 1 32 = pcZ 0x3068 -> ctxw ctxs 1 11 = msgw (ic k) ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQWbase k s'.
Proof.
  intros HD Hc Hpc0 Hq0 Hq1 HPS Hc1 Hc11 HTV Hlog HNW.
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  destruct (V6 (or_intror Hpc0)) as (-> & H17 & H10 & H11).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 0%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_recv_r E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
  destruct (agree_recv_r ctxs' E qs' qs _ Hag Hq0) as (Hq0' & Hq1' & H83 & Hl).
  destruct HPS as (n & HP & Hps).
  pose proof (PCtxW_same ctxs ctxs' n (ic (S k)) Hsame HP) as HP'.
  rewrite Hcur' in Hpc, Hregs.
  destruct (resume_prod ctxs ctxs' n (ic (S k)) (RiscvMachine.getRegs m) (RiscvMachine.getPc m) Hsame HP Hpc Hregs) as (Hpcn & Hok & Hrw).
  pose proof (PCtxW_range ctxs n (ic (S k)) HP) as (Hnr & _).
  subst s'.
  refine (mk_good k curp' ctxs' qs' R' m mc h2 HD' Hpm Hhi Hnp HCI _ (fun H => False_ind _ (H Hcur')) Hlg _).
  - rewrite Hpcn. exact (resume_pmp ctxs' curp' qs' R' m mc h2 n HD' Hcur' HCI (proj1 HP') ltac:(lia)).
  - unfold AutoQWn; right; right; right; right; right; right; right.
    exists n, (ic (S k)).
    refine (conj Hpcn (conj Hok (conj Hrw (conj Hcur' (conj _ (or_introl (conj Hps (conj eq_refl
      (conj _ (conj _ (conj _ (conj _ _)))))))))))).
    + rewrite Hq0'. reflexivity.
    + rewrite Hq1'. exact Hq1.
    + cold Hkeep HEo 1%nat 32%nat Hc1.
    + cone2 HEo Hl 1%nat Hc11.
    + rewrite H32, HE32. reflexivity.
    + exact H83.
Qed.

(** S5 -> S6 : le consommateur écrit [msgw i] puis cède la main *)
Lemma case_S5 k curp ctxs qs R m0 mc0 h0 t s' :
  Dyn imgP curp ctxs qs R m0 mc0 h0 ->
  W2N curp = 1%nat -> RiscvMachine.getPc m0 = pcZ 0x3068 -> getReg (RiscvMachine.getRegs m0) 11 = msgw (ic k) ->
  q0of qs = [] -> q1of qs = [] -> PSavedBeforeW ctxs (ic (S (S k))) -> ctxw ctxs 2 32 = pcZ 0x1C10 ->
  ctxw ctxs 2 11 = msgw (ic (S k)) ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (outlog k) ->
  NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQWbase (S k) s'.
Proof.
  intros HD Hc Hpc0 Hr11 Hq0 Hq1 HPS Hc2 Hc211 HTV Hlog HNW.
  destruct (nextwi_digestW (ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0)) curp ctxs qs R m0 mc0 h0 t s' HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (outlog k))
    by (rewrite <- Hlog, Hs'; reflexivity).
  pose proof (Hsl ltac:(rewrite Hc; lia)) as Hsame.
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  pre_case HEs Hregs.
  destruct (V5 Hpc0) as (-> & (H17 & _) & _).
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_yield E 1 (eq_trans E17 H17)) in Hag.
  destruct (agree_yield ctxs' E qs' qs 1 Hag) as (Hq0' & Hq1' & Hloc).
  subst s'.
  refine (mk_good (S k) curp' ctxs' qs' R' m mc h2 HD' Hpm Hhi Hnp HCI (Hpp ltac:(rewrite Hcur'; lia)) Hu _ _).
  - rewrite Hlg, Hpc0. unfold phase_log. rewrite reg_eqb_refl32, Hr11. reflexivity.
  - unfold AutoQWn; right; right; right; left.
    refine (conj Hcur' (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
    + pcn5 Hpc Hcur' Hkeep HEo 2%nat Hc2.
    + rewrite R11, Hcur'. cone HEo Hloc 2%nat Hc211.
    + rewrite Hq0'. exact Hq0.
    + rewrite Hq1'. exact Hq1.
    + destruct HPS as (n & j & HP & Hps & Hpx). exists n, j.
      exact (conj (PCtxW_same ctxs ctxs' n j Hsame HP) (conj Hps Hpx)).
    + rewrite H32, HE32. reflexivity.
Qed.

(** * Les cas producteur courant à un pc de boucle quelconque *)

(** T4 -> T5 : le producteur cède la main au démarrage (site 0x2094, sentinelle dans le consommateur) *)
Lemma case_P4 k curp ctxs qs R m0 mc0 h0 t s' n j :
  Dyn imgP curp ctxs qs R m0 mc0 h0 ->
  W2N curp = 0%nat -> q0of qs = [] -> q1of qs = [] -> psite n = 0x2094 -> k = 0%nat -> j = ic k ->
  ctxw ctxs 1 32 = pcZ 0x3068 -> ctxw ctxs 1 11 = ZToReg (-1) -> ctxw ctxs 2 32 = pcZ 0x1C10 -> ctxw ctxs 2 11 = msgw (ic k) ->
  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
     PW n j (psite n) (RiscvMachine.getRegs mu)) ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQWbase k s'.
Proof.
  intros HD Hc Hq0 Hq1 Hps Hk Hj Hc1 Hc11 Hc2 Hc211 (mu & mcu & HTS & Hpcu & HPW) Hlog HNW.
  subst j.
  destruct (nextwi_digestW (PW n (ic k)) curp ctxs qs R m0 mc0 h0 t s' HD
    (ex_intro _ mu (ex_intro _ mcu (ex_intro _ (psite n) (conj HTS (conj Hpcu HPW))))) HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  destruct HV as (HVp & HV8 & HVs & HVy). subst pcE.
  destruct (HVy Hps) as (H17 & _).
  pose proof HV8 as HY. rewrite (px8_of_psite n (ic k) Hps) in HY.
  rewrite Hps in HE32.
  pre_case HEs Hregs.
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_yield E 0 (eq_trans E17 H17)) in Hag.
  destruct (agree_yield ctxs' E qs' qs 0 Hag) as (Hq0' & Hq1' & Hloc).
  pose proof (saved_slot0 E ctxs' r Hkeep (Hloc 0%nat ltac:(lia)) HEs) as Hs0.
  assert (H32' : ctxw ctxs' 0 32 = pcZ 0x2098) by (rewrite H32, HE32; try reflexivity).
  assert (HR1 : getReg r 1 = pcZ 0x206c).
  { pose proof (proj1 (HCA Hc) 0%nat ltac:(rewrite img_npn; lia)) as HU.
    change (nth (36 * 0 + 32) ctxs' (bits.of_Z 32 0)) with (ctxw ctxs' 0 32) in HU.
    rewrite H32' in HU. pose proof (ust_2098 _ _ HU) as HRA.
    exact (eq_trans (eq_sym (Hs0 1 In_sr1)) HRA). }
  subst s'.
  refine (mk_good k curp' ctxs' qs' R' m mc h2 HD' Hpm Hhi Hnp HCI (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _).
  unfold AutoQWn; right; right; left.
  refine (conj Hcur' (conj _ (conj Hk (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
  - pcn5 Hpc Hcur' Hkeep HEo 1%nat Hc1.
  - rewrite R11, Hcur'. cone HEo Hloc 1%nat Hc11.
  - rewrite Hq0'. exact Hq0.
  - rewrite Hq1'. exact Hq1.
  - exists 0x2098, (ic k).
    refine (conj (pctxw_saved 0x2098 (ic k) ctxs' r H32' Hs0 (pok_2098 _ _ (ic_rng k) HY) (prodregsw_2098 r _ HR1)) (conj psite_2098 _)).
    rewrite px8_2098. exact (nextz_mod k).
  - kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. try reflexivity.
  - cone HEo Hloc 2%nat Hc211.
Qed.

(** S4 -> S5 : le producteur cède la main en 0x2094 ; il est sauvé en 0x2098 avec [ra = 0x206c] tiré de [CtxAll] *)
Lemma case_Pa k curp ctxs qs R m0 mc0 h0 t s' n j :
  Dyn imgP curp ctxs qs R m0 mc0 h0 ->
  W2N curp = 0%nat -> q0of qs = [] -> q1of qs = [] -> psite n = 0x2094 -> j = ic (S k) ->
  ctxw ctxs 1 32 = pcZ 0x3068 -> ctxw ctxs 1 11 = msgw (ic k) -> ctxw ctxs 2 32 = pcZ 0x1C10 ->
  ctxw ctxs 2 11 = msgw (ic (S k)) ->
  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
     PW n j (psite n) (RiscvMachine.getRegs mu)) ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQWbase k s'.
Proof.
  intros HD Hc Hq0 Hq1 Hps Hj Hc1 Hc11 Hc2 Hc211 (mu & mcu & HTS & Hpcu & HPW) Hlog HNW.
  subst j.
  destruct (nextwi_digestW (PW n (ic (S k))) curp ctxs qs R m0 mc0 h0 t s' HD
    (ex_intro _ mu (ex_intro _ mcu (ex_intro _ (psite n) (conj HTS (conj Hpcu HPW))))) HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  destruct HV as (HVp & HV8 & HVs & HVy). subst pcE.
  destruct (HVy Hps) as (H17 & _).
  pose proof HV8 as HY. rewrite (px8_of_psite n (ic (S k)) Hps) in HY.
  rewrite Hps in HE32.
  pre_case HEs Hregs.
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_yield E 0 (eq_trans E17 H17)) in Hag.
  destruct (agree_yield ctxs' E qs' qs 0 Hag) as (Hq0' & Hq1' & Hloc).
  pose proof (saved_slot0 E ctxs' r Hkeep (Hloc 0%nat ltac:(lia)) HEs) as Hs0.
  assert (H32' : ctxw ctxs' 0 32 = pcZ 0x2098) by (rewrite H32, HE32; try reflexivity).
  assert (HR1 : getReg r 1 = pcZ 0x206c).
  { pose proof (proj1 (HCA Hc) 0%nat ltac:(rewrite img_npn; lia)) as HU.
    change (nth (36 * 0 + 32) ctxs' (bits.of_Z 32 0)) with (ctxw ctxs' 0 32) in HU.
    rewrite H32' in HU. pose proof (ust_2098 _ _ HU) as HRA.
    exact (eq_trans (eq_sym (Hs0 1 In_sr1)) HRA). }
  subst s'.
  refine (mk_good k curp' ctxs' qs' R' m mc h2 HD' Hpm Hhi Hnp HCI (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _).
  unfold AutoQWn; right; right; right; right; right; right; left.
  refine (conj Hcur' (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
  - pcn5 Hpc Hcur' Hkeep HEo 1%nat Hc1.
  - rewrite R11, Hcur'. cone HEo Hloc 1%nat Hc11.
  - rewrite Hq0'. exact Hq0.
  - rewrite Hq1'. exact Hq1.
  - exists 0x2098, (ic (S k)).
    refine (conj (pctxw_saved 0x2098 (ic (S k)) ctxs' r H32' Hs0 (pok_2098 _ _ (ic_rng (S k)) HY) (prodregsw_2098 r _ HR1)) (conj psite_2098 _)).
    rewrite px8_2098. exact (nextz_mod (S k)).
  - kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. try reflexivity.
  - cone HEo Hloc 2%nat Hc211.
Qed.

(** S1 -> S2 : le producteur envoie en 0x2074 ; il est sauvé en 0x2078 avec [ra = 0x2048] tiré de [CtxAll] *)
Lemma case_Pb k curp ctxs qs R m0 mc0 h0 t s' n j :
  Dyn imgP curp ctxs qs R m0 mc0 h0 ->
  W2N curp = 0%nat -> q0of qs = [] -> q1of qs = [msgw (ic k)] -> psite n = 0x2074 -> px8 n j = ic (S k) ->
  ctxw ctxs 1 32 = pcZ 0x3078 -> ctxw ctxs 2 32 = pcZ 0x1C24 ->
  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
     PW n j (psite n) (RiscvMachine.getRegs mu)) ->
  logOf s' = outlog k -> NextWI imgP 0%nat curp ctxs qs t s' -> GoodOQWbase k s'.
Proof.
  intros HD Hc Hq0 Hq1 Hps Hpx Hc1 Hc2 (mu & mcu & HTS & Hpcu & HPW) Hlog HNW.
  destruct (nextwi_digestW (PW n j) curp ctxs qs R m0 mc0 h0 t s' HD
    (ex_intro _ mu (ex_intro _ mcu (ex_intro _ (psite n) (conj HTS (conj Hpcu HPW))))) HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HCI & HCA & Hpp & Hsl).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  destruct HV as (HVp & HV8 & HVs & HVy). subst pcE.
  destruct (HVs Hps) as ((H17 & _) & HSV).
  pose proof HV8 as HY. rewrite Hpx in HY.
  rewrite Hpx in HSV. unfold SendV in HSV. destruct HSV as (H8 & H10 & H11).
  rewrite Hps in HE32.
  pre_case HEs Hregs.
  rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
  assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
  rewrite (decode_send E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
  destruct (agree_send ctxs' E qs' qs Hag Hq0) as (Hq0' & Hq1' & Hl).
  pose proof (saved_slot0 E ctxs' r Hkeep (Hl 0%nat ltac:(lia)) HEs) as Hs0.
  assert (H32' : ctxw ctxs' 0 32 = pcZ 0x2078) by (rewrite H32, HE32; try reflexivity).
  assert (HR1 : getReg r 1 = pcZ 0x2048).
  { pose proof (proj1 (HCA Hc) 0%nat ltac:(rewrite img_npn; lia)) as HU.
    change (nth (36 * 0 + 32) ctxs' (bits.of_Z 32 0)) with (ctxw ctxs' 0 32) in HU.
    rewrite H32' in HU. pose proof (ust_2078 _ _ HU) as HRA.
    exact (eq_trans (eq_sym (Hs0 1 In_sr1)) HRA). }
  subst s'.
  refine (mk_good k curp' ctxs' qs' R' m mc h2 HD' Hpm Hhi Hnp HCI (Hpp ltac:(rewrite Hcur'; lia)) Hu Hlg _).
  unfold AutoQWn; right; right; right; right; left.
  refine (conj Hcur' (conj _ (conj _ (conj _ (conj _ _))))).
  - pcn5 Hpc Hcur' Hkeep HEo 1%nat Hc1.
  - rewrite Hq0'. f_equal. exact (eq_trans E11 H11).
  - rewrite Hq1'. exact Hq1.
  - exists 0x2078.
    refine (conj (pctxw_saved 0x2078 (ic (S k)) ctxs' r H32' Hs0 (pok_2078 _ _ (ic_rng (S k)) HY) (prodregsw_2078 r _ HR1)) psite_2078).
  - kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. try reflexivity.
Qed.

Print Assumptions case_Pa.
Print Assumptions case_Pb.
Print Assumptions case_S5.

(** * Le pas *)

(** [KOutP.good2_stepQ] avec [KSafeGWI] à [p0 = 0] et [CtxAllI] : la postcondition porte [NextWI]. *)
Theorem good2_stepQI (P : Params) (Q : MPrivMachine -> Prop) : Stat2 P -> KSafeGWI P -> (0 < pr_npn P)%nat ->
  forall curp ctxs qs R m0 mc0 h0,
    Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAllI (pr_npn P) 0%nat ctxs -> PmpPc (RiscvMachine.getPc m0) h0 ->
    UT (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User)
      (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\ Q t) ->
    UT (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User)
      (fun t => t.(mpmode) = Machine /\ Q t /\
         RT t (fun s' => logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) /\
                         NextWI P 0%nat curp ctxs qs t s')).
Proof.
  intros HS2 HKS Hnpn curp ctxs qs R m0 mc0 h0 HD Hpmp Hctx Hpcc HUT.
  pose proof HD as HD0. pose proof HS2 as HS2c.
  destruct HS2 as (HS & Hlo & HR00).
  destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_lo] in Hlo. cbn [pr_npn] in Hnpn.
  destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                  & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
  destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & _).
  set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
  pose proof (UT_RM s0 _ HUT) as HUT'.
  unfold UT in HUT' |- *. eapply runsToNonDet.runsTo_weaken; [exact HUT'|].
  intros t ((HTA & (m & mc & HTS & HR) & HQ) & HRM).
  split; [exact (TrapAny_mode _ _ _ HTA)|]. split; [exact HQ|].
  pose proof HTS as HTS0.
  destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht & _ & _ & Hregs' & _ & _).
  assert (Hlow : forall x, Kset pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                   cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn x -> Low x).
  { intros x Hk. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x Hk). unfold Low. lia. }
  assert (HPC : PC (Kset_of (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                  curp ctxs qs) s0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User)).
  { refine (conj _ (conj eq_refl eq_refl)).
    destruct HR as (R1 & R2 & R3 & R4 & _).
    cbv [Kset_of]. cbn [mpbase getMachine].
    refine (conj R1 (conj _ (conj R3 (conj _ _)))).
    - intros x Hk. exact (R2 x (Hlow x Hk)).
    - intros x Hk Hin. exact (R4 x (Hlow x Hk) Hin).
    - intros r Hr. pose proof (HRM r Hr) as Hd. rewrite Ht in Hd. cbn [mpbase getMachine] in Hd, Hregs'.
      rewrite Hregs' in Hd. exact Hd. }
  exact (HKS 0%nat curp ctxs qs R m0 mc0 h0 _ _ t Hnpn HD0 Hpmp Hctx HPC HTS0 HTA).
Qed.

Lemma step_core (Qt Fin : MPrivMachine -> Prop) curp ctxs qs R m0 mc0 h0 :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAllI (pr_npn imgP) 0%nat ctxs -> PmpPc (RiscvMachine.getPc m0) h0 ->
  UT (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User)
    (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
              TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\ Qt t) ->
  (forall t s', Qt t -> logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) ->
                NextWI imgP 0%nat curp ctxs qs t s' -> Fin s') ->
  UT (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) (fun t => t.(mpmode) = Machine /\ RT t Fin).
Proof.
  intros HD Hpmp HCI Hpcc HUT Hnext. unfold UT.
  eapply runsToNonDet.runsTo_weaken;
    [exact (good2_stepQI imgP Qt (stat2_img E_pcode_ex) ksafeGWI_img ltac:(rewrite img_npn; lia) curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc HUT)|].
  intros t (Hm & HQ & HRT). split; [exact Hm|]. unfold RT in *.
  eapply runsToNonDet.runsTo_weaken; [exact HRT|].
  intros s' (Hl & HN). exact (Hnext t s' HQ Hl HN).
Qed.

Section StepQT.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** Depuis [GoodOQWbase k], toute exécution fait une phase utilisateur jusqu'à une trap, puis un cycle du noyau qui atteint
      [GoodOQWbase k] ou [GoodOQWbase (k + 1)] (états A exclus : prologue, étape (b3)). *)
  Theorem goodOQW_step k s : GoodOQWbase k s ->
    UT s (fun t => t.(mpmode) = Machine /\ RT t (fun s' => GoodOQWbase k s' \/ GoodOQWbase (S k) s')).
  Proof.
    intros (curp & ctxs & qs & R & m0 & mc0 & h0 & -> & HD & Hpmp & Hhi & Hnpc & HCI & Hpcc & Hust & Hlog & HA).
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 (stat2_img E_pcode_ex) HD Hhi) as HE0.
    pose proof HD as HD0. cbv [Dyn imgP] in HD0. destruct HD0 as (_ & _ & _ & _ & Hok0 & _).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    (* la phase utilisateur d'un processus qui n'est pas le producteur : [user_UTRV] *)
    assert (Hcons : (W2N curp <> 0)%nat ->
      UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                      TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                      TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t)).
    { intros Hne. refine (user_UTRV Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc (Hust Hne) s0 _).
      refine (conj (proj1 Hok0) (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    (* la phase utilisateur du producteur à un pc de boucle [n] *)
    assert (Hprod : forall n j, W2N curp = 0%nat -> RiscvMachine.getPc m0 = pcZ n ->
      ProdPcOK n (getReg (RiscvMachine.getRegs m0) 8) j -> ProdRegsW n (RiscvMachine.getRegs m0) j ->
      UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                      TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                      (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
                         PW n j (psite n) (RiscvMachine.getRegs mu)))).
    { intros n j Hc Hpc HOK HRW.
      destruct (ProdPcOK_range _ _ _ HOK) as (Hnr & Hjr).
      assert (Hcfg : h_pmpcfg0 h0 = cfgP0).
      { pose proof Hpcc as Hp. unfold PmpPc, CfgOfPc in Hp. destruct Hp as (_ & Hp0 & _). apply Hp0.
        rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
      assert (Hnot : Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false).
      { rewrite Hpc. apply reg_eqb_pcZ_false; lia. }
      assert (HUst : USt (pcZ n) (RiscvMachine.getRegs m0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                        (RiscvMachine.getLog m0) h0 s0).
      { refine (conj (proj1 Hok0) (ex_intro _ m0 (ex_intro _ mc0 _))).
        refine (conj eq_refl (conj Hpc (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))).
        rewrite Hnpc, Hpc. reflexivity. }
      unfold UT. eapply runsToNonDet.runsTo_weaken;
        [exact (user_ut_cpp_xw (RiscvMachine.getRegs m0) n j (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                  (RiscvMachine.getLog m0) h0 HE0 Hcfg HOK HRW s0 HUst)|].
      intros t (H1 & H2 & H3 & H4). refine (conj _ (conj H2 (pack_trap h0 n j _ t H1 H3 H4))).
      unfold phase_log. rewrite Hnot. exact H1. }
    assert (Hnot3 : forall pc, pc <> pcZ 0x3068 -> Utility.reg_eqb pc (pcZ 0x3068) = false).
    { intros pc Hne. cbv [Utility.reg_eqb MkMachineWidth.MachineWidth_XLEN].
      destruct (Zmod.eqb pc (pcZ 0x3068)) eqn:E; [|reflexivity].
      exfalso. apply Hne. exact (proj1 (Zmod.eqb_eq _ _) E). }
    assert (Hl0 : forall pc0 : word, pc0 <> pcZ 0x3068 -> forall s', logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) ->
                    RiscvMachine.getPc m0 = pc0 -> logOf s' = outlog k).
    { intros pc0 Hne s' Hl Hpc. rewrite Hl, Hlog, Hpc. unfold phase_log. rewrite (Hnot3 _ Hne). reflexivity. }
    unfold AutoQWn in HA.
    destruct HA as [HA | [HA | [HA | [HA | [HA | [HA | [HA | HA] ] ] ] ] ] ].
    - (* B *)
      destruct HA as (Hc & Hpc0 & Hk & Hq0 & Hq1 & HPS & Hc2).
      assert (Hne : W2N curp <> 0%nat) by (rewrite Hc; lia).
      refine (step_core _ _ curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc (Hcons Hne) _).
      intros t s' HQ Hl HN.
      left; refine (case_B k curp ctxs qs R m0 mc0 h0 t s' HD Hc Hpc0 Hk Hq0 Hq1 HPS Hc2 HQ _ HN).
      refine (Hl0 _ _ s' Hl Hpc0). apply pcZ_neq; lia.
    - (* GB *)
      destruct HA as (Hc & Hpc0 & Hk & Hq0 & Hq1 & HPS & Hc1 & Hc11).
      assert (Hne : W2N curp <> 0%nat) by (rewrite Hc; lia).
      refine (step_core _ _ curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc (Hcons Hne) _).
      intros t s' HQ Hl HN.
      left; refine (case_GB k curp ctxs qs R m0 mc0 h0 t s' HD Hc Hpc0 Hk Hq0 Hq1 HPS Hc1 Hc11 HQ _ HN).
      refine (Hl0 _ _ s' Hl Hpc0). apply pcZ_neq; lia.
    - (* T5 *)
      destruct HA as (Hc & Hpc0 & Hk & Hr11 & Hq0 & Hq1 & HPS & Hc2 & Hc211).
      assert (Hne : W2N curp <> 0%nat) by (rewrite Hc; lia).
      refine (step_core _ _ curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc (Hcons Hne) _).
      intros t s' HQ Hl HN.
      left; refine (case_T5 k curp ctxs qs R m0 mc0 h0 t s' HD Hc Hpc0 Hr11 Hq0 Hq1 HPS Hc2 Hc211 HQ _ HN).
      rewrite Hl, Hlog. try reflexivity.
    - (* S6 *)
      destruct HA as (Hc & Hpc0 & Hr11 & Hq0 & Hq1 & HPS & Hc1).
      assert (Hne : W2N curp <> 0%nat) by (rewrite Hc; lia).
      refine (step_core _ _ curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc (Hcons Hne) _).
      intros t s' HQ Hl HN.
      left; refine (case_S6 k curp ctxs qs R m0 mc0 h0 t s' HD Hc Hpc0 Hr11 Hq0 Hq1 HPS Hc1 HQ _ HN).
      refine (Hl0 _ _ s' Hl Hpc0). apply pcZ_neq; lia.
    - (* S2 *)
      destruct HA as (Hc & Hpc0 & Hq0 & Hq1 & HPS & Hc2).
      assert (Hne : W2N curp <> 0%nat) by (rewrite Hc; lia).
      refine (step_core _ _ curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc (Hcons Hne) _).
      intros t s' HQ Hl HN.
      left; refine (case_S2 k curp ctxs qs R m0 mc0 h0 t s' HD Hc Hpc0 Hq0 Hq1 HPS Hc2 HQ _ HN).
      refine (Hl0 _ _ s' Hl Hpc0). apply pcZ_neq; lia.
    - (* S3 *)
      destruct HA as (Hc & Hpc0 & Hq0 & Hq1 & HPS & Hc1 & Hc11).
      assert (Hne : W2N curp <> 0%nat) by (rewrite Hc; lia).
      refine (step_core _ _ curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc (Hcons Hne) _).
      intros t s' HQ Hl HN.
      left; refine (case_S3 k curp ctxs qs R m0 mc0 h0 t s' HD Hc Hpc0 Hq0 Hq1 HPS Hc1 Hc11 HQ _ HN).
      refine (Hl0 _ _ s' Hl Hpc0). apply pcZ_neq; lia.
    - (* S5 *)
      destruct HA as (Hc & Hpc0 & Hr11 & Hq0 & Hq1 & HPS & Hc2 & Hc211).
      assert (Hne : W2N curp <> 0%nat) by (rewrite Hc; lia).
      refine (step_core _ _ curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc (Hcons Hne) _).
      intros t s' HQ Hl HN.
      right; refine (case_S5 k curp ctxs qs R m0 mc0 h0 t s' HD Hc Hpc0 Hr11 Hq0 Hq1 HPS Hc2 Hc211 HQ _ HN).
      rewrite Hl, Hlog. try reflexivity.
    - (* le producteur courant à un pc de boucle *)
      destruct HA as (n & j & Hpc & HOK & HRW & Hc & Hq0 & Hcase).
      destruct (ProdPcOK_range _ _ _ HOK) as (Hnr & Hjr).
      assert (Hnotn : pcZ n <> pcZ 0x3068) by (apply pcZ_neq; lia).
      destruct Hcase as [ (Hps & Hj & Hq1 & Hc1 & Hc11 & Hc2 & Hc211) | [ (Hps & Hpx & Hq1 & Hc1 & Hc2) | (Hps & Hk & Hj & Hq1 & Hc1 & Hc11 & Hc2 & Hc211) ] ].
      + refine (step_core _ _ curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc (Hprod n j Hc Hpc HOK HRW) _).
        intros t s' (mu & mcu & HQ) Hl HN.
        left; refine (case_Pa k curp ctxs qs R m0 mc0 h0 t s' n j HD Hc Hq0 Hq1 Hps Hj Hc1 Hc11 Hc2 Hc211 _ _ HN).
        * exists mu, mcu. exact HQ.
        * refine (Hl0 _ _ s' Hl Hpc). exact Hnotn.
      + refine (step_core _ _ curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc (Hprod n j Hc Hpc HOK HRW) _).
        intros t s' (mu & mcu & HQ) Hl HN.
        left; refine (case_Pb k curp ctxs qs R m0 mc0 h0 t s' n j HD Hc Hq0 Hq1 Hps Hpx Hc1 Hc2 _ _ HN).
        * exists mu, mcu. exact HQ.
        * refine (Hl0 _ _ s' Hl Hpc). exact Hnotn.
      + refine (step_core _ _ curp ctxs qs R m0 mc0 h0 HD Hpmp HCI Hpcc (Hprod n j Hc Hpc HOK HRW) _).
        intros t s' (mu & mcu & HQ) Hl HN.
        left; refine (case_P4 k curp ctxs qs R m0 mc0 h0 t s' n j HD Hc Hq0 Hq1 Hps Hk Hj Hc1 Hc11 Hc2 Hc211 _ _ HN).
        * exists mu, mcu. exact HQ.
        * refine (Hl0 _ _ s' Hl Hpc). exact Hnotn.
  Qed.
End StepQT.

Print Assumptions goodOQW_step.
