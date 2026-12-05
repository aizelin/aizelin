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

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).
Require Import KChain9 KUCon KUConImg.

(** ** La sortie attendue *)
Fixpoint outlog (k : nat) : list LogItem :=
  match k with
  | O => []
  | S k' => cons_out (msgw (Z.of_nat (k' mod 20))) (outlog k')
  end.

(** ** L'automate des bons états *)
Definition ctxw (ctxs : list word) (q i : nat) : word := nth (36 * q + i) ctxs (bits.of_Z 32 0).
Definition q0of (qs : list (list word * list word)) : list word := fst (nth 0 qs ([], [])).

Definition Auto (k : nat) (curp : word) (ctxs : list word) (qs : list (list word * list word))
  (m0 : RiscvMachine.RiscvMachine) : Prop :=
  let pc := RiscvMachine.getPc m0 in
  let rg := RiscvMachine.getRegs m0 in
  let i := Z.of_nat (k mod 20) in
  (* A : le producteur démarre *)
  (W2N curp = 0%nat /\ pc = pcZ 0x2000 /\ k = 0%nat /\ q0of qs = [] /\ ctxw ctxs 1 32 = pcZ 0x3000 /\
   ctxw ctxs 2 32 = pcZ 0x1C00) \/
  (* B : le consommateur démarre, le premier caractère est dans la file *)
  (W2N curp = 1%nat /\ pc = pcZ 0x3000 /\ k = 0%nat /\ q0of qs = [msgw 0] /\
   ctxw ctxs 0 32 = pcZ 0x2078 /\ ctxw ctxs 0 8 = ZToReg 0 /\ ctxw ctxs 2 32 = pcZ 0x1C00) \/
  (* GB : le processus 2 démarre (0x1C00) ; le consommateur a reçu [msg[i]] *)
  (W2N curp = 2%nat /\ pc = pcZ 0x1C00 /\ q0of qs = [] /\
   ctxw ctxs 0 32 = pcZ 0x2078 /\ ctxw ctxs 0 8 = ZToReg i /\ ctxw ctxs 1 32 = pcZ 0x3068 /\ ctxw ctxs 1 11 = msgw i) \/
  (* C : le producteur reprend après [send] ; le consommateur a reçu [msg[i]] *)
  (W2N curp = 0%nat /\ pc = pcZ 0x2078 /\ getReg rg 8 = ZToReg i /\ q0of qs = [] /\
   ctxw ctxs 1 32 = pcZ 0x3068 /\ ctxw ctxs 1 11 = msgw i /\ ctxw ctxs 2 32 = pcZ 0x1C08) \/
  (* D : le consommateur reprend après [recv] avec [msg[i]] ; le producteur a avancé son indice *)
  (W2N curp = 1%nat /\ pc = pcZ 0x3068 /\ getReg rg 11 = msgw i /\ q0of qs = [] /\
   ctxw ctxs 0 32 = pcZ 0x2098 /\ ctxw ctxs 0 8 = ZToReg (nextz i) /\ ctxw ctxs 2 32 = pcZ 0x1C08) \/
  (* GD : le processus 2 reprend (0x1C08) ; l'indice a avancé *)
  (W2N curp = 2%nat /\ pc = pcZ 0x1C08 /\ q0of qs = [] /\
   ctxw ctxs 0 32 = pcZ 0x2098 /\ ctxw ctxs 0 8 = ZToReg i /\ ctxw ctxs 1 32 = pcZ 0x3078) \/
  (* E : le producteur reprend après [yield], indice [i] *)
  (W2N curp = 0%nat /\ pc = pcZ 0x2098 /\ getReg rg 8 = ZToReg i /\ q0of qs = [] /\
   ctxw ctxs 1 32 = pcZ 0x3078 /\ ctxw ctxs 2 32 = pcZ 0x1C10) \/
  (* F : le consommateur reprend après [yield], [msg[i]] est dans la file *)
  (W2N curp = 1%nat /\ pc = pcZ 0x3078 /\ q0of qs = [msgw i] /\ ctxw ctxs 0 32 = pcZ 0x2078 /\ ctxw ctxs 0 8 = ZToReg i /\
   ctxw ctxs 2 32 = pcZ 0x1C10) \/
  (* GF : le processus 2 reprend (0x1C10) ; le consommateur a reçu [msg[i]] *)
  (W2N curp = 2%nat /\ pc = pcZ 0x1C10 /\ q0of qs = [] /\
   ctxw ctxs 0 32 = pcZ 0x2078 /\ ctxw ctxs 0 8 = ZToReg i /\ ctxw ctxs 1 32 = pcZ 0x3068 /\ ctxw ctxs 1 11 = msgw i).

Definition GoodO (k : nat) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
    RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
    USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) /\
    CtxAll (pr_npn imgP) ctxs /\ PmpPc (RiscvMachine.getPc m0) h0 /\
    RiscvMachine.getLog m0 = outlog k /\ Auto k curp ctxs qs m0.

Lemma GoodO_Good2 k s : GoodO k s -> Good2 imgP s.
Proof.
  intros (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & H1 & H2 & H3 & H4 & H5 & H6 & _).
  exists curp, ctxs, qs, R, m0, mc0, h0. exact (conj Hs (conj HD (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 H6))))))).
Qed.

(** ** Le pas abstrait du noyau de l'image : [send], [recv], [yield] *)
Notation stepI := (AbsKernel.step (fun p => W2N (nth p (pr_doms imgP) (bits.of_Z 32 0)))
  (fun e => W2N (nth e (pr_srcs imgP) (bits.of_Z 32 0))) (fun e => W2N (nth e (pr_dsts imgP) (bits.of_Z 32 0))) (pr_capn imgP)).

Lemma img_dom0 : W2N (nth 0 (pr_doms imgP) (bits.of_Z 32 0)) = 0%nat. Proof. vm_compute. reflexivity. Qed.
Lemma img_dom1 : W2N (nth 1 (pr_doms imgP) (bits.of_Z 32 0)) = 1%nat. Proof. vm_compute. reflexivity. Qed.
Lemma img_src0 : W2N (nth 0 (pr_srcs imgP) (bits.of_Z 32 0)) = 0%nat. Proof. vm_compute. reflexivity. Qed.
Lemma img_dst0 : W2N (nth 0 (pr_dsts imgP) (bits.of_Z 32 0)) = 1%nat. Proof. vm_compute. reflexivity. Qed.
Lemma img_capn : pr_capn imgP = 4%nat. Proof. reflexivity. Qed.
Lemma img_npn : pr_npn imgP = 3%nat. Proof. reflexivity. Qed.
Lemma img_nen : pr_nen imgP = 2%nat. Proof. reflexivity. Qed.

Lemma decode_send (E : list word) :
  nth 17 E (bits.of_Z 32 0) = ZToReg 1 -> nth 10 E (bits.of_Z 32 0) = ZToReg 0 ->
  decode E 0 2 = AbsKernel.Act 0 (AbsKernel.Send 0).
Proof. intros H17 H10. unfold decode. cbn [Nat.mul Nat.add]. rewrite H17, H10. vm_compute. reflexivity. Qed.

Lemma decode_recv (E : list word) :
  nth 53 E (bits.of_Z 32 0) = ZToReg 2 -> nth 46 E (bits.of_Z 32 0) = ZToReg 0 ->
  decode E 1 2 = AbsKernel.Act 1 (AbsKernel.Recv 0).
Proof. intros H17 H10. unfold decode. cbn [Nat.mul Nat.add]. rewrite H17, H10. vm_compute. reflexivity. Qed.

Lemma decode_yield (E : list word) p :
  nth (36 * p + 17) E (bits.of_Z 32 0) = ZToReg 0 ->
  decode E p 2 = AbsKernel.Act p (AbsKernel.Compute (fun v => v)).
Proof. intros H17. unfold decode. rewrite H17. vm_compute. reflexivity. Qed.

Lemma agree_send (C' E : list word) (Q' qs : list (list word * list word)) :
  agree_abs 3 2 (absOf C' Q') (stepI (absOf E qs) (AbsKernel.Act 0 (AbsKernel.Send 0))) -> q0of qs = [] ->
  q0of Q' = [nth 11 E (bits.of_Z 32 0)] /\
  (forall q, (q < 3)%nat -> nth (36 * q + 11) C' (bits.of_Z 32 0) = nth (36 * q + 11) E (bits.of_Z 32 0)).
Proof.
  intros (Hl & Hm) Hq. unfold q0of in *. split.
  - pose proof (Hm 0%nat ltac:(lia)) as H. cbv [absOf AbsKernel.step] in H. cbn [AbsKernel.mbox AbsKernel.locals] in H.
    rewrite img_src0, img_dom0, img_capn, Hq in H. cbn in H. exact H.
  - intros q Hq2. pose proof (Hl q Hq2) as H. cbv [absOf AbsKernel.step] in H. cbn [AbsKernel.mbox AbsKernel.locals] in H.
    rewrite img_src0, img_dom0, img_capn, Hq in H. cbn in H. exact H.
Qed.

Lemma agree_recv (C' E : list word) (Q' qs : list (list word * list word)) v :
  agree_abs 3 2 (absOf C' Q') (stepI (absOf E qs) (AbsKernel.Act 1 (AbsKernel.Recv 0))) -> q0of qs = [v] ->
  q0of Q' = [] /\ nth 47 C' (bits.of_Z 32 0) = v /\ nth 11 C' (bits.of_Z 32 0) = nth 11 E (bits.of_Z 32 0).
Proof.
  intros (Hl & Hm) Hq. unfold q0of in *. split; [|split].
  - pose proof (Hm 0%nat ltac:(lia)) as H. cbv [absOf AbsKernel.step] in H. cbn [AbsKernel.mbox AbsKernel.locals] in H.
    rewrite img_dst0, img_dom1, Hq in H. cbn in H. exact H.
  - pose proof (Hl 1%nat ltac:(lia)) as H. cbv [absOf AbsKernel.step] in H. cbn [AbsKernel.mbox AbsKernel.locals] in H.
    rewrite img_dst0, img_dom1, Hq in H. cbn in H. exact H.
  - pose proof (Hl 0%nat ltac:(lia)) as H. cbv [absOf AbsKernel.step] in H. cbn [AbsKernel.mbox AbsKernel.locals] in H.
    rewrite img_dst0, img_dom1, Hq in H. cbn in H. exact H.
Qed.

Lemma agree_yield (C' E : list word) (Q' qs : list (list word * list word)) p :
  agree_abs 3 2 (absOf C' Q') (stepI (absOf E qs) (AbsKernel.Act p (AbsKernel.Compute (fun v => v)))) ->
  q0of Q' = q0of qs /\
  (forall q, (q < 3)%nat -> nth (36 * q + 11) C' (bits.of_Z 32 0) = nth (36 * q + 11) E (bits.of_Z 32 0)).
Proof.
  intros (Hl & Hm). unfold q0of. split.
  - exact (Hm 0%nat ltac:(lia)).
  - intros q Hq. pose proof (Hl q Hq) as H. cbv [absOf AbsKernel.step AbsKernel.upd] in H. cbn [AbsKernel.locals] in H.
    destruct (Nat.eqb_spec q p) as [->|]; exact H.
Qed.

(** ** Une trap et l'état atteint après le noyau, en faits sur les contextes *)
Lemma nextw_digest curp ctxs qs R m0 mc0 h0 t s' :
  Dyn imgP curp ctxs qs R m0 mc0 h0 ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  NextW imgP curp ctxs qs t s' ->
  exists r pcE E curp' ctxs' qs' R' m mc h2,
    ValsAt (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) pcE r /\
    (forall x, In x save_regs -> ctxw E (W2N curp) (Z.to_nat x) = getReg r x) /\
    ctxw E (W2N curp) 32 = ZToReg (Z.land (Zmod.unsigned (pcZ pcE)) (-4)) /\
    (forall q i, q <> W2N curp -> (i < 36)%nat -> ctxw E q i = ctxw ctxs q i) /\
    (s' = mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User /\ Dyn imgP curp' ctxs' qs' R' m mc h2 /\
     PmpAny h2 /\ UHi (RiscvMachine.getMem m) /\
     RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) /\
     USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8) /\
     CtxAll (pr_npn imgP) ctxs' /\ PmpPc (RiscvMachine.getPc m) h2) /\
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
  destruct HG as (Hs & HD' & Hpm & Hhi & Hnp & Hu & HC & Hpp & _).
  exists (RiscvMachine.getRegs mu), pcE, (entry_ctxs p (getRegs b_in) h' ctxs), curp', ctxs', qs', R', m, mc, h2.
  refine (conj HV (conj _ (conj _ (conj _ (conj (conj Hs (conj HD' (conj Hpm (conj Hhi (conj Hnp (conj Hu (conj HC Hpp)))))))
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

Lemma In_sr10 : In 10 save_regs. Proof. vm_compute. repeat (try (left; reflexivity); right). Qed.
Lemma In_sr11 : In 11 save_regs. Proof. vm_compute. repeat (try (left; reflexivity); right). Qed.
Lemma In_sr17 : In 17 save_regs. Proof. vm_compute. repeat (try (left; reflexivity); right). Qed.

Lemma nextz_mod k : nextz (Z.of_nat (k mod 20)) = Z.of_nat (S k mod 20).
Proof.
  unfold nextz. rewrite !Nat2Z.inj_mod. change (Z.of_nat 20) with 20. rewrite Nat2Z.inj_succ.
  destruct (Z.eqb_spec (Z.of_nat k mod 20) 19) as [E|E]; Z.div_mod_to_equations; lia.
Qed.

Lemma unsigned_imod k : Zmod.unsigned (ZToReg (Z.of_nat (k mod 20)) : word) = Z.of_nat (k mod 20).
Proof.
  apply unsigned_ZToReg32. pose proof (Nat.mod_upper_bound k 20 ltac:(lia)). lia.
Qed.

Lemma phase_log_not (pc : word) regs lg :
  Utility.reg_eqb pc (pcZ 0x3068) = false -> phase_log pc regs lg = lg.
Proof. intros H. unfold phase_log. rewrite H. reflexivity. Qed.

(** C7 : la mesure d'un bon état, d'après le pc du processus courant : le nombre de phases avant la prochaine écriture
    (D : 1 ; C : 2 ; GB, GF : 3 ; B, F : 4 ; A, E : 5 ; GD : 6).  Le processus 2 a deux sites [ecall] (0x1C04 et 0x1C0C), donc
    trois points de reprise : GB (0x1C00), GD (0x1C08), GF (0x1C10). *)
Definition mu (pc : word) : nat :=
  if Utility.reg_eqb pc (pcZ 0x3068) then 1
  else if Utility.reg_eqb pc (pcZ 0x2078) then 2
  else if Utility.reg_eqb pc (pcZ 0x1C00) then 3
  else if Utility.reg_eqb pc (pcZ 0x1C10) then 3
  else if Utility.reg_eqb pc (pcZ 0x3078) then 4
  else if Utility.reg_eqb pc (pcZ 0x3000) then 4
  else if Utility.reg_eqb pc (pcZ 0x2000) then 5
  else if Utility.reg_eqb pc (pcZ 0x2098) then 5
  else 6.

Definition muS (s : MPrivMachine) : nat := mu (RiscvMachine.getPc (getMachine (mpbase s))).

Lemma mu_bounds pc : (1 <= mu pc <= 6)%nat.
Proof. unfold mu. repeat destruct (Utility.reg_eqb _ _); lia. Qed.

(** ** Le pas de l'automate : de la trap prise depuis [GoodO k] au bon état suivant ; sans écriture, la mesure
    décroît strictement *)
Lemma auto_next k curp ctxs qs R m0 mc0 h0 t s' :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> Auto k curp ctxs qs m0 ->
  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t ->
  logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (outlog k) ->
  NextW imgP curp ctxs qs t s' -> (GoodO k s' /\ (muS s' < mu (RiscvMachine.getPc m0))%nat) \/ GoodO (S k) s'.
Proof.
  intros HD HA HTV Hlog HNW.
  destruct (nextw_digest _ _ _ _ _ _ _ _ _ HD HTV HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HC & Hpp).
  assert (Hlg : RiscvMachine.getLog m = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (outlog k))
    by (rewrite <- Hlog, Hs'; reflexivity).
  destruct HV as (V1 & V2 & V3 & V4 & V5 & V6 & V7).
  unfold Auto in HA. cbv zeta in HA.
  set (pc0 := RiscvMachine.getPc m0) in *. set (rg := RiscvMachine.getRegs m0) in *.
  pose proof (HEs 17 In_sr17) as E17. pose proof (HEs 10 In_sr10) as E10. pose proof (HEs 11 In_sr11) as E11.
  pose proof (HEs 8 In_save_regs_8) as E8.
  pose proof (Hregs 8 In_save_regs_8) as R8. pose proof (Hregs 11 In_sr11) as R11.
  change (Z.to_nat 17) with 17%nat in E17. change (Z.to_nat 10) with 10%nat in E10.
  change (Z.to_nat 11) with 11%nat in E11, R11. change (Z.to_nat 8) with 8%nat in E8, R8.
  Ltac kp Hkeep q j := rewrite (Hkeep q j ltac:(lia) ltac:(lia) ltac:(lia) ltac:(first [left; lia | right; lia])).
  Ltac good Hs' HD' Hpm Hhi Hnp Hu HC Hpp :=
    match goal with |- GoodO _ _ =>
      eexists _, _, _, _, _, _, _;
      refine (conj Hs' (conj HD' (conj Hpm (conj Hhi (conj Hnp (conj Hu (conj HC (conj Hpp (conj _ _))))))))) end.
  (* la mesure décroît : [mu] du pc du processus suivant, lu dans son contexte *)
  Ltac mudec Hs' Hpc0 Hpc Hcur' Hkeep HEo q Hcq :=
    rewrite Hs'; unfold muS; cbn [mpbase getMachine]; rewrite Hpc0, Hpc, Hcur'; kp Hkeep q 32%nat;
    rewrite (HEo q 32%nat ltac:(lia) ltac:(lia)), Hcq; apply Nat.ltb_lt; vm_compute; reflexivity.
  destruct HA as [ (Hc & Hpc0 & Hk & Hq0 & Hc1 & Hc2)
               | [ (Hc & Hpc0 & Hk & Hq0 & Hc0 & Hc8 & Hc2)
               | [ (Hc & Hpc0 & Hq0 & Hc0 & Hc8 & Hc1 & Hc11)
               | [ (Hc & Hpc0 & Hr8 & Hq0 & Hc1 & Hc11 & Hc2)
               | [ (Hc & Hpc0 & Hr11 & Hq0 & Hc0 & Hc8 & Hc2)
               | [ (Hc & Hpc0 & Hq0 & Hc0 & Hc8 & Hc1)
               | [ (Hc & Hpc0 & Hr8 & Hq0 & Hc1 & Hc2)
               | [ (Hc & Hpc0 & Hq0 & Hc0 & Hc8 & Hc2)
               |   (Hc & Hpc0 & Hq0 & Hc0 & Hc8 & Hc1 & Hc11) ] ] ] ] ] ] ] ].
  - (* A -> B : send du producteur *)
    destruct (V1 Hpc0) as (-> & (H17 & _) & (_ & H10 & H11)).
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_send E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
    destruct (agree_send ctxs' E qs' qs Hag Hq0) as (Hq0' & _).
    left. split; cycle 1.
    { mudec Hs' Hpc0 Hpc Hcur' Hkeep HEo 1%nat Hc1. }
    good Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hk, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; left. refine (conj Hcur' (conj _ (conj Hk (conj _ (conj _ (conj _ _)))))).
      * rewrite Hpc, Hcur'. kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)), Hc1. reflexivity.
      * rewrite Hq0'. f_equal. exact (eq_trans E11 H11).
      * rewrite H32, HE32. reflexivity.
      * kp Hkeep 0%nat 8%nat. rewrite E8. rewrite Hk in *. exact (proj1 (proj2 (proj2 (V1 Hpc0)))).
      * kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. reflexivity.
  - (* B -> GB : recv du consommateur *)
    destruct (V4 (or_introl Hpc0)) as (-> & (H17 & _) & (H10 & H11)).
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_recv E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
    destruct (agree_recv ctxs' E qs' qs (msgw 0) Hag Hq0) as (Hq0' & H47 & _).
    left. split; cycle 1.
    { mudec Hs' Hpc0 Hpc Hcur' Hkeep HEo 2%nat Hc2. }
    good Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hk, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; right; left. refine (conj Hcur' (conj _ (conj Hq0' (conj _ (conj _ (conj _ _)))))).
      * rewrite Hpc, Hcur'. kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. reflexivity.
      * kp Hkeep 0%nat 32%nat. rewrite (HEo 0%nat 32%nat ltac:(lia) ltac:(lia)), Hc0. reflexivity.
      * kp Hkeep 0%nat 8%nat. rewrite (HEo 0%nat 8%nat ltac:(lia) ltac:(lia)), Hc8, Hk. reflexivity.
      * rewrite H32, HE32. reflexivity.
      * rewrite Hk. exact H47.
  - (* GB -> C : le processus 2 cède la main *)
    destruct (V6 (or_introl Hpc0)) as (-> & H17). unfold IdleRp in H17.
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 0%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_yield E 2 (eq_trans E17 H17)) in Hag.
    destruct (agree_yield ctxs' E qs' qs 2 Hag) as (Hq0' & Hloc).
    left. split; cycle 1.
    { mudec Hs' Hpc0 Hpc Hcur' Hkeep HEo 0%nat Hc0. }
    good Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; right; right; left. refine (conj Hcur' (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
      * rewrite Hpc, Hcur'. kp Hkeep 0%nat 32%nat. rewrite (HEo 0%nat 32%nat ltac:(lia) ltac:(lia)), Hc0. reflexivity.
      * rewrite R8, Hcur'. kp Hkeep 0%nat 8%nat. rewrite (HEo 0%nat 8%nat ltac:(lia) ltac:(lia)), Hc8. reflexivity.
      * rewrite Hq0'. exact Hq0.
      * kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)), Hc1. reflexivity.
      * exact (eq_trans (Hloc 1%nat ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) Hc11)).
      * rewrite H32, HE32. reflexivity.
  - (* C -> D : yield du producteur *)
    destruct (V2 Hpc0) as (-> & (H17 & _) & (HY & HY11)).
    rewrite Hr8, unsigned_imod in HY.
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_yield E 0 (eq_trans E17 H17)) in Hag.
    destruct (agree_yield ctxs' E qs' qs 0 Hag) as (Hq0' & Hloc).
    left. split; cycle 1.
    { mudec Hs' Hpc0 Hpc Hcur' Hkeep HEo 1%nat Hc1. }
    good Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; right; right; right; left. refine (conj Hcur' (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
      * rewrite Hpc, Hcur'. kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)), Hc1. reflexivity.
      * rewrite R11, Hcur'. exact (eq_trans (Hloc 1%nat ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) Hc11)).
      * rewrite Hq0'. exact Hq0.
      * rewrite H32, HE32. reflexivity.
      * kp Hkeep 0%nat 8%nat. rewrite E8. exact HY.
      * kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. reflexivity.
  - (* D -> GD : écriture sur le port, puis yield du consommateur *)
    destruct (V5 Hpc0) as (-> & (H17 & _) & _).
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_yield E 1 (eq_trans E17 H17)) in Hag.
    destruct (agree_yield ctxs' E qs' qs 1 Hag) as (Hq0' & Hloc).
    right. good Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. unfold phase_log. rewrite reg_eqb_refl32, Hr11. reflexivity.
    + right; right; right; right; right; left. refine (conj Hcur' (conj _ (conj _ (conj _ (conj _ _))))).
      * rewrite Hpc, Hcur'. kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. reflexivity.
      * rewrite Hq0'. exact Hq0.
      * kp Hkeep 0%nat 32%nat. rewrite (HEo 0%nat 32%nat ltac:(lia) ltac:(lia)), Hc0. reflexivity.
      * kp Hkeep 0%nat 8%nat. rewrite (HEo 0%nat 8%nat ltac:(lia) ltac:(lia)), Hc8, nextz_mod. reflexivity.
      * rewrite H32, HE32. reflexivity.
  - (* GD -> E : le processus 2 cède la main (second [ecall]) *)
    destruct (V7 Hpc0) as (-> & H17). unfold IdleRp in H17.
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 0%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_yield E 2 (eq_trans E17 H17)) in Hag.
    destruct (agree_yield ctxs' E qs' qs 2 Hag) as (Hq0' & Hloc).
    left. split; cycle 1.
    { mudec Hs' Hpc0 Hpc Hcur' Hkeep HEo 0%nat Hc0. }
    good Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; right; right; right; right; right; left. refine (conj Hcur' (conj _ (conj _ (conj _ (conj _ _))))).
      * rewrite Hpc, Hcur'. kp Hkeep 0%nat 32%nat. rewrite (HEo 0%nat 32%nat ltac:(lia) ltac:(lia)), Hc0. reflexivity.
      * rewrite R8, Hcur'. kp Hkeep 0%nat 8%nat. rewrite (HEo 0%nat 8%nat ltac:(lia) ltac:(lia)), Hc8. reflexivity.
      * rewrite Hq0'. exact Hq0.
      * kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)), Hc1. reflexivity.
      * rewrite H32, HE32. reflexivity.
  - (* E -> F : send du producteur *)
    destruct (V3 Hpc0) as (-> & (H17 & _) & HSV).
    unfold SendV in HSV. rewrite Hr8, unsigned_imod in HSV. destruct HSV as (H8 & H10 & H11).
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_send E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
    destruct (agree_send ctxs' E qs' qs Hag Hq0) as (Hq0' & _).
    left. split; cycle 1.
    { mudec Hs' Hpc0 Hpc Hcur' Hkeep HEo 1%nat Hc1. }
    good Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; right; right; right; right; right; right; left. refine (conj Hcur' (conj _ (conj _ (conj _ (conj _ _))))).
      * rewrite Hpc, Hcur'. kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)), Hc1. reflexivity.
      * rewrite Hq0'. f_equal. exact (eq_trans E11 H11).
      * rewrite H32, HE32. reflexivity.
      * kp Hkeep 0%nat 8%nat. rewrite E8. exact H8.
      * kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. reflexivity.
  - (* F -> GF : recv du consommateur *)
    destruct (V4 (or_intror Hpc0)) as (-> & (H17 & _) & (H10 & H11)).
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 2%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_recv E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
    destruct (agree_recv ctxs' E qs' qs _ Hag Hq0) as (Hq0' & H47 & _).
    left. split; cycle 1.
    { mudec Hs' Hpc0 Hpc Hcur' Hkeep HEo 2%nat Hc2. }
    good Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; right; right; right; right; right; right; right. refine (conj Hcur' (conj _ (conj Hq0' (conj _ (conj _ (conj _ _)))))).
      * rewrite Hpc, Hcur'. kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. reflexivity.
      * kp Hkeep 0%nat 32%nat. rewrite (HEo 0%nat 32%nat ltac:(lia) ltac:(lia)), Hc0. reflexivity.
      * kp Hkeep 0%nat 8%nat. rewrite (HEo 0%nat 8%nat ltac:(lia) ltac:(lia)), Hc8. reflexivity.
      * rewrite H32, HE32. reflexivity.
      * exact H47.
  - (* GF -> C : le processus 2 cède la main *)
    destruct (V6 (or_intror Hpc0)) as (-> & H17). unfold IdleRp in H17.
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 0%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_yield E 2 (eq_trans E17 H17)) in Hag.
    destruct (agree_yield ctxs' E qs' qs 2 Hag) as (Hq0' & Hloc).
    left. split; cycle 1.
    { mudec Hs' Hpc0 Hpc Hcur' Hkeep HEo 0%nat Hc0. }
    good Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + rewrite Hlg, Hpc0. apply phase_log_not. vm_compute. reflexivity.
    + right; right; right; left. refine (conj Hcur' (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
      * rewrite Hpc, Hcur'. kp Hkeep 0%nat 32%nat. rewrite (HEo 0%nat 32%nat ltac:(lia) ltac:(lia)), Hc0. reflexivity.
      * rewrite R8, Hcur'. kp Hkeep 0%nat 8%nat. rewrite (HEo 0%nat 8%nat ltac:(lia) ltac:(lia)), Hc8. reflexivity.
      * rewrite Hq0'. exact Hq0.
      * kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)), Hc1. reflexivity.
      * exact (eq_trans (Hloc 1%nat ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) Hc11)).
      * rewrite H32, HE32. reflexivity.
Qed.

Section Step.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** [KChain9.good2_step] avec les témoins : la trap donne les valeurs des registres ([TrapVal]) et le bon état suivant
      est relié à la trap ([NextW]) avec le journal [phase_log]. *)
  Theorem good2_stepW (P : Params) : Stat2 P -> KSafeGWA P ->
    forall curp ctxs qs R m0 mc0 h0,
      Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) ->
      RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) ->
      USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) ->
      CtxAll (pr_npn P) ctxs -> PmpPc (RiscvMachine.getPc m0) h0 ->
      UT (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User)
        (fun t => t.(mpmode) = Machine /\ TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t /\
           RT t (fun s' => logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) /\
                           NextWA P curp ctxs qs t s')).
  Proof.
    intros HS2 HKS curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc.
    pose proof (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof HD as HD0. pose proof HS2 as HS2c.
    destruct HS2 as (HS & Hlo & HR00).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_lo] in Hlo.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & _).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                                  TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                                  TrapVal (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) h0 t)).
    { refine (user_UTRV Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hu s0 _).
      refine (conj (proj1 Hok0) (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    pose proof (UT_RM s0 _ HUT) as HUT'.
    unfold UT in HUT' |- *. eapply runsToNonDet.runsTo_weaken; [exact HUT'|].
    intros t ((HTA & (m & mc & HTS & HR) & HTV) & HRM).
    split; [exact (TrapAny_mode _ _ _ HTA)|]. split; [exact HTV|].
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
    exact (HKS curp ctxs qs R m0 mc0 h0 _ _ t HD0 Hpmp Hctx HPC HTS0 HTA).
  Qed.

  (** Depuis [GoodO k], toute exécution fait une phase utilisateur jusqu'à une trap, puis un cycle du noyau qui atteint
      [GoodO (k + 1)], ou [GoodO k] avec une mesure strictement plus petite (C7). *)
  Theorem goodO_step_m k s : GoodO k s ->
    UT s (fun t => t.(mpmode) = Machine /\
                   RT t (fun s' => (GoodO k s' /\ (muS s' < muS s)%nat) \/ GoodO (S k) s')).
  Proof.
    intros (curp & ctxs & qs & R & m0 & mc0 & h0 & -> & HD & Hpmp & Hhi & Hnpc & Hu & Hctx & Hpcc & Hlog & HA).
    unfold UT. eapply runsToNonDet.runsTo_weaken;
      [exact (good2_stepW imgP (stat2_img E_pcode_ex) ksafeGWA_img curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc)|].
    intros t (Hm & HTV & HRT). split; [exact Hm|].
    unfold RT in *. eapply runsToNonDet.runsTo_weaken; [exact HRT|].
    intros s' (Hl & HN). rewrite Hlog in Hl.
    exact (auto_next k curp ctxs qs R m0 mc0 h0 t s' HD HA HTV Hl (nextwa_w _ _ _ _ _ _ HN)).
  Qed.

  (** Depuis [GoodO k], toute exécution fait une phase utilisateur jusqu'à une trap, puis un cycle du noyau qui atteint
      [GoodO k] ou [GoodO (k + 1)]. *)
  Theorem goodO_step k s : GoodO k s ->
    UT s (fun t => t.(mpmode) = Machine /\ RT t (fun s' => GoodO k s' \/ GoodO (S k) s')).
  Proof.
    intros Hg. unfold UT. eapply runsToNonDet.runsTo_weaken; [exact (goodO_step_m k s Hg)|].
    intros t (Hm & HRT). split; [exact Hm|].
    unfold RT in *. eapply runsToNonDet.runsTo_weaken; [exact HRT|].
    intros s' [(H & _) | H]; [left | right]; exact H.
  Qed.
End Step.

(** ** Le premier bon état, après [boot.s] *)
Require Import KImageHex KImageHex2 KReset processor.KernelBootRT.

(** [KChain10.boot_good2L] avec ses témoins : le processus 0, au pc 0x2000, avec le journal de la machine de reset. *)
Theorem boot_good2_w (P : Params) (mb : RiscvMachine.RiscvMachine) (h : HW) curp ctxs qs R :
  pr_lo P = 0x4000 -> pr_entry P = ZToReg 0x100 -> ZToReg 0x840 = ctx_of (pr_cbase P) (W2N curp) ->
  @hw_okM 32 h -> DynBoot P curp ctxs qs R mb -> UHi (RiscvMachine.getMem mb) -> CtxAll (pr_npn P) ctxs ->
  Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0)) = 0x60 ->
  forall s0, StRet (boot_regs (RiscvMachine.getRegs mb) h) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2,
    s0 = mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User /\ Dyn P curp ctxs qs R m mc h2 /\
    PmpAny h2 /\ UHi (RiscvMachine.getMem m) /\
    RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) /\
    USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8) /\
    CtxAll (pr_npn P) ctxs /\ PmpPc (RiscvMachine.getPc m) h2 /\
    RiscvMachine.getPc m = pcZ 0x2000 /\ RiscvMachine.getLog m = RiscvMachine.getLog mb.
Proof.
  intros Hlo Hentry Hctx Hok DB Hhi Hctxall Hc0 s0 Hs0.
  destruct Hs0 as (Hok1 & m & mc & Hs & Hpc & Hnp' & Hr & Hm & Hx & Hlg).
  destruct m as [r0 p0 n0 m0 x0 l0 t0].
  cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
       RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp', Hr, Hm, Hx, Hlg.
  subst r0 m0 x0 l0.
  destruct (boot_first h) as (Hscr & Htt & _ & Hmode & _ & _).
  assert (Hmode' : decodePrivMode (h_mpp (hboot h)) = User) by exact Hmode.
  rewrite Hmode' in Hs.
  destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbn [pr_lo pr_entry pr_cbase] in Hlo, Hentry, Hctx.
  cbv [DynBoot] in DB.
  destruct DB as (Hl1 & Hl2 & Hcur & Hinv & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0).
  exists (RiscvMachine.mkRiscvMachine (boot_regs (RiscvMachine.getRegs mb) h) p0 n0
            (RiscvMachine.getMem mb) (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) t0), mc, (hfirst h).
  split; [exact Hs|].
  refine (conj _ (conj _ (conj Hhi (conj _ (conj _ (conj Hctxall (conj _ (conj _ eq_refl)))))))).
  - cbv [Dyn].
    refine (conj Hl1 (conj Hl2 (conj Hcur (conj Hinv (conj (conj Hok1 (eq_refl : h_mprv (hfirst h) = 0)) (conj _ (conj _ (conj Hksp (conj HF0 (conj Hsub0
              (conj _ (conj Hvalid0 (conj _ _))))))))))))).
    + rewrite Hentry. exact (eq_sym Htt).
    + rewrite Hscr. exact Hctx.
    + exact (ri_boot_regs _ _ Hregs0).
    + rewrite Hlo. exact (boot_first_pmp (width := 32) h).
    + refine (conj (CtxAll_CtxCfg _ _ Hctxall) (conj (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))) (conj _ _))).
      * rewrite Hc0. reflexivity.
      * rewrite Hlo. lia.
  - left. exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
  - change (n0 = Zmod.add p0 (bits.of_Z 32 4)). rewrite Hpc, Hnp'. reflexivity.
  - cbv [ust UC_img USt3]. left. change (p0 = pcZ 0x2000). rewrite Hpc. reflexivity.
  - unfold PmpPc. cbn [RiscvMachine.getPc]. rewrite Hpc. refine (conj (fun Hl => _) (conj (fun _ => _) (fun Hge => _))).
    + exfalso. vm_compute in Hl. discriminate Hl.
    + reflexivity.
    + exfalso. cbv in Hge. exact (Hge eq_refl).
  - change (p0 = pcZ 0x2000). rewrite Hpc. reflexivity.
Qed.

(** L'état atteint à la fin de [boot.s] depuis une machine de journal vide est [GoodO 0] (état A de l'automate). *)
Theorem boot_goodO (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img R_img mb -> UHi (RiscvMachine.getMem mb) ->
  RiscvMachine.getLog mb = [] ->
  forall s0, StRet (boot_regs (RiscvMachine.getRegs mb) h) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 -> GoodO 0 s0.
Proof.
  intros Hok DB Hhi Hl s0 Hs0.
  assert (Hc : ZToReg 0x840 = ctx_of (pr_cbase imgP) (W2N (Wd 0))) by (vm_compute; reflexivity).
  destruct (boot_good2_w imgP mb h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl Hc Hok DB Hhi ctxs_img_all ctxs_img_cfg0 s0 Hs0)
    as (m & mc & h2 & Hs & HD & H1 & H2 & H3 & H4 & H5 & H6 & Hpc & Hlg).
  exists (Wd 0), ctxs_img, qs_img, R_img, m, mc, h2.
  refine (conj Hs (conj HD (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 (conj _ _))))))))).
  - rewrite Hlg, Hl. reflexivity.
  - left. refine (conj _ (conj Hpc (conj eq_refl (conj _ (conj _ _))))); vm_compute; reflexivity.
Qed.

(** Depuis le reset (pc 0, mode M, CSR valides, registres définis, RAM = l'image, journal vide), toute exécution
    atteint [GoodO 0]. *)
Theorem system_from_reset_O (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  RTs (St (Wd 0) regs img_mem xs_img2 nil h) (GoodO 0).
Proof.
  intros Hok Hregs.
  apply (boot_RT (Hw := eq_refl) (Wd 0) (Wd 0xD8) regs img_mem xs_img2 nil h _ img_CodeAt img_XAt img_CodeAt_stub img_XAt_stub ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  intros s0 Hs0. apply RT_done. destruct (dynboot_hex2 regs Hregs) as (DB & Hhi).
  exact (boot_goodO (mach_img2 regs) h Hok DB Hhi eq_refl s0 Hs0).
Qed.
