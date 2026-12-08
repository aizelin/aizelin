(** * Journal de sortie avec producteur repris à un pc de boucle (c2, point (4), étape (ii-b)). *)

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
Require Import KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV.

Local Notation sPP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation ic k := (Z.of_nat (k mod 20)).

(** ** Deux témoins d'une même trap ont mêmes registres et même [mepc] *)
Lemma TrapState_uniq h m mc m' mc' t :
  TrapState h (sPP m mc (of_hw h) User) t -> TrapState h (sPP m' mc' (of_hw h) User) t ->
  RiscvMachine.getRegs m = RiscvMachine.getRegs m' /\
  Z.land (regToZ_unsigned (RiscvMachine.getPc m)) (-4) = Z.land (regToZ_unsigned (RiscvMachine.getPc m')) (-4).
Proof.
  intros (c1 & i1 & a1 & k1 & _ & _ & _ & _ & _ & T1 & _ & _ & G1 & _ & _ & _)
         (c2 & i2 & a2 & k2 & _ & _ & _ & _ & _ & T2 & _ & _ & G2 & _ & _ & _).
  cbn [mpbase getMachine] in G1, G2, T1, T2.
  pose proof (eq_trans (eq_sym T1) T2) as E.
  split.
  - pose proof (f_equal (fun t => RiscvMachine.getRegs (getMachine (mpbase t))) E) as H. cbn in H.
    exact (eq_trans (eq_sym G1) (eq_trans H G2)).
  - pose proof (f_equal (fun t => r_mepc (mpcsrs t)) E) as H. cbv [of_hw trap_hw_i] in H. cbn in H. exact H.
Qed.

(** ** Faits sur les sites du producteur *)
Lemma psite_cases n : psite n = 0x2074 \/ psite n = 0x2094.
Proof.
  unfold psite. match goal with |- context [if ?b then _ else _] => destruct b end; [left | right]; reflexivity.
Qed.

Lemma px8_of_psite n i : psite n = 0x2094 -> px8 n i = nextz i.
Proof.
  unfold psite, px8.
  destruct (Z.leb n 0x2044), (Z.eqb n 0x2070), (Z.eqb n 0x2074), (Z.eqb n 0x206c), (Z.eqb n 0x2098); cbn;
    intros H; first [reflexivity | discriminate H].
Qed.

Lemma ProdPcOK_range n x i : ProdPcOK n x i -> 0x2030 <= n <= 0x2098 /\ 0 <= i <= 19.
Proof.
  intros (Hi & H). split; [|exact Hi].
  destruct H as [(Hn & _) | [(Hn & _) | [(Hn & _) | (Hn & _)] ] ]; lia.
Qed.

Lemma reg_eqb_pcZ_false a b : 0 <= a < 2 ^ 32 -> 0 <= b < 2 ^ 32 -> a <> b -> Utility.reg_eqb (pcZ a) (pcZ b) = false.
Proof.
  intros Ha Hb Hab. cbv [Utility.reg_eqb MkMachineWidth.MachineWidth_XLEN].
  destruct (Zmod.eqb (pcZ a) (pcZ b)) eqn:E; [|reflexivity].
  exfalso. apply (pcZ_neq a b Ha Hb Hab). exact (proj1 (Zmod.eqb_eq _ _) E).
Qed.

Lemma site_match pcE n (r : regsT) :
  Z.land (regToZ_unsigned (pcZ pcE)) (-4) = Z.land (regToZ_unsigned (pcZ (psite n))) (-4) -> TrapSite pcE r ->
  pcE = psite n /\ (psite n = 0x2074 -> SendRp r) /\ (psite n = 0x2094 -> YieldRp r).
Proof.
  intros E HS. destruct (psite_cases n) as [Hq | Hq]; rewrite Hq in E |- *;
  destruct HS as [(-> & Hs) | [(-> & Hs) | [(-> & Hs) | [(-> & Hs) | [(-> & Hs) | (-> & Hs)] ] ] ] ];
  unfold regToZ_unsigned, pcZ in E; rewrite !unsigned_ZToReg32 in E by lia; vm_compute in E;
  first [ (exfalso; lia) | (refine (conj eq_refl (conj _ _)); intro Hc; first [exact Hs | (exfalso; lia)]) ].
Qed.

(** Valeurs des registres à la trap d'un producteur repris au pc [n] avec l'indice [j] *)
Definition PW (n j pcE : Z) (r : regsT) : Prop :=
  pcE = psite n /\ getReg r 8 = ZToReg (px8 n j) /\
  (psite n = 0x2074 -> SendRp r /\ SendV (px8 n j) r) /\ (psite n = 0x2094 -> YieldRp r).

(** Les trois conclusions de [user_ut_cpp_xv] sur la trap, réunies sur un même témoin *)
Lemma pack_trap h0 n j lg t :
  TrapAny lg h0 t -> TrapSx h0 (psite n) (px8 n j) t -> (psite n = 0x2074 -> TrapSV h0 (px8 n j) t) ->
  exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
    PW n j (psite n) (RiscvMachine.getRegs mu).
Proof.
  intros (m1 & mc1 & HS1 & pcE & Hp1 & HSite & _) (m2 & mc2 & HS2 & Hp2 & H8) HV.
  destruct (TrapState_uniq _ _ _ _ _ _ HS1 HS2) as (Hr12 & Hm12).
  rewrite Hp1, Hp2 in Hm12. rewrite Hr12 in HSite.
  destruct (site_match _ _ _ Hm12 HSite) as (Hpe & HSend & HYield).
  exists m2, mc2. refine (conj HS2 (conj Hp2 _)).
  refine (conj eq_refl (conj H8 (conj _ HYield))).
  intros Hq. destruct (HV Hq) as (m3 & mc3 & HS3 & _ & HSV).
  destruct (TrapState_uniq _ _ _ _ _ _ HS3 HS2) as (Hr32 & _).
  rewrite Hr32 in HSV. exact (conj (HSend Hq) HSV).
Qed.

(** ** Les bons états avec producteur courant à un pc de boucle quelconque *)
(** [AutoPC] : le producteur est courant au pc [n] avec l'indice de cycle [j] ; soit il vient de reprendre après son envoi
    (site [yield] 0x2094, file vide, le consommateur a reçu [msg[i]]), soit il est en début de cycle ou prêt à envoyer
    (site [send] 0x2074, file vide, le consommateur attend dans [recv]). *)
Definition AutoPC (k : nat) (curp : word) (ctxs : list word) (qs : list (list word * list word))
  (m0 : RiscvMachine.RiscvMachine) : Prop :=
  exists n j, RiscvMachine.getPc m0 = pcZ n /\ ProdPcOK n (getReg (RiscvMachine.getRegs m0) 8) j /\
    ProdRegsV n (RiscvMachine.getRegs m0) j /\ W2N curp = 0%nat /\ q0of qs = [] /\
    ((psite n = 0x2094 /\ j = ic (S k) /\ q1of qs = [] /\ ctxw ctxs 1 32 = pcZ 0x3068 /\ ctxw ctxs 1 11 = msgw (ic k) /\
      ctxw ctxs 2 32 = pcZ 0x1C10 /\ ctxw ctxs 2 11 = msgw (ic (S k))) \/
     (psite n = 0x2074 /\ px8 n j = ic (S k) /\ q1of qs = [msgw (ic k)] /\ ctxw ctxs 1 32 = pcZ 0x3078 /\
      ctxw ctxs 2 32 = pcZ 0x1C24)).

Definition AutoP k curp ctxs qs m0 : Prop := Auto k curp ctxs qs m0 \/ AutoPC k curp ctxs qs m0.

Definition GoodPC (k : nat) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
    RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
    CtxAll (pr_npn imgP) ctxs /\ PmpPc (RiscvMachine.getPc m0) h0 /\
    RiscvMachine.getLog m0 = outlog k /\ AutoPC k curp ctxs qs m0.

(** [GoodOP k] : [GoodO k] (producteur courant en 0x2000, 0x2078 ou 0x2098), ou [GoodPC k] (producteur courant à un pc de
    boucle quelconque, [ProdPcOK]/[ProdRegsV]). *)
Definition GoodOP (k : nat) (s : MPrivMachine) : Prop := GoodO k s \/ GoodPC k s.

Lemma GoodOP_AutoP k s : GoodOP k s ->
  exists curp ctxs qs R m0 mc0 h0,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\ CtxAll (pr_npn imgP) ctxs /\ PmpPc (RiscvMachine.getPc m0) h0 /\
    RiscvMachine.getLog m0 = outlog k /\ AutoP k curp ctxs qs m0.
Proof.
  intros [(curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8) |
          (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & H1 & H2 & H3 & H5 & H6 & H7 & H8)];
    exists curp, ctxs, qs, R, m0, mc0, h0; refine (conj Hs (conj HD (conj H1 (conj H2 _)))).
  - exact (conj H5 (conj H6 (conj H7 (or_introl H8)))).
  - exact (conj H5 (conj H6 (conj H7 (or_intror H8)))).
Qed.

Lemma nextw_digestW (W : Z -> regsT -> Prop) curp ctxs qs R m0 mc0 h0 t s' :
  Dyn imgP curp ctxs qs R m0 mc0 h0 ->
  (exists mu mcu pcE, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ pcE /\ W pcE (RiscvMachine.getRegs mu)) ->
  NextW imgP curp ctxs qs t s' ->
  exists r pcE E curp' ctxs' qs' R' m mc h2,
    W pcE r /\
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

(** ** Le pas : de la trap d'un producteur courant à un pc de boucle au bon état suivant *)
Lemma autoPC_next k curp ctxs qs R m0 mc0 h0 t s' n j :
  Dyn imgP curp ctxs qs R m0 mc0 h0 -> W2N curp = 0%nat -> q0of qs = [] ->
  ((psite n = 0x2094 /\ j = ic (S k) /\ q1of qs = [] /\ ctxw ctxs 1 32 = pcZ 0x3068 /\ ctxw ctxs 1 11 = msgw (ic k) /\
    ctxw ctxs 2 32 = pcZ 0x1C10 /\ ctxw ctxs 2 11 = msgw (ic (S k))) \/
   (psite n = 0x2074 /\ px8 n j = ic (S k) /\ q1of qs = [msgw (ic k)] /\ ctxw ctxs 1 32 = pcZ 0x3078 /\
    ctxw ctxs 2 32 = pcZ 0x1C24)) ->
  (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
     PW n j (psite n) (RiscvMachine.getRegs mu)) ->
  logOf s' = outlog k -> NextW imgP curp ctxs qs t s' -> GoodO k s' \/ GoodO (S k) s'.
Proof.
  intros HD Hc Hq0 Hcase (mu & mcu & HTS & Hpcu & HPW) Hlog HNW.
  destruct (nextw_digestW (PW n j) curp ctxs qs R m0 mc0 h0 t s' HD
    (ex_intro _ mu (ex_intro _ mcu (ex_intro _ (psite n) (conj HTS (conj Hpcu HPW))))) HNW) as
    (r & pcE & E & curp' & ctxs' & qs' & R' & m & mc & h2 & HV & HEs & HE32 & HEo & HG & Hp & Hq' & Hag & Hkeep & H32 & Hpc & Hregs).
  destruct HG as (Hs' & HD' & Hpm & Hhi & Hnp & Hu & HC & Hpp).
  assert (Hlg : RiscvMachine.getLog m = outlog k) by (rewrite <- Hlog, Hs'; reflexivity).
  destruct HV as (HVp & HV8 & HVs & HVy). subst pcE.
  pose proof (HEs 17 In_sr17) as E17. pose proof (HEs 10 In_sr10) as E10. pose proof (HEs 11 In_sr11) as E11.
  pose proof (HEs 8 In_save_regs_8) as E8.
  pose proof (Hregs 8 In_save_regs_8) as R8. pose proof (Hregs 11 In_sr11) as R11.
  change (Z.to_nat 17) with 17%nat in E17. change (Z.to_nat 10) with 10%nat in E10.
  change (Z.to_nat 11) with 11%nat in E11, R11. change (Z.to_nat 8) with 8%nat in E8, R8.
  destruct Hcase as [ (Hps & Hj & Hq1 & Hc1 & Hc11 & Hc2 & Hc211) | (Hps & Hpx & Hq1 & Hc1 & Hc2) ].
  - (* le producteur reprend après son envoi : yield (0x2094) *)
    destruct (HVy Hps) as (H17 & _).
    pose proof HV8 as HY. rewrite (px8_of_psite n j Hps), Hj in HY.
    rewrite Hps in HE32.
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_yield E 0 (eq_trans E17 H17)) in Hag.
    destruct (agree_yield ctxs' E qs' qs 0 Hag) as (Hq0' & Hq1' & Hloc).
    left. good Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + exact Hlg.
    + right; right; right; right; right; right; right; right; right; right.
      refine (conj Hcur' (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
      * rewrite Hpc, Hcur'. kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)), Hc1. reflexivity.
      * rewrite R11, Hcur'. exact (eq_trans (Hloc 1%nat ltac:(lia)) (eq_trans (HEo 1%nat 11%nat ltac:(lia) ltac:(lia)) Hc11)).
      * rewrite Hq0'. exact Hq0.
      * rewrite Hq1'. exact Hq1.
      * rewrite H32, HE32. reflexivity.
      * kp Hkeep 0%nat 8%nat. rewrite E8, HY. f_equal. exact (nextz_mod (S k)).
      * kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. reflexivity.
      * exact (eq_trans (Hloc 2%nat ltac:(lia)) (eq_trans (HEo 2%nat 11%nat ltac:(lia) ltac:(lia)) Hc211)).
  - (* le producteur envoie : send (0x2074) *)
    destruct (HVs Hps) as ((H17 & _) & HSV). rewrite Hpx in HSV. unfold SendV in HSV. destruct HSV as (H8 & H10 & H11).
    rewrite Hps in HE32.
    rewrite Hc in HEs, HE32, HEo, Hq', Hag, Hkeep, H32, E17, E10, E11, E8.
    assert (Hcur' : W2N curp' = 1%nat) by (rewrite Hq'; reflexivity).
    rewrite (decode_send E (eq_trans E17 H17) (eq_trans E10 H10)) in Hag.
    destruct (agree_send ctxs' E qs' qs Hag Hq0) as (Hq0' & Hq1' & _).
    left. good Hs' HD' Hpm Hhi Hnp Hu HC Hpp.
    + exact Hlg.
    + right; right; right; right; right; right; right; left.
      refine (conj Hcur' (conj _ (conj _ (conj _ (conj _ (conj _ _)))))).
      * rewrite Hpc, Hcur'. kp Hkeep 1%nat 32%nat. rewrite (HEo 1%nat 32%nat ltac:(lia) ltac:(lia)), Hc1. reflexivity.
      * rewrite Hq0'. f_equal. exact (eq_trans E11 H11).
      * rewrite Hq1'. exact Hq1.
      * rewrite H32, HE32. reflexivity.
      * kp Hkeep 0%nat 8%nat. rewrite E8. exact H8.
      * kp Hkeep 2%nat 32%nat. rewrite (HEo 2%nat 32%nat ltac:(lia) ltac:(lia)), Hc2. reflexivity.
Qed.

Section StepP.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** [KOut.good2_stepW] avec une classe [Q] de traps quelconque, fournie par l'appelant dans la postcondition de la phase
      utilisateur (au lieu de [TrapVal] tirée de [user_UTRV]). *)
  Theorem good2_stepQ (P : Params) (Q : MPrivMachine -> Prop) : Stat2 P -> KSafeGWA P ->
    forall curp ctxs qs R m0 mc0 h0,
      Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAll (pr_npn P) ctxs -> PmpPc (RiscvMachine.getPc m0) h0 ->
      UT (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User)
        (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                  TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\ Q t) ->
      UT (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User)
        (fun t => t.(mpmode) = Machine /\ Q t /\
           RT t (fun s' => logOf s' = phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0) /\
                           NextWA P curp ctxs qs t s')).
  Proof.
    intros HS2 HKS curp ctxs qs R m0 mc0 h0 HD Hpmp Hctx Hpcc HUT.
    pose proof HD as HD0. pose proof HS2 as HS2c.
    destruct HS2 as (HS & Hlo & HR00).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_lo] in Hlo.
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
    exact (HKS curp ctxs qs R m0 mc0 h0 _ _ t HD0 Hpmp Hctx HPC HTS0 HTA).
  Qed.

  Theorem goodOP_step k s : GoodOP k s ->
    UT s (fun t => t.(mpmode) = Machine /\ RT t (fun s' => GoodOP k s' \/ GoodOP (S k) s')).
  Proof.
    intros [Hg | Hg].
    - unfold UT. eapply runsToNonDet.runsTo_weaken; [exact (goodO_step Hled k s Hg)|].
      intros t (Hm & HRT). split; [exact Hm|].
      unfold RT in *. eapply runsToNonDet.runsTo_weaken; [exact HRT|].
      intros s' [H | H]; [left; left | right; left]; exact H.
    - destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & -> & HD & Hpmp & Hhi & Hnpc & Hctx & Hpcc & Hlog & HA).
      destruct HA as (n & j & Hpc & HOK & HRV & Hc & Hq0 & Hcase).
      destruct (ProdPcOK_range _ _ _ HOK) as (Hnr & Hjr).
      assert (Hcfg : h_pmpcfg0 h0 = cfgP0).
      { pose proof Hpcc as Hp. unfold PmpPc, CfgOfPc in Hp. destruct Hp as (_ & Hp0 & _). apply Hp0.
        rewrite Hpc. unfold pcZ. rewrite unsigned_ZToReg32 by lia. lia. }
      pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 (stat2_img E_pcode_ex) HD Hhi) as HE0.
      pose proof HD as HD0. cbv [Dyn imgP] in HD0. destruct HD0 as (_ & _ & _ & _ & Hok0 & _).
      assert (Hnot : Utility.reg_eqb (RiscvMachine.getPc m0) (pcZ 0x3068) = false).
      { rewrite Hpc. apply reg_eqb_pcZ_false; lia. }
      set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
      assert (HUst : USt (pcZ n) (RiscvMachine.getRegs m0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                        (RiscvMachine.getLog m0) h0 s0).
      { refine (conj (proj1 Hok0) (ex_intro _ m0 (ex_intro _ mc0 _))).
        refine (conj eq_refl (conj Hpc (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))).
        rewrite Hnpc, Hpc. reflexivity. }
      assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\
                 TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t /\
                 (exists mu mcu, TrapState h0 (sPP mu mcu (of_hw h0) User) t /\ RiscvMachine.getPc mu = pcZ (psite n) /\
                    PW n j (psite n) (RiscvMachine.getRegs mu)))).
      { unfold UT. eapply runsToNonDet.runsTo_weaken;
          [exact (user_ut_cpp_xv (RiscvMachine.getRegs m0) n j (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0)
                    (RiscvMachine.getLog m0) h0 HE0 Hcfg HOK HRV s0 HUst)|].
        intros t (H1 & H2 & H3 & H4). refine (conj _ (conj H2 (pack_trap h0 n j _ t H1 H3 H4))).
        unfold phase_log. rewrite Hnot. exact H1. }
      unfold UT. eapply runsToNonDet.runsTo_weaken;
        [exact (good2_stepQ imgP _ (stat2_img E_pcode_ex) ksafeGWA_img curp ctxs qs R m0 mc0 h0 HD Hpmp Hctx Hpcc HUT)|].
      intros t (Hm & HQ & HRT). split; [exact Hm|].
      unfold RT in *. eapply runsToNonDet.runsTo_weaken; [exact HRT|].
      intros s' (Hl & HN).
      assert (Hl' : logOf s' = outlog k) by (rewrite Hl, (phase_log_not _ _ _ Hnot); exact Hlog).
      destruct (autoPC_next k curp ctxs qs R m0 mc0 h0 t s' n j HD Hc Hq0 Hcase HQ Hl' (nextwa_w _ _ _ _ _ _ HN)) as [H | H];
        [left; left | right; left]; exact H.
  Qed.
End StepP.

Print Assumptions goodOP_step.
Print Assumptions autoPC_next.
