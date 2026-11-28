(** * J7 : `UT` de tout état utilisateur « sain » du système à deux programmes.

    [USt3 pc r1 r8] : le point de reprise d'un des deux programmes (départ, reprise après un appel système) avec les
    registres dont il dépend.  [user_UT] : de tout état sain, toute exécution utilisateur est sûre jusqu'à un trap,
    pris à un des quatre [ecall] des programmes, avec les registres et l'environnement attendus ([TrapAny]). *)

From Coq Require Import ZArith List Lia.
Require Import coqutil.Map.Interface.
Require Import riscv.Utility.Utility.
Require Import riscv.Spec.Decode.
Require Import riscv.Spec.Machine.
Require Import riscv.Utility.Encode.
Require Import riscv.Platform.Memory.
Require Import riscv.Platform.RiscvMachine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import riscv.Platform.MinimalMMIO.
Require Import processor.PmpSpec.
Require Import processor.PrivPlatform.
Require Import processor.CsrSpec.
Require Import processor.KernelTrip.
Require Import processor.KernelMem.
Require Import processor.KernelSaves.
Require Import processor.KernelEntry.
Require Import processor.KernelProgs.
Require Import riscv.Platform.MetricLogging.
Require Import riscv.Utility.FreeMonad.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Spec.Primitives.
Require Import riscv.Platform.Run.
Require Import riscv.Platform.MetricMaterializeRiscvProgram.
Require Import riscv.Platform.MaterializeRiscvProgram.
Require Import processor.KernelModel.
Require Import processor.KernelConf2.
Require Import processor.KernelPhase.
Require Import processor.KernelUT.
Require Import processor.KernelUProd.
Require Import processor.KernelUCons processor.KernelPmpProc processor.KernelUIdle.
Import ListNotations.

Local Open Scope Z_scope.

Section Sys.
  Context {BW: Bitwidth 32}.
  Local Notation word := (bits 32).
  Context {Mem: map.map word byte} {Mem_ok: map.ok Mem}.
  Context {Registers: map.map Register word} {Registers_ok: map.ok Registers}.
  Context {mmio_spec: MMIOSpec}.
  Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

  (** Les points de reprise sains : (pc, ra, s0).  Les trois derniers sont ceux du processus 2 (relais à 0x1C00 :
      départ, reprise après le [recv] de 0x1C0C, reprise après le [send] de 0x1C20). *)
  Definition USt3 (pc r1 r8: word) : Prop :=
    pc = pcZ 0x2000 \/
    (pc = pcZ 0x2078 /\ r1 = pcZ 0x2048 /\ exists s, r8 = ZToReg s /\ 0 <= s <= 19) \/
    (pc = pcZ 0x2098 /\ r1 = pcZ 0x206c /\ exists s, r8 = ZToReg s /\ 0 <= s <= 19) \/
    pc = pcZ 0x3000 \/
    (pc = pcZ 0x3068 /\ r1 = pcZ 0x3030) \/
    (pc = pcZ 0x3078 /\ r1 = pcZ 0x304c) \/
    pc = pcZ 0x1C00 \/ pc = pcZ 0x1C10 \/ pc = pcZ 0x1C24.

  (** Les points d'arrêt : adresse de l'[ecall] et registres. *)
  Definition TrapSite (pcE: Z) (r: Registers) : Prop :=
    (pcE = 0x2074 /\ SendRp r) \/ (pcE = 0x2094 /\ YieldRp r) \/
    (pcE = 0x3064 /\ RecvRp r) \/ (pcE = 0x3074 /\ CYieldRp r) \/ (pcE = 0x1C0C /\ RelRecvRp r) \/ (pcE = 0x1C20 /\ exists v, RelSendRp v r).

  (** La table processus -> configuration PMP, lue dans le pc : code du processus 2 sous 0x2000, du producteur sous 0x3000,
      du consommateur au-dessus. *)
  Definition CfgOfPc (pc c: Z) : Prop :=
    (pc < 0x2000 -> c = cfgP2) /\ (0x2000 <= pc < 0x3000 -> c = cfgP0) /\ (0x3000 <= pc -> c = cfgP1).

  Lemma cfgpc2 pc c : pc < 0x2000 -> c = cfgP2 -> CfgOfPc pc c.
  Proof. intros H1 H2. repeat split; intros; first [lia | exact H2]. Qed.
  Lemma cfgpc0 pc c : 0x2000 <= pc < 0x3000 -> c = cfgP0 -> CfgOfPc pc c.
  Proof. intros H1 H2. repeat split; intros; first [lia | exact H2]. Qed.
  Lemma cfgpc1 pc c : 0x3000 <= pc -> c = cfgP1 -> CfgOfPc pc c.
  Proof. intros H1 H2. repeat split; intros; first [lia | exact H2]. Qed.

  (** Les états de trap, le journal valant [lg]. *)
  Definition TrapAny (lg: list LogItem) (h: HW) : MPrivMachine -> Prop :=
    fun t => exists m mc, TrapState h (sP m mc (of_hw h) User) t /\
      exists pcE, m.(RiscvMachine.getPc) = pcZ pcE /\ TrapSite pcE m.(RiscvMachine.getRegs) /\
        CfgOfPc pcE (h_pmpcfg0 h) /\
        UEnv (h_pmpcfg0 h) m.(RiscvMachine.getMem) m.(RiscvMachine.getXAddrs) h /\
        m.(RiscvMachine.getLog) = lg.

  Lemma TrapAt_any pcE Rp E lg h t :
    TrapAt pcE Rp E lg h t -> (forall m x, E m x -> UEnv (h_pmpcfg0 h) m x h) -> (forall r, Rp r -> TrapSite pcE r) ->
    CfgOfPc pcE (h_pmpcfg0 h) -> TrapAny lg h t.
  Proof.
    intros (m & mc & H1 & H2 & H3 & H4 & H5) HE HR Hsc. exists m, mc. refine (conj H1 _).
    exists pcE. refine (conj H2 (conj (HR _ H3) (conj Hsc (conj (HE _ _ H4) H5)))).
  Qed.

  (** Le journal à la trap suivante, depuis le point de reprise [pc] : seule la reprise de [sys_recv] (0x3068) écrit
      sur le port de sortie ([cons_out]). *)
  Definition phase_log (pc: word) (regs: Registers) (lg: list LogItem) : list LogItem :=
    if Utility.reg_eqb pc (pcZ 0x3068) then cons_out (getReg regs 11) lg else lg.

  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** La configuration PMP est celle du programme qui s'exécute : [pmpcfg0] vaut [cfgP2] dans le processus 2 (pc < 0x2000),
      [cfgP0] dans le producteur et [cfgP1] dans le consommateur. *)
  Definition PmpPc (pc: word) (h: HW) : Prop := CfgOfPc (Zmod.unsigned pc) (h_pmpcfg0 h).

  Lemma user_UT regs pc mem xa lg h :
    UEnv (h_pmpcfg0 h) mem xa h -> PmpPc pc h -> USt3 pc (getReg regs 1) (getReg regs 8) ->
    UTs (USt pc regs mem xa lg h) (TrapAny (phase_log pc regs lg) h).
  Proof.
    intros HE (Hp2 & Hp0 & Hp1) H.
    assert (key: forall c, h_pmpcfg0 h = c -> UEnv c mem xa h) by (intros c Hc; rewrite <- Hc; exact HE).
    assert (lift: forall c m x, h_pmpcfg0 h = c -> UEnv c m x h -> UEnv (h_pmpcfg0 h) m x h)
      by (intros c m x Hc HH; rewrite Hc; exact HH).
    assert (Hu: forall v, 0 <= v < 2 ^ 32 -> Zmod.unsigned (pcZ v) = v)
      by (intros v Hv; unfold pcZ; apply unsigned_ZToReg32; exact Hv).
    destruct H as [-> | [(-> & Hra & s & Hs & Hr) | [(-> & Hra & s & Hs & Hr) | [-> | [(-> & Hra) | [(-> & Hra) | [-> | [-> | ->]]]]]]]].
    - assert (Hc0: h_pmpcfg0 h = cfgP0) by (apply Hp0; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (phase_start regs mem xa lg h (key _ Hc0))|].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc0 H) _ _);
      [ (intros r Hr; left; exact (conj eq_refl (proj1 Hr)))
      | apply cfgpc0; [lia | exact Hc0] ].
    - assert (Hc0: h_pmpcfg0 h = cfgP0) by (apply Hp0; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (phase_send_resume regs mem xa lg h s (getReg regs 11) (key _ Hc0) Hra Hs Hr eq_refl)|].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc0 (EqEnv_UEnv _ _ _ _ (key _ Hc0) m x H)) _ _);
      [ (intros r Hr'; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc0; [lia | exact Hc0] ].
    - assert (Hc0: h_pmpcfg0 h = cfgP0) by (apply Hp0; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (phase_yield_resume regs mem xa lg h s (key _ Hc0) Hra Hs Hr)|].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc0 (EqEnv_UEnv _ _ _ _ (key _ Hc0) m x H)) _ _);
      [ (intros r Hr'; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc0; [lia | exact Hc0] ].
    - assert (Hc1: h_pmpcfg0 h = cfgP1) by (apply Hp1; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (cphase_start regs mem xa lg h (key _ Hc1))|].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc1 H) _ _);
      [ (intros r Hr'; right; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc1; [lia | exact Hc1] ].
    - assert (Hc1: h_pmpcfg0 h = cfgP1) by (apply Hp1; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (cphase_after_recv Hled regs mem xa lg h (key _ Hc1) Hra)|].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc1 H) _ _);
      [ (intros r Hr'; right; right; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc1; [lia | exact Hc1] ].
    - assert (Hc1: h_pmpcfg0 h = cfgP1) by (apply Hp1; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (cphase_yield_resume regs mem xa lg h (key _ Hc1) Hra)|].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc1 (EqEnv_UEnv _ _ _ _ (key _ Hc1) m x H)) _ _);
      [ (intros r Hr'; right; right; left; exact (conj eq_refl (proj1 Hr')))
      | apply cfgpc1; [lia | exact Hc1] ].
    - assert (Hc2: h_pmpcfg0 h = cfgP2) by (apply Hp2; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (iphase_start regs mem xa lg h (key _ Hc2))|].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
      [ (intros r Hr'; right; right; right; right; left; exact (conj eq_refl Hr'))
      | apply cfgpc2; [lia | exact Hc2] ].
    - assert (Hc2: h_pmpcfg0 h = cfgP2) by (apply Hp2; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (iphase_resume regs mem xa lg h (key _ Hc2))|].
      intros t Ht. unfold RelAfter in Ht. destruct (Utility.reg_eqb (getReg regs 11) (ZToReg (-1))).
      + refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
        [ (intros r Hr'; right; right; right; right; left; exact (conj eq_refl Hr'))
        | apply cfgpc2; [lia | exact Hc2] ].
      + refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
        [ (intros r Hr'; right; right; right; right; right; exact (conj eq_refl (ex_intro (fun v => RelSendRp v r) _ Hr')))
        | apply cfgpc2; [lia | exact Hc2] ].
    - assert (Hc2: h_pmpcfg0 h = cfgP2) by (apply Hp2; rewrite Hu by lia; lia).
      eapply UTs_weak; [exact (iphase_resume2 regs mem xa lg h (key _ Hc2))|].
      intros t Ht. refine (TrapAt_any _ _ _ _ _ _ Ht (fun m x H => lift _ m x Hc2 (EqEnv_UEnv _ _ _ _ (key _ Hc2) m x H)) _ _);
      [ (intros r Hr'; right; right; right; right; left; exact (conj eq_refl Hr'))
      | apply cfgpc2; [lia | exact Hc2] ].
  Qed.
End Sys.

(** C4a : isolation mémoire concrète.  Sous l'une des deux configurations par processus, tout rangement que la PMP
    laisse passer en mode U tombe dans la région du processus : la pile [0x4000, 0x6000) pour [cfgP0] (producteur), la pile
    [0x6000, 0x8000) et le port de sortie pour [cfgP1] (consommateur) ; jamais dans la pile de l'autre processus, ni
    dans le code, ni dans les données du noyau. *)
Theorem user_store_confined (h: HW) (addr sz: Z) :
  PmpAny h -> 1 <= sz -> pmp_okR (of_hw h) User Store addr sz = true ->
  (h_pmpcfg0 h = cfgP0 /\ 0x4000 <= addr /\ addr + sz <= 0x6000) \/
  (h_pmpcfg0 h = cfgP1 /\ 0x6000 <= addr /\ addr + sz <= 0x10013000).
Proof.
  intros [(C & A0 & A1 & A2 & A3) | [(C & A0 & A1 & A2 & A3) | (C & A0 & A1 & A2 & A3)]] Hsz H.
  - left. refine (conj C _). cbv [pmp_okR of_hw] in H. cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3] in H.
    rewrite A0, A1, A2, A3, C in H. exact (pmp_p0_store_confined addr sz Hsz H).
  - right. refine (conj C _). cbv [pmp_okR of_hw] in H. cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3] in H.
    rewrite A0, A1, A2, A3, C in H. exact (pmp_p1_store_confined addr sz Hsz H).
  - exfalso. cbv [pmp_okR of_hw] in H. cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3] in H.
    rewrite A0, A1, A2, A3, C in H. fold (pmpP cfgP2 User Store addr sz) in H.
    rewrite pmp_p2_store_none in H by exact Hsz. discriminate H.
Qed.

(** C4c : de même, un chargement permis en mode U tombe dans le code ou la pile du processus, et un fetch permis
    dans son code : le code et la pile de l'autre processus ne sont ni lisibles ni exécutables. *)
Theorem user_load_confined (h: HW) (addr sz: Z) :
  PmpAny h -> 1 <= sz -> pmp_okR (of_hw h) User Load addr sz = true ->
  (h_pmpcfg0 h = cfgP0 /\ ((0x2000 <= addr /\ addr + sz <= 0x3000) \/ (0x4000 <= addr /\ addr + sz <= 0x6000))) \/
  (h_pmpcfg0 h = cfgP1 /\ ((0x3000 <= addr /\ addr + sz <= 0x4000) \/ (0x6000 <= addr /\ addr + sz <= 0x10013000))) \/
  (h_pmpcfg0 h = cfgP2 /\ 0x1C00 <= addr /\ addr + sz <= 0x1E00).
Proof.
  intros [(C & A0 & A1 & A2 & A3) | [(C & A0 & A1 & A2 & A3) | (C & A0 & A1 & A2 & A3)]] Hsz H.
  - left. refine (conj C _). cbv [pmp_okR of_hw] in H. cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3] in H.
    rewrite A0, A1, A2, A3, C in H. exact (pmp_p0_load_confined addr sz Hsz H).
  - right; left. refine (conj C _). cbv [pmp_okR of_hw] in H. cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3] in H.
    rewrite A0, A1, A2, A3, C in H. exact (pmp_p1_load_confined addr sz Hsz H).
  - right; right. refine (conj C _). cbv [pmp_okR of_hw] in H. cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3] in H.
    rewrite A0, A1, A2, A3, C in H. exact (pmp_p2_load_confined addr sz Hsz H).
Qed.

Theorem user_fetch_confined (h: HW) (addr: Z) :
  PmpAny h -> pmp_fetchR (of_hw h) User addr = true ->
  (h_pmpcfg0 h = cfgP0 /\ 0x2000 <= addr /\ addr + 4 <= 0x3000) \/
  (h_pmpcfg0 h = cfgP1 /\ 0x3000 <= addr /\ addr + 4 <= 0x4000) \/
  (h_pmpcfg0 h = cfgP2 /\ 0x1C00 <= addr /\ addr + 4 <= 0x1E00).
Proof.
  intros [(C & A0 & A1 & A2 & A3) | [(C & A0 & A1 & A2 & A3) | (C & A0 & A1 & A2 & A3)]] H.
  - left. refine (conj C _). cbv [pmp_fetchR pmp_gate pmp_okR of_hw] in H.
    cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3] in H.
    rewrite A0, A1, A2, A3, C in H. exact (pmp_p0_fetch_confined addr 4 ltac:(lia) H).
  - right; left. refine (conj C _). cbv [pmp_fetchR pmp_gate pmp_okR of_hw] in H.
    cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3] in H.
    rewrite A0, A1, A2, A3, C in H. exact (pmp_p1_fetch_confined addr 4 ltac:(lia) H).
  - right; right. refine (conj C _). cbv [pmp_fetchR pmp_gate pmp_okR of_hw] in H.
    cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3] in H.
    rewrite A0, A1, A2, A3, C in H. exact (pmp_p2_fetch_confined addr 4 ltac:(lia) H).
Qed.
