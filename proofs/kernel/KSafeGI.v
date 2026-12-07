(** * Interruptions, phase 2, lot L2 : la sûreté du noyau pour la branche d'interruption.

    [KSafeGI] est l'analogue de [KSafeO.KSafeGO] pour une interruption prise au nœud [sl] de la phase : depuis
    [PC K s0 sl] (pc aligné, configuration PMP du pc), l'entrée d'interruption [irq_entry sl] mène (cycle du noyau
    [irq_leaf_cycle] de [KIrqOb], puis [KIrqCycle.good2_after_cycle_irq]) à un état [IrqPostG] : bon état d'un autre
    processus, contexte de [curp] portant le pc et les registres de [sl], mémoire de [sl] conservée hors de
    l'empreinte du noyau, même journal, interruptions désarmées. *)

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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7 KTrapG.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import KUCon KUConImg.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR.
Require Import KChain9 KStepIA.
Require Import KIrqCycle KGood2I KNodeInv KUserAl KNodeInvA.
Require Import processor.KernelPmpProc processor.KernelPmpSnip.
Require Import KCfgInj KExitCsr.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).



Lemma ZToReg_unsigned_id (x : word) : ZToReg (Zmod.unsigned x) = x.
Proof. apply Zmod.of_Z_unsigned. Qed.

Lemma regToZ_unsigned_eq (x : word) : regToZ_unsigned x = Zmod.unsigned x.
Proof. reflexivity. Qed.

(** Le code d une interruption a le bit 31 posé. *)
Lemma bit31_irq (r : PrivRegs) : bitSlice (irq_mcause r) 31 32 = 1.
Proof.
  cbv [irq_mcause]. destruct (irq_code_cases r) as [E | E]; rewrite E; vm_compute; reflexivity.
Qed.

(** Une configuration PMP qui est celle du pc (table [CfgOfPc]) et celle du contexte (table [cfg_of_snip]) donne
    la routine du contexte pour ce pc. *)
Lemma CfgOfPc_SnipPc (pc z : Z) : SnipZ z -> CfgOfPc pc (cfg_of_snip z) -> SnipPc pc z.
Proof.
  intros Hz (H1 & H2 & H3). unfold SnipPc.
  assert (Hc : cfgP0 <> cfgP1 /\ cfgP0 <> cfgP2 /\ cfgP1 <> cfgP2) by (cbv [cfgP0 cfgP1 cfgP2]; lia).
  destruct Hc as (Hc01 & Hc02 & Hc12).
  assert (Hz' : (cfg_of_snip z = cfgP0 /\ z = 0x60) \/ (cfg_of_snip z = cfgP1 /\ z = 0x9C) \/ (cfg_of_snip z = cfgP2 /\ z = 0x7C0)).
  { destruct Hz as [-> | [-> | ->] ]; [left | right; left | right; right]; split; reflexivity. }
  destruct Hz' as [ [E ->] | [ [E ->] | [E ->] ] ]; rewrite E in H1, H2, H3;
    (refine (conj _ (conj _ _)); intro Hx;
     first [ lia | (exfalso; pose proof (H1 Hx); lia) | (exfalso; pose proof (H2 Hx); lia) | (exfalso; pose proof (H3 Hx); lia) ]).
Qed.

Lemma PmpPc_PcCfg (npn : nat) (ctxs : list word) (p : nat) (h : HW) (pc : word) :
  CtxCfg npn ctxs -> (p < npn)%nat ->
  h_pmpcfg0 h = cfg_of_snip (Zmod.unsigned (nth (36 * p) ctxs (bits.of_Z 32 0))) ->
  PmpPc pc h -> PcCfg (nth (36 * p) ctxs (bits.of_Z 32 0)) pc.
Proof.
  intros Hcc Hp Hcfg Hpp. unfold PcCfg. apply CfgOfPc_SnipPc; [exact (Hcc p Hp) |].
  rewrite <- Hcfg. exact Hpp.
Qed.

(** [UHi] se conserve le long de [PC] (même domaine mémoire). *)
Lemma UHi_PC (K : word -> Prop) (s s' : MPrivMachine) :
  PC K s s' -> UHi (RiscvMachine.getMem (getMachine (mpbase s))) -> UHi (RiscvMachine.getMem (getMachine (mpbase s'))).
Proof.
  intros (((Hd1 & Hd2) & _) & _) (Hr & Hn). split.
  - intros x Hx. specialize (Hr x Hx).
    destruct (map.get (RiscvMachine.getMem (getMachine (mpbase s))) x) as [v|] eqn:E; [|contradiction (Hr eq_refl)].
    destruct (Hd1 x v E) as (v2 & H2). rewrite H2. discriminate.
  - destruct (map.get (RiscvMachine.getMem (getMachine (mpbase s'))) (pcZ 0x1001200c)) as [v2|] eqn:E; [|reflexivity].
    destruct (Hd2 _ v2 E) as (v1 & H1). rewrite Hn in H1. discriminate.
Qed.

(** La case 32 du contexte de [p] après l entrée de trap est [mepc]. *)
Lemma nth_entry_mepc (p : nat) (regs : @Interface.map.rep Z word KCompile.localsL32) (h : HW) (ctxs : list word) :
  (36 * p + 35 <= length ctxs)%nat ->
  nth (36 * p + 32) (entry_ctxs p regs h ctxs) (bits.of_Z 32 0) = ZToReg (h_mepc h).
Proof.
  intros Hl.
  pose proof (length_saves_save_list p regs ctxs Hl) as Hl1.
  unfold entry_ctxs.
  rewrite nth_setn_other by solve_len2.
  rewrite nth_setn_other by solve_len2.
  apply nth_setn_same. solve_len2.
Qed.

(** La case 2 du contexte de [p] après l entrée de trap est le [x2] (sp) utilisateur : le stub d entrée le range
    (il n est pas dans [save_regs]). *)
Lemma nth_entry_sp (p : nat) (regs : @Interface.map.rep Z word KCompile.localsL32) (h : HW) (ctxs : list word) :
  (36 * p + 35 <= length ctxs)%nat ->
  nth (36 * p + 2) (entry_ctxs p regs h ctxs) (bits.of_Z 32 0) = getReg regs 2.
Proof.
  intros Hl.
  pose proof (length_saves_save_list p regs ctxs Hl) as Hl1.
  unfold entry_ctxs.
  rewrite nth_setn_other by solve_len2.
  rewrite nth_setn_other by solve_len2.
  rewrite nth_setn_other by solve_len2.
  apply nth_setn_same. solve_len2.
Qed.

(** Un cadre de séparation [eq mQ] est conservé tel quel dans la mémoire. *)
Lemma sep_eq_get (A : mem32 -> Prop) (mQ mm : mem32) (x : word) :
  Separation.sep A (eq mQ) mm -> map.get mQ x <> None -> map.get mm x = map.get mQ x.
Proof.
  intros (mp & mq & (Hsp & Hd) & _ & Hq) Hn. subst mq. rewrite Hsp, map.get_putmany_dec.
  destruct (map.get mQ x) as [v|]; [reflexivity | contradiction (Hn eq_refl)].
Qed.

(** Un octet défini de la mémoire d un cadre [eq mQ] hors de [mQ] vient de la partie séparée. *)
Lemma sep_eq_dom (A : mem32 -> Prop) (mQ mm : mem32) (x : word) :
  Separation.sep A (eq mQ) mm -> map.get mm x <> None -> map.get mQ x = None ->
  exists mp v, A mp /\ map.get mp x = Some v.
Proof.
  intros (mp & mq & (Hsp & Hd) & HA & Hq) Hn Hq0. subst mq.
  rewrite Hsp, map.get_putmany_dec, Hq0 in Hn.
  destruct (map.get mp x) as [v|] eqn:E; [ | contradiction (Hn eq_refl) ].
  exists mp, v. exact (conj HA E).
Qed.

Section Gen.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).

  (** L empreinte du noyau (celle de [Fk]) pour les paramètres [P]. *)
  Definition KFoot (P : Params) (curp : word) (ctxs : list word) (qs : list (list word * list word)) (x : word) : Prop :=
    let 'mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo := P in
    footprint_overapprox (Fk pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                            cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn) x.

  (** Après une interruption de [sl] : le cycle du noyau livre un bon état d un autre processus, qui contient dans
      le contexte de [curp] le pc et les registres de [sl], dont la mémoire est celle de [sl] hors de l empreinte du
      noyau, de même journal que [sl], interruptions désarmées. *)
  Definition IrqPostG (P : Params) (curp : word) (ctxs : list word) (qs : list (list word * list word))
    (sl sf : MPrivMachine) : Prop :=
    exists curp' ctxs' qs' R' m mc h2,
      sf = mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User /\ Dyn P curp' ctxs' qs' R' m mc h2 /\
      PmpAny h2 /\ UHi (RiscvMachine.getMem m) /\
      RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) /\
      (W2N curp' <> W2N curp -> USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8)) /\
      CtxAllI (pr_npn P) (W2N curp) ctxs' /\ PmpPc (RiscvMachine.getPc m) h2 /\
      AbsRun P (cs_of curp ctxs qs) (cs_of curp' ctxs' qs') /\
      W2N curp' = ((W2N curp + 1) mod pr_npn P)%nat /\
      RiscvMachine.getPc (getMachine (mpbase sl)) = ZToReg (Z.land (Zmod.unsigned (nth (36 * W2N curp + 32) ctxs' (bits.of_Z 32 0))) (-4)) /\
      (forall r, In r save_regs -> getReg (RiscvMachine.getRegs (getMachine (mpbase sl))) r = nth (36 * W2N curp + Z.to_nat r) ctxs' (bits.of_Z 32 0)) /\
      getReg (RiscvMachine.getRegs (getMachine (mpbase sl))) 2 = nth (36 * W2N curp + 2) ctxs' (bits.of_Z 32 0) /\
      RiscvMachine.getLog m = RiscvMachine.getLog (getMachine (mpbase sl)) /\ IrqOffI sf /\
      (forall x, ~ KFoot P curp ctxs qs x -> map.get (RiscvMachine.getMem (getMachine (mpbase sl))) x <> None ->
         map.get (RiscvMachine.getMem m) x = map.get (RiscvMachine.getMem (getMachine (mpbase sl))) x) /\
      (forall x : word,
         (forall curp2 ctxs2 qs2, length ctxs2 = (36 * pr_npn P)%nat -> length qs2 = pr_nen P ->
            (forall uf, In uf qs2 -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) -> ~ KFoot P curp2 ctxs2 qs2 x) ->
         map.get (RiscvMachine.getMem m) x <> None -> map.get (RiscvMachine.getMem (getMachine (mpbase sl))) x <> None) /\
      W0Same (pr_npn P) ctxs ctxs' /\ CsrKeepN (mpcsrs sl) (mpcsrs sf).

  (** Comme [KSafeGO], pour la branche d interruption : depuis un nœud [sl] de la phase ([PC K], pc aligné,
      [nextPc = pc + 4], configuration PMP du pc), l entrée d interruption rend un état [IrqPostG]. *)
  Definition KSafeGI (P : Params) : Prop :=
    forall curp ctxs qs R m0 mc0 h0 sl,
      Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAll (pr_npn P) ctxs -> UHi (RiscvMachine.getMem m0) ->
      PC (Kset_of P curp ctxs qs) (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
      AlPc sl -> PmpPc (RiscvMachine.getPc (getMachine (mpbase sl))) h0 ->
      RT (irq_entry sl) (IrqPostG P curp ctxs qs sl).

  Section KSafeGI.
    Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.

    Lemma ksafeGI_of_dom (P : Params) : Stat2 P ->
      (forall curp ctxs qs, length ctxs = (36 * pr_npn P)%nat -> length qs = pr_nen P ->
         (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) ->
         Dom S_img (Fk (pr_pf P) (pr_slo P) (pr_shi P)
                      (args8 (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P) (pr_tdst P) (pr_ne P) (pr_cap P))
                      (pr_entry P) (pr_ie P) (pr_it P) (pr_R00 P) (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P)
                      (pr_tdst P) curp ctxs qs (pr_doms P) (pr_srcs P) (pr_dsts P) (pr_npn P) (pr_capn P))) ->
      KSafeGI P.
    Proof.
      intros HS2 Hdomf curp ctxs qs R m0 mc0 h0 sl HD Hpmp Hctx Hhi HPC Hal Hpp.
      pose proof HS2 as HS2c. pose proof HD as HD0. pose proof HPC as HPCk.
      pose proof (proj1 HS2) as HS0.
      destruct HS2 as (HS & Hlo & HR00).
      destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
      cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_npn pr_nen pr_capn pr_pf pr_slo pr_shi pr_cur pr_cbase pr_qbase pr_tdom pr_tsrc
        pr_tdst pr_ne pr_cap pr_doms pr_srcs pr_dsts pr_R00 pr_entry pr_ie pr_it] in Hdomf.
      destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                      & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
      destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
      cbv [Kset_of] in HPC.
      destruct sl as [ [ml mcl] csl mdl ].
      pose proof HPC as HPC0. destruct HPC0 as (_ & Hcs & Hmd). cbn [mpcsrs mpmode] in Hcs, Hmd. subst csl mdl.
      cbn [mpbase getMachine] in Hal, Hpp.
      assert (Hal' : Zmod.unsigned (RiscvMachine.getPc ml) mod 4 = 0) by exact Hal.
      refine (leaf_safe_Q pf shi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
               R slo R00 m0 mc0 h0 entry ie it _ _ _ Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 (proj1 HPD)
               Hok0 Hent Hmscr (Hksp _ Hcur) Hea Her (Hdisj _ Hcur) Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4
               (Hcodefar _ Hcur) Hca Hcb HF0 Hsub0 Hregs0 Hvalid0 HPC (TrapStateG_irq (Hw := eq_refl) h0 ml mcl (proj1 Hok0)) Hpmp
               (fun ctxs' Hl' m Hm k Hk => Hdomf curp ctxs' qs (eq_trans Hl' Hl1) Hl2 Hinv m Hm k Hk) _).
      intros b_in h' mQ Ht HQ1 HQ2 b' sf HK HLk HE.
      pose proof (ExitP_off (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                    curp h' b' sf HE) as HOff.
      (* les CSR et la machine d arrivée de l interruption *)
      pose proof (f_equal mpcsrs Ht) as E0.
      cbv [irq_entry] in E0. cbn [mpcsrs mpbase getMachine getMetrics mpmode RiscvMachine.getPc] in E0.
      rewrite irq_final_hw in E0.
      pose proof (eq_sym E0) as E'.
      assert (Hp0 : h_pmpcfg0 h' = h_pmpcfg0 h0) by exact (f_equal r_pmpcfg0 E').
      assert (Hp1 : h_pmpaddr0 h' = h_pmpaddr0 h0) by exact (f_equal r_pmpaddr0 E').
      assert (Hp2 : h_pmpaddr1 h' = h_pmpaddr1 h0) by exact (f_equal r_pmpaddr1 E').
      assert (Hp3 : h_pmpaddr2 h' = h_pmpaddr2 h0) by exact (f_equal r_pmpaddr2 E').
      assert (Hp4 : h_pmpaddr3 h' = h_pmpaddr3 h0) by exact (f_equal r_pmpaddr3 E').
      assert (Hbase : Z.shiftl (h_mtvec h') (-2) = Z.shiftl (h_mtvec h0) (-2)) by exact (f_equal r_mtvb E').
      assert (Hmpp : h_mpp h' = 0) by exact (f_equal r_mpp E').
      assert (Hme0 : h_mepc h' = Z.land (regToZ_unsigned (RiscvMachine.getPc ml)) (-4)) by exact (f_equal r_mepc E').
      assert (Hme : h_mepc h' = Zmod.unsigned (RiscvMachine.getPc ml)).
      { rewrite Hme0, regToZ_unsigned_eq. exact (KNodeInvA.land_m4 _ Hal'). }
      assert (Hbin0 : exists mcx, b_in = mkMetricRiscvMachine (MinimalMMIO.updatePc (RiscvMachine.withNextPc (ZToReg (r_mtvb (of_hw h0) * 4)) ml)) mcx).
      { pose proof (f_equal mpbase Ht) as E1. cbv [irq_entry] in E1. cbn [mpbase] in E1. eexists. exact (eq_sym E1). }
      destruct Hbin0 as (mcx & Hbin).
      assert (Hmem_in : RiscvMachine.getMem (getMachine b_in) = RiscvMachine.getMem ml) by (destruct ml; rewrite Hbin; reflexivity).
      assert (Hregs_in : RiscvMachine.getRegs (getMachine b_in) = RiscvMachine.getRegs ml) by (destruct ml; rewrite Hbin; reflexivity).
      assert (Hlog_in : RiscvMachine.getLog (getMachine b_in) = RiscvMachine.getLog ml) by (destruct ml; rewrite Hbin; reflexivity).
      assert (Hhi_in : UHi (RiscvMachine.getMem (getMachine b_in))).
      { rewrite Hmem_in. exact (UHi_PC _ _ _ HPCk Hhi). }
      assert (Hcfgm : PcCfg (nth (36 * W2N curp) ctxs (bits.of_Z 32 0)) (ZToReg (h_mepc h'))).
      { rewrite Hme, ZToReg_unsigned_id.
        exact (PmpPc_PcCfg npn ctxs (W2N curp) h0 _ (proj1 HPD) Hcur (proj1 (proj2 (proj2 HPD))) Hpp). }
      assert (Halign : ZToReg (Z.land (Zmod.unsigned (ZToReg (h_mepc h'))) (-4)) = ZToReg (h_mepc h')).
      { rewrite Hme, ZToReg_unsigned_id, (KNodeInvA.land_m4 _ Hal'). exact (ZToReg_unsigned_id _). }
      assert (Hmci : bitSlice (h_mcause h') 31 32 = 1).
      { pose proof (f_equal r_mci E') as E1. cbv [of_hw r_mci] in E1. change (32 - 1) with 31 in E1.
        rewrite E1. cbv [trap_hw_i]. cbn [h_mcause]. exact (bit31_irq _). }
      assert (HQ2' : forall x : word, lo <= Zmod.unsigned x -> map.get (RiscvMachine.getMem (getMachine b_in)) x <> None -> map.get mQ x <> None).
      { intros x Hx Hn. apply (HQ2 x); [|exact Hn].
        intro Hov. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x (or_introl Hov)). change (lo <= Zmod.unsigned x) in Hx. lia. }
      (* le cadre [eq mQ] : mémoire de l arrivée hors de l empreinte *)
      destruct (good_after_cycle_x (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                  curp ctxs qs R m0 mc0 h0 h' (RiscvMachine.getRegs (getMachine b_in)) (eq mQ) b' sf HS0 HD0 Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE)
        as (curp1 & ctxs1 & qs1 & m1 & mc1 & h21 & Hsf1 & HD1 & _).
      cbv [Dyn] in HD1.
      destruct HD1 as (Hl1' & Hl2' & _ & Hinv' & _ & _ & _ & _ & HF1 & _).
      destruct (good2_after_cycle_irq (UC := UC) (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                  curp ctxs qs R m0 mc0 h0 h' b_in b' mQ sf HS2c HD0 Hpmp (CtxAll_CtxAllI _ _ _ Hctx) Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE
                  Hcfgm Halign Hhi_in Hmci HQ1 HQ2')
        as (curp' & ctxs' & qs' & R' & m & mc & h2 & (Hsf & HD' & Hpmp' & Hhi2 & Hnpc & Hust & HCI & Hpp' & Habs) & Hcp & (Hlq & Hag)
            & Hctxs' & Hpc & Hsave & Hcrun).
      assert (Em : m1 = m).
      { pose proof (f_equal (fun s => getMachine (mpbase s)) (eq_trans (eq_sym Hsf1) Hsf)) as E2. exact E2. }
      subst m1.
      assert (Hfr : forall x, map.get mQ x <> None -> map.get (RiscvMachine.getMem m) x = map.get mQ x).
      { intros x Hx. exact (sep_eq_get _ mQ _ x HF1 Hx). }
      assert (Hlogsf : RiscvMachine.getLog m = RiscvMachine.getLog ml).
      { pose proof HE as HE2.
        destruct HE2 as (rr & hh & z1 & z2 & z3 & (_ & ms & mcs & Hsfe & _ & _ & _ & _ & _ & HlS) & _).
        pose proof (f_equal (fun s => RiscvMachine.getLog (getMachine (mpbase s))) (eq_trans (eq_sym Hsf) Hsfe)) as E3.
        cbn in E3. rewrite E3. rewrite HlS, HLk. exact Hlog_in. }
      assert (Hdomhi : forall x : word,
                (forall curp2 ctxs2 qs2, length ctxs2 = (36 * npn)%nat -> length qs2 = nen ->
                   (forall uf, In uf qs2 -> (length (fst uf) + length (snd uf) = capn)%nat) ->
                   ~ footprint_overapprox (Fk pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                       cur cbase qbase tdom tsrc tdst curp2 ctxs2 qs2 doms srcs dsts npn capn) x) ->
                map.get (RiscvMachine.getMem m) x <> None -> map.get (RiscvMachine.getMem ml) x <> None).
      { intros x Hnf Hn.
        destruct (map.get mQ x) as [v|] eqn:Eq.
        - assert (Hq : map.get mQ x <> None) by (rewrite Eq; discriminate).
          rewrite <- Hmem_in, <- (HQ1 x Hq). exact Hq.
        - destruct (sep_eq_dom _ mQ _ x HF1 Hn Eq) as (mp & v & HA & Hv).
          exfalso.
          assert (Hov : footprint_overapprox (Fk pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                          cur cbase qbase tdom tsrc tdst curp1 ctxs1 qs1 doms srcs dsts npn capn) x)
            by (exists mp, v; split; [exact HA | exact Hv]).
          exact (Hnf curp1 ctxs1 qs1 Hl1' Hl2' Hinv' Hov). }
      (* les mots 0 des contextes sont conservés par l entrée de trap *)
      assert (HW0 : W0Same npn ctxs ctxs').
      { rewrite Hctxs'. exact (entry_W0Same npn (W2N curp) (RiscvMachine.getRegs (getMachine b_in)) h' ctxs Hcur Hl1). }
      (* le lien des CSR de départ [h0] et d arrivée : l entrée d interruption donne les champs de [h0] *)
      assert (Hmtvm : bitSlice (h_mtvec h') 0 2 = bitSlice (h_mtvec h0) 0 2) by exact (f_equal r_mtvm E').
      assert (Hmpie : h_mpie h' = h_mie h0) by exact (f_equal r_mpie E').
      assert (Hmsip : h_msip h' = h_msip h0) by exact (f_equal r_msip E').
      assert (Htw : h_tw h' = h_tw h0) by exact (f_equal r_tw E').
      assert (HCK : CsrKeepN (of_hw h0) (mpcsrs sf)).
      { pose proof HE as HE3.
        destruct HE3 as (rr & hh & z1 & z2 & z3 & (Hok1 & ms & mcs & Hsf2 & _) & _ & _ & _ & _ & Hhh & _).
        rewrite Hsf2. cbn [mpcsrs]. rewrite Hhh.
        exact (exit_csr_keepN h0 h' _ _ _ Hmpp Hbase Hmtvm Hmpie Hmsip Htw (proj2 Hok0)). }
      exists curp', ctxs', qs', R', m, mc, h2.
      refine (conj Hsf (conj HD' (conj Hpmp' (conj Hhi2 (conj Hnpc (conj Hust (conj HCI (conj Hpp' (conj Habs (conj Hcp _)))))))))).
      refine (conj _ (conj _ (conj _ (conj Hlogsf (conj HOff (conj _ (conj Hdomhi (conj HW0 HCK)))))))).
      - cbn [mpbase getMachine]. rewrite Hctxs', nth_entry_mepc by (rewrite Hl1; lia).
        rewrite Halign, Hme, ZToReg_unsigned_id. reflexivity.
      - cbn [mpbase getMachine]. intros r Hr. rewrite Hctxs'.
        rewrite (nth_entry_saved (W2N curp) (RiscvMachine.getRegs (getMachine b_in)) h' ctxs r) by (first [ exact Hr | (rewrite Hl1; lia) ]).
        exact (f_equal (fun rg => getReg rg r) (eq_sym Hregs_in)).
      - cbn [mpbase getMachine]. rewrite Hctxs', nth_entry_sp by (rewrite Hl1; lia).
        exact (f_equal (fun rg => getReg rg 2) (eq_sym Hregs_in)).
      - cbn [mpbase getMachine]. intros x Hx Hn.
        assert (Hn' : map.get (RiscvMachine.getMem (getMachine b_in)) x <> None) by (rewrite Hmem_in; exact Hn).
        pose proof (HQ2 x Hx Hn') as Hq.
        exact (eq_trans (Hfr x Hq) (eq_trans (HQ1 x Hq) (f_equal (fun mm => map.get mm x) Hmem_in))).
    Qed.
  End KSafeGI.
End Gen.

Theorem ksafeGI_img : KSafeGI imgP.
Proof.
  refine (ksafeGI_of_dom imgP (stat2_img E_pcode_ex) _).
  intros curp ctxs qs Hl Hlq Hq.
  exact (Fk_dom_img curp ctxs qs Hl Hlq Hq).
Qed.

Print Assumptions ksafeGI_img.
