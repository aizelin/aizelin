(** * Interruptions, phase 2, (d-reset) : du reset à [SysInvQ] et [HInvQ].

    [Good2Ar] : [Good2 imgP] avec, pour la décomposition témoin, les CSR armés ([ArmedHW]) et [CfgInj] des contextes
    (l'universelle [ArmedS] ne se tire pas de [boot_good2]).  [good2_pre_armedAr] est [KStepID.good2_pre_armed] avec
    [Good2Ar] ; [boot_good2Ar] recopie [KChain8.boot_good2] ; [sysinvQ_reset] et [hinvQ_reset] en tirent l'invariant
    de l'état de reset. *)
Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import Kernel KCompile KChain4 KChain6 KChain8 KChain9 KImageStat KImageEx KImageHex KImageHex2 KReset KFinalC KSafeImg
  KHwMem KHwMie KHwInvI KUserPC KIrqPhase KIrqDrive KUCon KUConImg KSafeO KStepIA.
Require Import processor.KernelEntry processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr
  processor.KernelUSys processor.KernelUSysR processor.KernelUT processor.KernelProt processor.KernelTrip processor.KernelUProd processor.KernelUCons processor.KernelProgs.
Require Import processor.KernelUserNI processor.KernelPmpSnip processor.KernelPmpProc.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.
Require Import coqutil.Map.Interface.
Require Import KStepI KGood2I KSafeGOI KStepIAA KUtRel KUtRelC KIrqTransportC KTrapAnyR KGoodIB KNodeInv KUserAl KNodeInvA KXProg
  KCfgInj KFrameL4c KSiteExt KExitCsr KResumeB.

Require Import KStepIBn KSafeGI KIrqMem KIrqPhase KIrqPend KNodeInvL KMemU KXsProg KHwInvI KSafeImg KImageStat processor.KernelBoot KSafeO KStepI.
Require Import KStepIB KStepIC KSiteExtImg KHwInv.
Require Import Kami.Syntax Kami.Semantics processor.Consistency KImageLayout KImageBoot KLayout KExist KImageMem KImageWords KFinal KRTEmbedQ KChain9 processor.KernelMT processor.KernelBootRT KHwMem KFinalC KReset processor.KamiRiscv processor.KamiPrivEnd processor.KernelXLe KStepID KChain2 KChain5 KChain7 KIso KConf KLink KEnd KChain KStore KDom KTrapG processor.KernelBoot processor.KernelSaves.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).


Section StepIE.
  Context {UC : UCon} {SE : SiteExt UC}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Definition Good2Ar (P : Params) (s : MPrivMachine) : Prop :=
    exists curp ctxs qs R m0 mc0 h0,
      s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn P curp ctxs qs R m0 mc0 h0 /\
      PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
      RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
      USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) /\
      CtxAll (pr_npn P) ctxs /\ PmpPc (RiscvMachine.getPc m0) h0 /\
      ArmedHW h0 /\ CfgInj (pr_npn P) ctxs.

  Theorem good2_pre_armedAr : Stat2 imgP -> KSafeGO imgP -> KSafeGI imgP ->
    forall s, Good2Ar imgP s -> Unch img_mem xs_img2 s ->
      runsTo XSI s (PreM ((fun s' => GoodOffC s' \/ GoodIO s'))).
  Proof.
    intros HS2 HKO HKI s Hg HU.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hust & Hctx & Hpcc & HArm & Hcfg).
    destruct HArm as (Hc0 & Hmeie0 & Hmtvm0).
    subst s.
    pose proof (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof (prot_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD) as Hprot.
    pose proof (Dyn_hwok imgP curp ctxs qs R m0 mc0 h0 HD) as Hok.
    pose proof (Dyn_pmpdyn imgP curp ctxs qs R m0 mc0 h0 HD) as (Hcurlt & HPmpC).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    set (lg := phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)).
    assert (HUT : UT s0 (fun t => TrapAny lg h0 t /\ TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t)).
    { refine (user_ut Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hust s0 _).
      refine (conj Hok (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    assert (Hnn : NN s0) by exact Hnpc.
    assert (Hal : AlPc s0).
    { pose proof (ust_align _ _ _ Hust) as Ha. unfold AlPc. cbn [mpbase getMachine s0]. rewrite <- Ha.
      exact (al_land4 _). }
    assert (HPP : forall t, (TrapAny lg h0 t /\ TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t) ->
                    mpmode t = Machine /\ exists lg', TrapAny lg' h0 t).
    { intros t (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) (ex_intro (fun lg0 => TrapAny lg0 h0 t) lg HTA)). }
    pose proof (node_pmppc_A _ h0 s0 HPP Hok Hpmp eq_refl eq_refl Hal HUT) as HPc0.
    refine (UT_XSI_TAULQ _ img_mem xs_img2 s0 h0 lg _ _ eq_refl eq_refl Hprot HU Hnn Hal
              (nommio_P0 h0 Hpmp Hc0) (NoLoSt_of_hw h0 Hpmp) HUT _ _ _).
    - intros t (HTA & _) _ _. exact (conj (TrapAny_mode _ _ _ HTA) HTA).
    - intros sl t HPC HTS HTA HPt HUt.
      pose proof (HKO curp ctxs qs R m0 mc0 h0 sl _ t HD Hpmp Hctx HPC HTS HTA) as HRT.
      apply runsToNonDet.runsToDone. refine (conj (TrapAny_mode _ _ _ HTA) _).
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hg & _ & Hoff) HUt' _.
      apply runsToNonDet.runsToDone. left. exact (conj (Good2L_Good2 _ _ t' Hg) (conj HUt' Hoff)).
    - intros u b HUu Hpc Hun Hnn' Hal' Hl Hlo Ht.
      pose proof Hpc as (Hbc & Hcs & Hmd).
      assert (Hcs' : mpcsrs u = of_hw h0) by exact Hcs.
      assert (HPcu : PmpPc (RiscvMachine.getPc (getMachine (mpbase u))) h0).
      { refine (node_pmppc_A _ h0 u HPP Hok Hpmp Hcs' Hmd Hal' HUu). }
      assert (HIO : r_mtvm (mpcsrs u) = 0 /\ runsTo XSI (irq_entry u) (fun s' => GoodOffC s' \/ GoodIO s')).
      {
        refine (irq_obligation (Kset_of imgP curp ctxs qs) s0 (IrqPostG imgP curp ctxs qs u) _ u Hmtvm0 Hpc Hun eq_refl
                  (HKI curp ctxs qs R m0 mc0 h0 u HD Hpmp Hctx Hhi Hpc Hal' HPcu) _).
        intros t HPost HUt HI. apply runsToNonDet.runsToDone. right.
          destruct HPost as (curp' & ctxs' & qs' & R' & m & mc & h2 & Hsf & HD' & Hpmp2 & Hhi2 & Hnpc2 & Hust2 & Hctxi & HPc2 & HAbs & Hcur'
                          & Hpcu & Hregu & Hx2u & Hlog & Hoff & Hfr & Hdom & HW0 & HCKN).
          subst t.
          assert (Hn : (1 < pr_npn imgP)%nat) by (vm_compute; repeat constructor).
          assert (Hne : W2N curp' <> W2N curp).
          { rewrite Hcur'. intros E.
            destruct (Nat.lt_ge_cases (W2N curp + 1) (pr_npn imgP)) as [Hl' | Hge].
            - rewrite Nat.mod_small in E by exact Hl'. lia.
            - assert (Hq : (W2N curp + 1)%nat = pr_npn imgP) by lia. rewrite Hq in E. rewrite Nat.mod_same in E by lia. lia. }
          assert (HCKN' : CsrKeepN (of_hw h0) (of_hw h2)).
          { change (CsrKeepN (mpcsrs u) (of_hw h2)) in HCKN. rewrite Hcs' in HCKN. exact HCKN. }
          pose proof (CsrKeep_cycle _ _ _ (CsrKeep_refl _) Hmeie0 HCKN') as HCK.
          pose proof (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 HCKN')))))) as Hmeie2.
          assert (HUT0 : UT u (fun t0 => mpmode t0 = Machine /\ TrapAny lg h0 t0)).
          { unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact HUu|]. intros t0 (HTA & _). exact (conj (TrapAny_mode _ _ _ HTA) HTA). }
          pose proof (UT_PuB_node h0 s0 u Hc0 HPc0 HPcu Hl HUT0) as HUTpb.
          assert (Hsm : pmpsame (mpcsrs u) (of_hw h0)).
          { rewrite Hcs'. exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))). }
          assert (HXa : forall a, In a (RiscvMachine.getXAddrs (getMachine (mpbase u))) -> Acc (of_hw h0) a -> XProg a).
          { intros a Hin Hacc. exact (xa_acc_prog h0 a Hpmp (proj1 Hun a Hin) Hacc). }
          pose proof (irq_acc_mem_lo curp ctxs qs R m0 mc0 h0 curp' ctxs' qs' R' m mc h2 u HS2 HD Hhi Hpmp HD' Hhi2 Hfr Hdom Hlo) as HM.
          assert (HPmpC' : PmpC (cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs' (bits.of_Z 32 0)))) h0).
          { rewrite (HW0 (W2N curp) Hcurlt). exact HPmpC. }
          refine (conj _ (conj HUt Hoff)). left.
          exists (W2N curp), curp', ctxs', qs', R', m, mc, h2, u, (of_hw h0), h0.
          refine (conj _ (conj Hne (conj (Hust2 Hne) HPc2))).
          refine (conj eq_refl (conj HD' (conj Hpmp2 (conj Hhi2 (conj Hnpc2 (conj Hcurlt (conj Hctxi
                    (conj (CfgInj_W0Same _ _ _ HW0 Hcfg) (conj _ (conj HCK Hmeie2)))))))))).
          refine (conj Hmd (conj Hcs' (conj HUTpb (conj Hsm (conj Hpcu (conj Hregu (conj Hnn' (conj HXa (conj HM (conj HPmpC' Hx2u)))))))))).
      }
      destruct HIO as [Hv Hr]. refine (conj Hv _).
      apply runsToNonDet.runsToDone. exact (conj eq_refl Hr).
  Qed.
  Lemma armed_hfirst h : ArmedHW (hfirst h).
  Proof. unfold ArmedHW, hfirst. cbv [mret_hw hboot of_hw r_meie r_mtvm h_pmpcfg0 cfgP0]. repeat split; vm_compute; reflexivity. Qed.

  Theorem boot_good2Ar (P : Params) (mb : RiscvMachine.RiscvMachine) (h : HW) curp ctxs qs R :
    pr_lo P = 0x4000 -> pr_entry P = ZToReg 0x100 -> ZToReg 0x840 = ctx_of (pr_cbase P) (W2N curp) ->
    @hw_okM 32 h -> DynBoot P curp ctxs qs R mb -> UHi (RiscvMachine.getMem mb) -> CtxAll (pr_npn P) ctxs ->
    Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0)) = 0x60 -> CfgInj (pr_npn P) ctxs ->
    forall s0, StRet (boot_regs (RiscvMachine.getRegs mb) h) (RiscvMachine.getMem mb)
                 (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 -> Good2Ar P s0.
  Proof.
    intros Hlo Hentry Hctx Hok DB Hhi Hctxall Hc0 Hcfg s0 Hs0.
    destruct Hs0 as (Hok1 & m & mc & Hs & Hpc & Hnp' & Hr & Hm & Hx & Hlg).
    destruct m as [r0 p0 n0 m0 x0 l0 t0].
    cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs] in Hpc, Hnp', Hr, Hm, Hx.
    subst r0 m0 x0.
    destruct (boot_first h) as (Hscr & Htt & _ & Hmode & _ & _).
    assert (Hmode' : decodePrivMode (h_mpp (hboot h)) = User) by exact Hmode.
    rewrite Hmode' in Hs.
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbn [pr_lo pr_entry pr_cbase] in Hlo, Hentry, Hctx.
    cbv [DynBoot] in DB.
    destruct DB as (Hl1 & Hl2 & Hcur & Hinv & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0).
    exists curp, ctxs, qs, R, (RiscvMachine.mkRiscvMachine (boot_regs (RiscvMachine.getRegs mb) h) p0 n0
                                 (RiscvMachine.getMem mb) (RiscvMachine.getXAddrs mb) l0 t0), mc, (hfirst h).
    split; [exact Hs|].
    refine (conj _ (conj _ (conj Hhi (conj _ (conj _ (conj Hctxall (conj _ (conj _ Hcfg)))))))).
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
    - cbn [RiscvMachine.getPc]. rewrite Hpc. exact (ust_init _ _).
    - unfold PmpPc. cbn [RiscvMachine.getPc]. rewrite Hpc. refine (conj (fun Hl => _) (conj (fun _ => _) (fun Hge => _))).
      + exfalso. vm_compute in Hl. discriminate Hl.
      + reflexivity.
      + exfalso. cbv in Hge. exact (Hge eq_refl).
    - exact (armed_hfirst h).
  Qed.
End StepIE.

Lemma sysinvQ_armedAr s : Good2Ar imgP s -> Unch img_mem xs_img2 s -> SysInvQ s.
Proof.
  intros Hg HU.
  exact (pre_done _ _ (good2_pre_armedAr Hled_img (stat2_img E_pcode_ex) ksafeGO_img ksafeGI_img s Hg HU)).
Qed.

(** L'état d'arrivée de [boot.s] (après le [mret]) vérifie l'invariant. *)
Theorem boot_sysinvQ (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s0, StRet (boot_regs regs h) img_mem xs_img2 nil (hboot h) s0 -> SysInvQ s0.
Proof.
  intros Hok Hregs s0 Hs0. destruct (dynboot_hex2 regs Hregs) as (DB & Hhi).
  assert (HU : Unch img_mem xs_img2 s0).
  { destruct Hs0 as (_ & m & mc & -> & Hpc & Hnp & Hr & Hm & Hx & Hlg).
    unfold Unch, UnchB. cbn [getMachine mpbase]. rewrite Hm, Hx. split; [intros x Hx'; exact Hx' | intros x _; reflexivity]. }
  refine (sysinvQ_armedAr s0 _ HU).
  refine (boot_good2Ar imgP (mach_img2 regs) h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl _ Hok DB Hhi _ _ ctxs_img_cfginj s0 Hs0).
  - vm_compute. reflexivity.
  - exact ctxs_img_all.
  - exact ctxs_img_cfg0.
Qed.

(** Du reset : [MieR] est la seule hypothèse sur les CSR hors [hw_okM] (le reset de Kami la vérifie). *)
Theorem sysinvQ_reset (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> MieR (of_hw h) Machine -> compiler.regs_initialized.regs_initialized regs ->
  forall s, St (Wd 0) regs img_mem xs_img2 nil h s -> SysInvQ s.
Proof.
  intros Hok Hmie Hregs s Hs.
  assert (HRT : RTs (St (Wd 0) regs img_mem xs_img2 nil h) SysInvQ).
  { apply (boot_RT (Hw := eq_refl) (Wd 0) (Wd 0xD8) regs img_mem xs_img2 nil h _ img_CodeAt img_XAt img_CodeAt_stub img_XAt_stub
             ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    intros s0 Hs0. apply RT_done. exact (boot_sysinvQ h regs Hok Hregs s0 Hs0). }
  assert (HU : Unch img_mem xs_img2 s).
  { destruct Hs as (_ & m & mc & -> & Hpc & Hnp & Hr & Hm & Hx & Hlg).
    unfold Unch, UnchB. cbn [getMachine mpbase]. rewrite Hm, Hx. split; [intros x Hx'; exact Hx' | intros x _; reflexivity]. }
  assert (HM : MieInv s).
  { destruct Hs as (_ & m & mc & -> & _). exact Hmie. }
  refine (RT_XSI s SysInvQ QQ (HRT s Hs) HU HM _).
  intros t Ht _ _. exact Ht.
Qed.

Local Notation kreset := (@s_reset KCompile.localsL32 KCompile.mem32 14 16 img_vec).

Definition s_shadow : MPrivMachine :=
  mkMPrivMachine (mkMetricRiscvMachine (withXAddrs xs_img2 (getMachine (mpbase kreset))) (getMetrics (mpbase kreset)))
                 (mpcsrs kreset) (mpmode kreset).

Lemma xs_img2_kami : incl xs_img2 (kamiXAddrs 14).
Proof.
  intros x Hx. destruct (KHwMie.xs_img2_in x Hx) as (r & Hr & Hb).
  assert (Hlt : Zmod.unsigned x < 12412).
  { cbn in Hr. repeat (destruct Hr as [E|Hr]; [ subst r; cbn [fst snd] in Hb; lia | ]). contradiction. }
  apply alignedXAddrsRange_zero_bound_in.
  assert (E : N.of_nat (instrMemSize 14) = 65536%N) by (vm_compute; reflexivity).
  rewrite E. assert (H16 : (Z.to_N (Zmod.unsigned x) < 65536)%N) by (pose proof (bits.unsigned_range x ltac:(lia)); lia). exact H16.
Qed.

Lemma regs_init_kami : compiler.regs_initialized.regs_initialized (@riscvRegsInit KCompile.localsL32).
Proof.
  intros r Hr. pose proof (riscvRegsInit_sound KCompile.localsL32_ok r Hr) as H.
  destruct (map.get riscvRegsInit r) as [v|]; [exists v; reflexivity | contradiction].
Qed.

Lemma mie_reset : MieR (of_hw h_reset) Machine.
Proof. unfold MieR. cbv [of_hw h_reset]. intros _. split; vm_compute; [reflexivity | intros; reflexivity]. Qed.

Theorem hinvQ_reset : HInvQ kreset.
Proof.
  exists s_shadow. split.
  - split; [ | split; [ reflexivity | split; reflexivity ] ].
    split; [ reflexivity | exact xs_img2_kami ].
  - refine (sysinvQ_reset h_reset riscvRegsInit (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) mie_reset regs_init_kami s_shadow _).
    split; [ exact (conj hw_ok_reset (eq_refl : h_mprv h_reset = 0)) | ].
    eexists _, _. split; [ reflexivity | ].
    cbn [getMachine withXAddrs m_reset RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs RiscvMachine.getLog].
    exact (conj eq_refl (conj eq_refl (conj eq_refl (conj riscvMemInit_img (conj eq_refl eq_refl))))).
Qed.

(** ** Le théorème : le processeur pipeliné, depuis la mise sous tension, avec interruptions armées *)
Lemma Hi1Q : 3 <= 14. Proof. lia. Qed.
Lemma Hi2Q : 14 <= KamiProc.width - 2. Proof. cbv. discriminate. Qed.
Lemma Hm1Q : 2 + 14 <= 16. Proof. lia. Qed.
Lemma Hm2Q : 16 <= KamiProc.width. Proof. cbv. discriminate. Qed.
Lemma Hm3Q : 16 <= 16. Proof. lia. Qed.

Theorem hw_system_Q :
  forall (t : list LabelT) (mFinal : KamiImplMachine),
    Behavior (KamiRiscv.p4mm 14 16 Hi1Q Hi2Q img_vec) mFinal t ->
    exists (t' : list KamiRiscvStep.Event) (s : MPrivMachine),
      KamiLabelSeqR t t' /\ HInvQ s /\ KamiRiscvStep.traces_related t' (RiscvMachine.getLog (getMachine (mpbase s))).
Proof.
  intros t mFinal Hb.
  exact (p4mm_priv_sound 14 16 Hi1Q Hi2Q Hm1Q Hm2Q Hm3Q img_vec KCompile.localsL32_ok KCompile.mem32_ok
           HInvQ hinvQ_reset (fun s Hs b => hinvQ_step s Hs b) t mFinal Hb).
Qed.

Print Assumptions good2_pre_armedAr.
Print Assumptions boot_good2Ar.
Print Assumptions sysinvQ_reset.
Print Assumptions hinvQ_reset.
Print Assumptions hw_system_Q.
