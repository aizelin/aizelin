(** * Interruptions, phase 2, lot L2 : un cycle complet dans le pas permissif, interruptions désarmées.

    [good2_step_off] : d'un bon état [s] dont les interruptions sont désarmées ([IrqOffI]), de mémoire image [img_mem]
    et d'adresses exécutables [xs_img2] ([Unch]), toute exécution du pas permissif [XSI] atteint un bon état de même
    nature : la phase utilisateur, qui ne peut prendre aucune interruption ([IrqOffI_not_taken]), s'arrête sur un trap
    ([UT_XSI_TAU]) ; le noyau, sûr et qui désarme de nouveau les interruptions ([KSafeO.KSafeGO]), ramène à un bon état
    ([RT_XSI], avec [MieInv] à l'arrivée du trap, [MieInv_trap]).

    C'est le cas de toutes les phases sauf la première (avant le premier trap, [mtie = 1] au reset) : le tremplin
    exécute [csrw mie, zero] à chaque trap. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine riscv.Platform.MetricLogging.
Require Import KCompile KChain6 KChain8 KChain9 KImageStat KImageEx KImageHex KImageHex2 KReset KFinalC KSafeImg
  KHwMem KHwMie KHwInvI KUserPC KIrqPhase KIrqDrive KUCon KUConImg KSafeO KStepIA.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelPhase processor.KernelUnch
  processor.KernelMie processor.KernelMieRun processor.KernelConf2 processor.KernelConf processor.KernelUserCsr
  processor.KernelUSys processor.KernelUSysR processor.KernelUT processor.KernelProt processor.KernelTrip processor.KernelUProd processor.KernelUCons processor.KernelProgs.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

Section StepI.
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem good2_step_off (P : Params) : Stat2 P -> KSafeGO P ->
    forall s, Good2 P s -> Unch img_mem xs_img2 s -> IrqOffI s ->
      runsTo XSI s (fun s' => Good2 P s' /\ Unch img_mem xs_img2 s' /\ IrqOffI s').
  Proof.
    intros HS2 HKS s Hg HU HO.
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hu & Hctx & Hpcc).
    subst s.
    pose proof (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof HD as HD0. pose proof HS2 as HS2c.
    destruct HS2 as (HS & Hlo & HR00).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_lo] in Hlo.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (HUT : UT s0 (fun t => mpmode t = Machine /\
                  TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t)).
    { refine (UTs_weak _ _ _ (user_ut Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hu) _ s0 _).
      - intros t Ht. exact (conj (TrapAny_mode _ _ _ (proj1 Ht)) (proj1 Ht)).
      - refine (conj (proj1 Hok0) (ex_intro _ m0 (ex_intro _ mc0 _))).
        refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    pose proof (prot_of_range (Hw := eq_refl) (of_hw h0) lo _ Hwr (Hklt curp ctxs qs Hl1 Hl2 Hinv)) as Hprot.
    refine (UT_XSI_TAU _ img_mem xs_img2 s0 h0 _ _ eq_refl eq_refl Hprot HU HUT _ _).
    - intros sl t HPC HTS HTA HUt.
      pose proof (HKS curp ctxs qs R m0 mc0 h0 sl _ t HD0 Hpmp Hctx HPC HTS HTA) as HRT.
      refine (RT_XSI t _ _ HRT HUt (MieInv_trap _ _ _ HTS) _).
      intros t' (Hg & _ & Hoff) HUt' _.
      apply runsToNonDet.runsToDone. exact (conj (Good2L_Good2 _ _ t' Hg) (conj HUt' Hoff)).
    - intros u b Hpc Hun Ht. exfalso.
      destruct Hpc as (_ & Hcs & _).
      refine (IrqOffI_not_taken b u _ Ht).
      destruct HO as (H1 & H2).
      exact (conj (eq_trans (f_equal r_mtie Hcs) H1) (eq_trans (f_equal r_msie Hcs) H2)).
  Qed.
End StepI.

(** Le bon état de l'image, interruptions désarmées, rejoint un bon état de même nature. *)
Definition GoodOff (s : MPrivMachine) : Prop := Good2 imgP s /\ Unch img_mem xs_img2 s /\ IrqOffI s.

Theorem goodOff_step s : GoodOff s -> runsTo XSI s GoodOff.
Proof.
  intros (Hg & HU & HO).
  exact (good2_step_off Hled_img imgP (stat2_img E_pcode_ex) ksafeGO_img s Hg HU HO).
Qed.
