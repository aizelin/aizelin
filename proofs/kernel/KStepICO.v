(** * Interruptions, phase 2, (c2) point (2b) : les sites armes (KStepIC/ID/IE/IF/IG) n'ont pas de noeud a pc intermediaire.

    Constat : les six sites qui appellent [UT_PuB_node] ([KStepIC] 132, [KStepID] 254, [KStepIE] 117, [KStepIF] 349 et 428,
    [KStepIG] 396 et 481) sont sous [ArmedHW] ([Hc0 : h_pmpcfg0 h0 = cfgP0]) ; le noeud interrompu [u] verifie
    [PmpPc (pc u) h0], donc [pc u < 0x3000] ([pmppc_P0_lt]) : jamais un [MidPc] (pc 0x306c..0x3048 de la phase du
    consommateur).  Donc [PuO = PuB] en ces noeuds ([PuO_PuB]) : il n'y a pas lieu d'appeler [UT_PuO_cpc] ni de reprendre
    [UT_XSI_TAULQ]/[UT_XSI_TAULHQ] (qui gardent [NoMMIO], vrai sous [cfgP0]).
      [nomid_P0]       : [PmpPc pc h] sous [cfgP0] -> [~ MidPc (unsigned pc)] ;
      [UT_PuO_node_P0] : meme enonce que [UT_PuB_node], conclusion [UT u (PuO h0 u)] : remplacement terme a terme de
                         [HUTpb] aux six sites. *)

Require Import Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Decidable.
Require Import riscv.Spec.Decode riscv.Utility.Words32Naive riscv.Utility.DefaultMemImpl32 riscv.Utility.Monads.
Require Import riscv.Utility.Utility riscv.Spec.Machine.
Require Import riscv.Platform.MetricRiscvMachine.
Require Import Kernel KCompile KChain8 KChain9 KUCon KUConPc KSiteExt KGoodIB KIrqPend KNodeInvL KStepIGO KTrapAnyR KUtRel.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelPhase processor.KernelRT processor.KernelUProd processor.KernelUSys processor.KernelPmpProc.
Require Import riscv.Utility.runsToNonDet.
Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Section ICO.
  Context {UC : UCon} {SE : SiteExt UC}.
  Local Notation Pc u := (RiscvMachine.getPc (getMachine (mpbase u))).

  Lemma nomid_P0 (pc : bits 32) h : PmpPc pc h -> h_pmpcfg0 h = cfgP0 -> ~ MidPc (Zmod.unsigned pc).
  Proof.
    intros Hp Hc Hm. pose proof (pmppc_P0_lt pc h Hp Hc) as Hlt.
    unfold MidPc in Hm. lia.
  Qed.

  Lemma UT_PuO_node_P0 h0 (s0 u : MPrivMachine) :
    h_pmpcfg0 h0 = cfgP0 -> PmpPc (Pc s0) h0 -> PmpPc (Pc u) h0 -> LogSame s0 u ->
    UT u (fun t => mpmode t = Machine /\ TrapAnyG (@site UC) (phase_log (Pc s0) (RiscvMachine.getRegs (getMachine (mpbase s0))) (RiscvMachine.getLog (getMachine (mpbase s0)))) h0 t) ->
    UT u (PuO h0 u).
  Proof.
    intros Hc H0 Hu Hl HUT. pose proof (UT_PuB_node h0 s0 u Hc H0 Hu Hl HUT) as HB.
    unfold UT in *. eapply runsToNonDet.runsTo_weaken; [exact HB|].
    intros t Ht. exact (proj2 (PuO_PuB h0 u (nomid_P0 _ h0 Hu Hc) t) Ht).
  Qed.
End ICO.

Print Assumptions nomid_P0.
Print Assumptions UT_PuO_node_P0.
