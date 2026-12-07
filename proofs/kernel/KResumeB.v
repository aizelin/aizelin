(** * Interruptions, phase 2, lot L4 (b5) : la relation de reprise [ResumeRelB] quand le cycle du noyau ramène [p0].

    [Dyn_ctx_load] : un mot du contexte du processus [q] se lit en mémoire dans un état [Dyn].  [Dyn_pmpdyn] : la
    configuration PMP d'un état [Dyn] est celle du processus courant.  [resumeB_of_cycle] : à l'arrivée du cycle, si le
    processus suivant est [p0], l'état d'arrivée reprend l'état interrompu [u] : mêmes valeurs des registres (le
    registre [x2] restauré par le stub de sortie depuis le slot 2 du contexte, [X2Fact]), même pc et même [nextPc], mêmes
    CSR à [C.erase] près (champs gardés par [CsrKeep], PMP fixée par la configuration de [p0]). *)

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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7 KTrapG.
Require Import processor.KernelBoot.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys processor.KernelUserNI processor.KernelUnch processor.KernelUSysR.
Require Import KChain9 KStepIA KIrqCycle KNodeInv KUserAl KNodeInvA KLoopI KSafeGI KTrapAnyR KDynBC KStepIAA KExitCsr KSiteExt KGoodIB.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.
Require Import coqutil.Map.Interface.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import KChain8 KUCon KUtCsr KUtRel KUtRelC KIrqTransport KIrqTransportC KGood2I KSafeGOI KXProg KCfgInj.
Require Import processor.KernelPmpSnip processor.KernelPmpProc.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

(** Un mot du contexte du processus [q], lu en mémoire dans un état [Dyn]. *)
Lemma Dyn_ctx_load (P : Params) curp ctxs qs R (m : RiscvMachine.RiscvMachine) mc h q k :
  Dyn P curp ctxs qs R m mc h -> (q < pr_npn P)%nat -> (k < 36)%nat ->
  Memory.load_Z (RiscvMachine.getMem m) (slot (ctx_of (pr_cbase P) q) (4 * Z.of_nat k)) 4
  = Some (Zmod.unsigned (nth (36 * q + k) ctxs (bits.of_Z 32 0))).
Proof.
  destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbv [Dyn]. cbn [pr_cbase pr_npn].
  intros (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD) Hq Hk.
  eassert (Harr : (array scalar32 (bits.of_Z 32 4) cbase ctxs * ?[R1])%sep (RiscvMachine.getMem m)).
  { unfold Fk, Bker, KArrs in HF0. clear - HF0. use_sep_assumption. ecancel. }
  exact (ctx_load_val cbase ctxs q k _ _ ltac:(rewrite Hl1; lia) Harr).
Qed.

(** La configuration PMP d'un état [Dyn]. *)
Lemma Dyn_pmpdyn (P : Params) curp ctxs qs R (m : RiscvMachine.RiscvMachine) mc h :
  Dyn P curp ctxs qs R m mc h -> PmpDyn (pr_lo P) (pr_npn P) curp ctxs h.
Proof.
  destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbv [Dyn]. cbn [pr_lo pr_npn].
  intros (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HPD). exact HPD.
Qed.

(** Deux CSR dont les champs gardés et la PMP coïncident ont même [C.erase]. *)
Lemma erase_of_keep_pmp (c c' : PrivRegs) :
  CsrKeep c c' -> r_pmpcfg0 c = r_pmpcfg0 c' -> r_pmpaddr0 c = r_pmpaddr0 c' -> r_pmpaddr1 c = r_pmpaddr1 c' ->
  r_pmpaddr2 c = r_pmpaddr2 c' -> r_pmpaddr3 c = r_pmpaddr3 c' -> C.erase c = C.erase c'.
Proof.
  intros (A1 & A2 & A3 & A4 & A5 & A6 & A7) P0 P1 P2 P3 P4. unfold C.erase.
  rewrite A1, A2, A3, A4, A5, A6, A7, P0, P1, P2, P3, P4. reflexivity.
Qed.

(** Deux tables de registres qui s'accordent sur les registres sauvegardés et sur [x2] s'accordent partout. *)
Lemma regagree_of_save (ru rm : @Interface.map.rep Z (bits 32) KCompile.localsL32) (f : Z -> word) :
  (forall r, In r save_regs -> getReg ru r = f r) -> (forall r, In r save_regs -> getReg rm r = f r) ->
  getReg ru 2 = getReg rm 2 -> C.RegAgree ru rm.
Proof.
  intros Hu Hm H2 k.
  destruct (Z_le_dec 1 k) as [H1 | H1]; destruct (Z_le_dec k 31) as [H3 | H3].
  - destruct (Z.eq_dec k 2) as [-> | Hne]; [ exact H2 | ].
    assert (Hin : In k save_regs) by (cbv [save_regs]; cbn [In]; lia).
    rewrite (Hu k Hin), (Hm k Hin). reflexivity.
  - assert (E : (Z.ltb 0 k && Z.ltb k 32)%bool = false) by (apply Bool.andb_false_iff; right; apply Z.ltb_nlt; lia).
    unfold MinimalMMIO.getReg. rewrite E. reflexivity.
  - assert (E : (Z.ltb 0 k && Z.ltb k 32)%bool = false) by (apply Bool.andb_false_iff; left; apply Z.ltb_nlt; lia).
    unfold MinimalMMIO.getReg. rewrite E. reflexivity.
  - assert (E : (Z.ltb 0 k && Z.ltb k 32)%bool = false) by (apply Bool.andb_false_iff; left; apply Z.ltb_nlt; lia).
    unfold MinimalMMIO.getReg. rewrite E. reflexivity.
Qed.

Section ResumeB.
  Context {UC : UCon} {SE : SiteExt UC}.

  (** À l'arrivée du cycle du noyau, si le processus suivant est [p0], l'état d'arrivée reprend l'état interrompu [u]. *)
  Lemma resumeB_of_cycle (P : Params) p0 curp curp' ctxs' qs' R' (m : RiscvMachine.RiscvMachine) mc h2 (u : MPrivMachine) cs0 hu :
    Dyn P curp' ctxs' qs' R' m mc h2 -> (p0 < pr_npn P)%nat -> W2N curp' = p0 ->
    W2N curp' = ((W2N curp + 1) mod pr_npn P)%nat ->
    PendingB p0 ctxs' m u cs0 hu -> CsrKeep (of_hw hu) (of_hw h2) ->
    RiscvMachine.getPc m = ZToReg (Z.land (Zmod.unsigned (nth (36 * W2N curp' + 32) ctxs' (bits.of_Z 32 0))) (-4)) ->
    RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) ->
    (forall r, In r save_regs -> getReg (RiscvMachine.getRegs m) r = nth (36 * W2N curp' + Z.to_nat r) ctxs' (bits.of_Z 32 0)) ->
    X2Fact (pr_cbase P) (pr_npn P) curp (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User) ->
    ResumeRelB u (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User).
  Proof.
    intros HD Hp0 Hw0 Hw1 HPend HCK Hpc Hnpc Hregs HX2.
    pose proof (Dyn_pmpdyn P curp' ctxs' qs' R' m mc h2 HD) as (_ & HA2 & Hcfg2 & _).
    destruct HPend as (Hu & Hcsu & _ & _ & Hpcu & Hregu & Hnpcu & _ & _ & Hpmpu & Hx2u).
    destruct Hpmpu as (Hcfgu & HAu).
    rewrite Hw0 in Hcfg2.
    assert (Hcfg : h_pmpcfg0 hu = h_pmpcfg0 h2) by (rewrite Hcfgu, Hcfg2; reflexivity).
    unfold PmpA in HAu, HA2. destruct HAu as (Au0 & Au1 & Au2 & Au3). destruct HA2 as (Ab0 & Ab1 & Ab2 & Ab3).
    rewrite Hw0 in Hpc, Hregs.
    refine (conj eq_refl (conj _ (conj _ (conj _ _)))).
    - cbn [mpcsrs]. rewrite Hcsu.
      refine (erase_of_keep_pmp _ _ HCK _ _ _ _ _); cbn [r_pmpcfg0 r_pmpaddr0 r_pmpaddr1 r_pmpaddr2 r_pmpaddr3 of_hw];
        first [ exact Hcfg | rewrite ?Au0, ?Au1, ?Au2, ?Au3, ?Ab0, ?Ab1, ?Ab2, ?Ab3, ?Hcfg; reflexivity ].
    - cbn [mpbase getMachine RiscvMachine.getRegs].
      destruct HX2 as (z8 & Hld & Hx2).
      cbn [mpbase getMachine] in Hld, Hx2.
      refine (regagree_of_save _ _ (fun r => nth (36 * p0 + Z.to_nat r) ctxs' (bits.of_Z 32 0)) Hregu _ _).
      + intros r Hr. rewrite (Hregs r Hr). reflexivity.
      + cbn [mpbase getMachine]. rewrite Hx2u. refine (eq_trans _ (eq_sym Hx2)).
        rewrite <- Hw1 in Hld.
        pose proof (Dyn_ctx_load P curp' ctxs' qs' R' m mc h2 (W2N curp') 2 HD ltac:(rewrite Hw0; exact Hp0) ltac:(lia)) as Hl.
        replace (4 * Z.of_nat 2) with 8 in Hl by reflexivity.
        pose proof (eq_trans (eq_sym Hld) Hl) as E. injection E as E.
        rewrite E. rewrite Hw0.
        apply Zmod.unsigned_inj. rewrite (unsigned_int32ToReg (Hw := eq_refl)).
        * reflexivity.
        * match goal with |- 0 <= Zmod.unsigned ?w < _ => exact (bits.unsigned_range (n := 32) w ltac:(lia)) end.
    - cbn [mpbase getMachine]. rewrite Hpcu, Hpc. reflexivity.
    - cbn [mpbase getMachine]. rewrite Hnpcu, Hnpc, Hpcu, Hpc. reflexivity.
  Qed.
End ResumeB.

Print Assumptions resumeB_of_cycle.
