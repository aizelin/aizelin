(** * Interruptions, phase 2, lot L2/L3 : [Dyn] et [UEnv] se transportent par la conformité [BC].

    [Dyn_BC] : si [BC (Kset_of P curp ctxs qs) m0 m'], la mémoire de [m'] porte encore l'empreinte du noyau
    ([frame_transport]), le code exécutable du noyau reste exécutable, les registres restent définis, [ValidB] se
    conserve : [Dyn] vaut pour [m'] avec un reste de mémoire [R'].  [UEnv_of_BC] : l'environnement des deux programmes
    ([UEnv]) à l'état d'arrêt d'une phase reprise, par [UEnv_of_Dyn] sur cet état. *)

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
  processor.KernelEntry processor.KernelExit processor.KernelConf processor.KernelConf2 processor.KernelUserNI processor.KernelPhase processor.KernelUser.
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Utility.runsToNonDet riscv.Spec.Machine riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import coqutil.Map.Interface.
Require Import KChain8.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).

Lemma Dyn_BC (P : Params) curp ctxs qs R m0 mc0 h0 (m' : RiscvMachine.RiscvMachine) (mc' : Platform.MetricLogging.MetricLog) :
  Dyn P curp ctxs qs R m0 mc0 h0 -> BC (Kset_of P curp ctxs qs) m0 m' ->
  exists R', Dyn P curp ctxs qs R' m' mc' h0.
Proof.
  intros HD HB.
  destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbv [Kset_of] in HB. cbv [Dyn] in HD |- *.
  destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
  pose proof HB as (B1 & B2 & B3 & B4 & B5).
  pose proof (frame_transport _ _ _ _ HF0 (fun x Hx => B2 x (or_introl Hx))) as (mQ & HF' & _ & _).
  exists (eq mQ).
  refine (conj Hl1 (conj Hl2 (conj Hcur (conj Hinv (conj Hok0 (conj Hent (conj Hmscr (conj Hksp (conj HF' (conj _ (conj _ (conj _ (conj Hwr HPD))))))))))))).
  - intros x Hx. exact (B4 x (or_intror Hx) (Hsub0 x Hx)).
  - intros r Hr. destruct (Hregs0 r Hr) as [v Hv]. exact (B5 r (ex_intro _ v Hv)).
  - exact (ValidB_BC _ _ _ Hvalid0 HB).
Qed.

Print Assumptions Dyn_BC.

Lemma UHi_BC K (m m' : RiscvMachine.RiscvMachine) :
  UHi (RiscvMachine.getMem m) -> BC K m m' -> UHi (RiscvMachine.getMem m').
Proof.
  intros (Hr & Hl) (B1 & _). destruct B1 as [S1 S2]. split.
  - intros x Hx. specialize (Hr x Hx).
    destruct (map.get (RiscvMachine.getMem m) x) as [v|] eqn:E; [|exfalso; exact (Hr eq_refl)].
    destruct (S1 x v E) as (v2 & Hv2). rewrite Hv2. discriminate.
  - destruct (map.get (RiscvMachine.getMem m') (pcZ 0x1001200c)) as [v2|] eqn:E; [|reflexivity].
    destruct (S2 _ v2 E) as (v1 & Hv1). rewrite Hl in Hv1. discriminate.
Qed.

Lemma UEnv_of_BC (P : Params) curp ctxs qs R m0 mc0 h0 (m' : RiscvMachine.RiscvMachine) :
  Stat2 P -> Dyn P curp ctxs qs R m0 mc0 h0 -> UHi (RiscvMachine.getMem m0) ->
  BC (Kset_of P curp ctxs qs) m0 m' ->
  UEnv (h_pmpcfg0 h0) (RiscvMachine.getMem m') (RiscvMachine.getXAddrs m') h0.
Proof.
  intros HS HD Hhi HB.
  destruct (Dyn_BC P curp ctxs qs R m0 mc0 h0 m' mc0 HD HB) as [R' HD'].
  exact (UEnv_of_Dyn P curp ctxs qs R' m' mc0 h0 HS HD' (UHi_BC _ _ _ Hhi HB)).
Qed.

Print Assumptions UEnv_of_BC.
