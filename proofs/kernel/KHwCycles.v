(** * T14 lot 5.3 : assemblage final, une trace de [p4mm] écrit un caractère de plus en au plus [9 · 12 (17 + Bk_img)] cycles
    (sur l'image sans interruptions, compilé : 9 · 37 440 = 336 960 ; non compilé sur l'image actuelle).

    [hw_char_cycles] : voir le commentaire du théorème.  « Chargé reste chargé » est démontré ([KamiHwLoaded.loaded_stable]).
    Hypothèses : [Hgap_K] (la propriété matérielle des 9 cycles alignée sur les règles retirantes de Kami : SymbiYosys sur
    le Verilog, à aligner sur [f_retire], docs/t14-borne-cycles.md ; elle ne porte que sur les fenêtres qui commencent à
    partir de [c0], cycle de fin du chargement : la propriété matérielle remet son compteur à zéro tant que [pinit] est
    faux), [Hre0] (l'état [os 0] est atteignable), [Hcyc_mono] et [cyc] (le cycle d'horloge de chaque pas de Kami : T3)
    et le fait que la trace est une exécution de [p4mm] (le matériel, T3/T6).  Ce fichier est tenu à la main (l'ancien
    générateur [scripts/mk-hwcycles.py] est retiré). *)

Require Import Coq.Lists.List Coq.micromega.Lia.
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
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized compiler.GoFlatToRiscv.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import coqutil.Map.OfListWord coqutil.Word.LittleEndianList coqutil.Lift1Prop coqutil.Datatypes.PropSet.
Require Import KImageLayout KImageStat KChain8 KImageBoot KLayout KExist KImageMem KImageEx.
Require Import KImageWords KImageHex KImageHex2 KSafeImg KFinal.
Require Import processor.KernelMT processor.KernelBootRT.
Require Import KReset KRTEmbedQ KChain9.

Open Scope Z_scope.
Local Open Scope list_scope.
Require Import riscv.Utility.runsToNonDet.
Require Import riscv.Platform.FE310ExtSpec riscv.Platform.MetricLogging riscv.Platform.RiscvMachine.
Require Import Kami.Syntax Kami.Semantics.
Require Import processor.KamiRiscv processor.KamiPrivEnd processor.Consistency.
Require Import processor.KernelXLe processor.KernelUnch processor.KernelIrq processor.KernelIrqRun.
Require Import processor.KernelUSysR.
Require Import KHwInv KHwMem KHwIrq KHw KChain10 KOut KHwOut KLive KHwLive.
Require processor.KamiHwProg.

Require Import processor.KernelCount processor.KernelHwSim.
Require processor.KamiHwSim processor.KamiHwLoaded.
Require Import KSafeN KHwSimN KBoundDischarge KBoundSys KImageHex2.


Open Scope Z_scope.
Local Open Scope list_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation M := (free action result).

Lemma xs_step_inv (s0 : MPrivMachine) (mid : MPrivMachine -> Prop) :
  XS s0 mid -> Unch img_mem xs_img2 s0 -> IrqOff s0 ->
  sat_step (run1 RV32IM : M unit) s0 (fun t => mid t /\ Unch img_mem xs_img2 t /\ IrqOff t).
Proof.
  intros H1 HU HI. unfold XS, sat_step in H1.
  pose proof (sat_unch (Hw := eq_refl) img_mem xs_img2 _ s0 _ _ HU H1) as H2.
  pose proof (run1_irq s0 _ (fetchok_of_unch s0 HU) H2) as H3.
  unfold sat_step in *. eapply sat_weaken; [ | | exact H3 ].
  - intros r t ((A & B) & (C1 & C2)). refine (conj A (conj B _)). destruct HI as [I1 I2]. split; [ first [ exact (eq_trans C1 I1) | exact (eq_trans (eq_sym C1) I1) ] | first [ exact (eq_trans C2 I2) | exact (eq_trans (eq_sym C2) I2) ] ].
  - intros t ((A & B) & (C1 & C2)). refine (conj A (conj B _)). destruct HI as [I1 I2]. split; [ first [ exact (eq_trans C1 I1) | exact (eq_trans (eq_sym C1) I1) ] | first [ exact (eq_trans C2 I2) | exact (eq_trans (eq_sym C2) I2) ] ].
Qed.


(** Une borne en pas [XS] depuis un état qui vérifie [Unch] et [IrqOff] les conserve jusqu'à la postcondition. *)
Lemma runsToN_inv n s Q : runsToN XS n s Q -> Unch img_mem xs_img2 s -> IrqOff s ->
  runsToN XS n s (fun u => Q u /\ Unch img_mem xs_img2 u /\ IrqOff u).
Proof.
  intros H. induction H as [n s Q HQ | n s Q mid Hstep Hmid IH]; intros HU HI.
  - apply rtnDone. exact (conj HQ (conj HU HI)).
  - refine (rtnStep _ _ _ _ (fun t => mid t /\ Unch img_mem xs_img2 t /\ IrqOff t) (xs_step_inv s mid Hstep HU HI) _).
    intros s' (Hm & HU' & HI'). exact (IH s' Hm HU' HI').
Qed.

Local Open Scope nat_scope.

Section Final.
  Variables (os us : nat -> RegsT) (ls : nat -> LabelT) (cyc : nat -> nat) (c0 : nat).
  Local Notation P4 := (KamiRiscv.p4mm 14 16 Hi1 Hi2 img_vec).
  Let Hloaded : KamiHwSim.LoadedStable 14 16 Hi1 Hi2 img_vec := processor.KamiHwLoaded.loaded_stable 14 16 Hi1 Hi2 img_vec.
  Hypotheses (Hstep : forall i, Step P4 (os i) (us i) (ls i))
             (Hnext : forall i, os (S i) = FMap.M.union (us i) (os i))
             (Hre0 : Kami.Semantics.reachable (os 0) P4)
             (Hcyc_mono : forall i j, i <= j -> cyc i <= cyc j)
             (Hgap_K : forall c, c0 <= c -> exists j, c <= cyc j /\ cyc j <= c + 8 /\ KamiHwSim.retb (ls j) = true).

  (** Depuis un état [os i] relié à une machine [s] au-dessus d'une machine ombre [s0] bonne ([GoodO k s0]), le
      processeur écrit un caractère de plus avant le cycle [time i + 9 · 12 (17 + Bk_img)] (non compilé sur l'image actuelle) : l'état [os d] est relié à une
      machine au-dessus d'une machine ombre [GoodO (S k)]. *)
  Theorem hw_char_cycles i s s0 k :
    c0 <= KamiHwSim.time cyc i -> KamiHwSim.RR 14 16 Hi1 Hi2 img_vec os i s -> XLeM s0 s -> GoodO k s0 ->
    Unch img_mem xs_img2 s0 -> IrqOff s0 ->
    exists d s', i <= d /\ KamiHwSim.time cyc d <= KamiHwSim.time cyc i + 9 * (12 * (17 + Bk_img)) /\
      KamiHwSim.RR 14 16 Hi1 Hi2 img_vec os d s' /\
      exists u0, XLeM u0 s' /\ GoodO (S k) u0 /\ Unch img_mem xs_img2 u0 /\ IrqOff u0.
  Proof.
    intros Hc HR Hl Hg HU HI.
    pose proof (runsToN_inv _ _ _ (output_char_steps_img k s0 Hg) HU HI) as Hxs.
    pose proof (liveI_evN _ _ _ Hxs s Hl HU HI) as Hps.
    destruct (KamiHwSim.p4mm_cycles_bound 14 16 Hi1 Hi2 Hm1 Hm2 Hm3 img_vec KCompile.localsL32_ok KCompile.mem32_ok
                Hloaded os us ls Hstep Hnext cyc Hcyc_mono c0 Hgap_K _ _ i s Hc HR Hps)
      as (d & s' & H1 & H2 & H3 & u0 & Hl' & (Hg' & HU' & HI')).
    exact (ex_intro _ d (ex_intro _ s' (conj H1 (conj H2 (conj H3 (ex_intro _ u0 (conj Hl' (conj Hg' (conj HU' HI'))))))))).
  Qed.
End Final.
