(** * J8 / A3 : énoncé final de bouclage pour l'image réelle.

    Instancie [boot_live2] avec les paramètres de [scripts/mk-image.py] ([imgP], voir [KImageStat]). Les hypothèses
    restantes sont : l'existence
    d'une mémoire satisfaisant [Pcode] (témoin de non-vacuité de la disposition), l'état d'amorçage concret
    ([DynBoot], [UHi], [CtxAll], à établir pour le contenu de l'image : plan A2) et le matériel en bon état de marche. *)

Require Import Coq.Lists.List.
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
Require Import KSend KRecv KArr Kernel KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KChain5 KChain6 KChain7.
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
Require Import KImageLayout KImageStat KChain8 KImageBoot KImageEx KSafeImg KImageHex KImageHex2.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

Theorem system_runs (mb : RiscvMachine.RiscvMachine) (h : HW) curp ctxs qs R :
  curp = Wd 0 -> ctxs = ctxs_img -> @hw_okM 32 h ->
  DynBoot imgP curp ctxs qs R mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  forall n, Live imgP n s0.
Proof.
  intros Hcur Hctxs Hok DB Hhi s0 Hs0 n.
  refine (boot_live2 Hled_img imgP mb h curp ctxs qs R (stat2_img E_pcode_ex) ksafe_img eq_refl eq_refl _ Hok DB Hhi _ _ s0 Hs0 n).
  - subst curp. vm_compute. reflexivity.
  - subst ctxs. exact ctxs_img_all.
  - subst curp ctxs. exact ctxs_img_cfg0.
Qed.

(** A4 : de l'état de reset, autant de phases qu'on veut, chacune liée à un pas abstrait [CUser] puis [CTrap]. *)
Theorem system_runs_abs (mb : RiscvMachine.RiscvMachine) (h : HW) curp ctxs qs R :
  curp = Wd 0 -> ctxs = ctxs_img -> @hw_okM 32 h ->
  DynBoot imgP curp ctxs qs R mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (fst (exec_list boot_head (RiscvMachine.getRegs mb) h)) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists cs, forall n, LiveA imgP n cs s0.
Proof.
  intros Hcur Hctxs Hok DB Hhi s0 Hs0.
  refine (boot_liveA Hled_img imgP mb h curp ctxs qs R (stat2_img E_pcode_ex) ksafe_img eq_refl eq_refl _ Hok DB Hhi _ _ s0 Hs0).
  - subst curp. vm_compute. reflexivity.
  - subst ctxs. exact ctxs_img_all.
  - subst curp ctxs. exact ctxs_img_cfg0.
Qed.

(** Les exécutions abstraites ainsi obtenues sont celles de [KIso] : l'isolation concrète s'y applique. *)
Corollary abs_isolation (P : Params) d (csA csB tA tB : CS) asA asB :
  KIso.wf (pr_npn P) (pr_nen P) csA -> KIso.wf (pr_npn P) (pr_nen P) csB ->
  CRun (pr_npn P) (pr_nen P) (pr_capn P) (pr_doms P) (pr_srcs P) (pr_dsts P) csA asA tA ->
  CRun (pr_npn P) (pr_nen P) (pr_capn P) (pr_doms P) (pr_srcs P) (pr_dsts P) csB asB tB ->
  AbsKernel.Related (fun p => W2N (nth p (pr_doms P) (bits.of_Z 32 0))) (fun e => W2N (nth e (pr_srcs P) (bits.of_Z 32 0)))
          (fun e => W2N (nth e (pr_dsts P) (bits.of_Z 32 0))) d asA asB ->
  AbsKernel.eqv_reach (fun p => W2N (nth p (pr_doms P) (bits.of_Z 32 0))) (fun e => W2N (nth e (pr_srcs P) (bits.of_Z 32 0)))
            (fun e => W2N (nth e (pr_dsts P) (bits.of_Z 32 0))) d
            (absOf (cctxs csA) (cqs csA)) (absOf (cctxs csB) (cqs csB)) ->
  (forall p, (p < pr_npn P)%nat -> W2N (nth p (pr_doms P) (bits.of_Z 32 0)) = d ->
     nth (36 * p + 11) (cctxs tA) (bits.of_Z 32 0) = nth (36 * p + 11) (cctxs tB) (bits.of_Z 32 0)) /\
  (forall e, (e < pr_nen P)%nat -> W2N (nth e (pr_dsts P) (bits.of_Z 32 0)) = d ->
     fst (nth e (cqs tA) ([], [])) = fst (nth e (cqs tB) ([], []))).
Proof.
  intros WA WB RA RB Hrel Heqv.
  exact (KIso.isolation_concrete (pr_npn P) (pr_nen P) (pr_capn P) (pr_doms P) (pr_srcs P) (pr_dsts P) d csA csB asA asB tA tB
           WA WB RA RB Hrel Heqv).
Qed.

(** ** A2 (fin) : l'image réelle.

    [img_mem] (KImageHex) est la RAM remplie avec les octets de [program0..3.hex] ; [dynboot_hex] établit pour elle
    l'état d'amorçage ([DynBoot], [UHi]).  Il ne reste donc comme hypothèses que le matériel en bon état ([hw_ok h],
    vrai de tout état de reset dont les CSR sont des mots de 32 bits avec [mepc] aligné et [mpp] dans {U, M}),
    des registres définis, et le fait que l'exécution de [boot.s] mène à [StRet] ([KernelBoot.boot_correct]). *)
Theorem system_runs_hex (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s0, StRet (fst (exec_list boot_head regs h)) img_mem xs_img nil (hboot h) s0 ->
  forall n, Live imgP n s0.
Proof.
  intros Hok Hregs s0 Hs0 n. destruct (dynboot_hex regs Hregs) as (DB & Hhi).
  exact (system_runs (mach_img regs) h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl Hok DB Hhi s0 Hs0 n).
Qed.

Theorem system_runs_abs_hex (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s0, StRet (fst (exec_list boot_head regs h)) img_mem xs_img nil (hboot h) s0 ->
  exists cs, forall n, LiveA imgP n cs s0.
Proof.
  intros Hok Hregs s0 Hs0. destruct (dynboot_hex regs Hregs) as (DB & Hhi).
  exact (system_runs_abs (mach_img regs) h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl Hok DB Hhi s0 Hs0).
Qed.
