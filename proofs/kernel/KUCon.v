(** * Contrat du programme utilisateur.

    Ce que la chaîne du noyau ([KChain8] à [KIsoMem]) suppose du code utilisateur, regroupé en une classe : un invariant de
    reprise [ust] (pc, ra, s0), l'ensemble des [ecall] où il peut s'arrêter [site], et le théorème « de tout état sain,
    toute exécution utilisateur atteint un trap en un [site], avec une mémoire qui ne change que dans la RAM »
    ([user_ut]).  Les autres champs sont les petits faits que le noyau tire de ces deux prédicats : alignement du pc repris,
    le point de reprise après un [ecall], la configuration PMP du processus repris, l'état de démarrage.  Un autre
    programme utilisateur se branche en fournissant ces champs ; [KUConImg] les démontre pour les deux binaires du dépôt. *)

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
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.

Require Import processor.KernelPmpProc processor.KernelUSysR.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Section UCon.
  Local Notation word := (bits 32).
  Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).

  (** La table processus -> routine PMP, lue dans le pc : 0x7C0 sous 0x2000 (processus 2), 0x60 sous 0x3000 (producteur),
      0x9C au-dessus (consommateur). *)
  Definition SnipPc (pc z : Z) : Prop :=
    (pc < 0x2000 -> z = 0x7C0) /\ (0x2000 <= pc < 0x3000 -> z = 0x60) /\ (0x3000 <= pc -> z = 0x9C).

  (** Configuration PMP à poser au retour dans le processus dont le pc repris est [pc]. *)
  Definition PcCfg (cfg pc : word) : Prop := SnipPc (Zmod.unsigned pc) (Zmod.unsigned cfg).

  (** Les états de trap d'un [ecall] en un [site] (même définition que [KernelUSys.TrapAny], le [site] en paramètre). *)
  Definition TrapAnyG (site : Z -> regsT -> Prop) (lg : list LogItem) (h : HW) : MPrivMachine -> Prop :=
    fun t => exists m mc, TrapState h (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h) User) t /\
      exists pcE, RiscvMachine.getPc m = pcZ pcE /\ site pcE (RiscvMachine.getRegs m) /\
        CfgOfPc pcE (h_pmpcfg0 h) /\
        UEnv (h_pmpcfg0 h) (RiscvMachine.getMem m) (RiscvMachine.getXAddrs m) h /\
        RiscvMachine.getLog m = lg.

  Class UCon := mkUCon {
    ust : word -> word -> word -> Prop;
    site : Z -> regsT -> Prop;
    ust_align : forall w r1 r8, ust w r1 r8 -> ZToReg (Z.land (Zmod.unsigned w) (-4)) = w;
    site_ctx : forall pcE r, site pcE r -> ust (Zmod.add (ZToReg pcE : word) (bits.of_Z 32 4)) (getReg r 1) (getReg r 8);
    site_cfg : forall pcE r (cfg : word),
      SnipPc pcE (Zmod.unsigned cfg) -> site pcE r ->
      PcCfg cfg (Zmod.add (ZToReg pcE : word) (bits.of_Z 32 4));
    site_range : forall pcE r, site pcE r -> 0 <= pcE /\ pcE + 4 < 4294967296 /\ Z.land pcE (-4) = pcE;
    ust_init : forall r1 r8, ust (pcZ 0x2000) r1 r8;
    user_ut : (isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c)) -> forall (regs : regsT) pc mem xa lg h,
      UEnv (h_pmpcfg0 h) mem xa h -> PmpPc pc h -> ust pc (getReg regs 1) (getReg regs 8) ->
      UTs (USt pc regs mem xa lg h) (fun t => TrapAnyG site (phase_log pc regs lg) h t /\ TrapRam h mem xa t)
  }.
End UCon.
