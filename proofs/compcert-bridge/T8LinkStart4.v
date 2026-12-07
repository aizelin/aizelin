(** * T8 (lot a5, EcallLink) : du premier état utilisateur de [Dyn] aux relations de départ de CompCert

    DÉMONTRÉ.  Pour un état [m0] de [Dyn imgP …] (avec [Stat2 imgP] et [UHi]), la mémoire de [m0] vérifie [UEnv]
    ([KChain8.UEnv_of_Dyn]) ; si son [pc] est 0x2000 (resp. 0x3000), [prod_link] (resp. [cons_link]) donne [Rm DomU (reduce m0) m0],
    [Rz (reduce m0)] et, après le crt0, [srel] / [mrel] de l'exécution de [main] ([prod_link_dyn], [cons_link_dyn]).

    NON FAIT : (b) et (c) le long du segment, (d) [Dyn] à l'état concret de l'image. *)
From Coq Require Import ZArith List Lia Bool.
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
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR.

Open Scope Z_scope.

Require Import KChain9 KChain10 KIsoMem KHwInv KImageHex2.
Require Import t8.T8Kernel t8.T8KernelSp t8.T8ExtConf.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
From Coq Require Import ZArith List Lia.
From Stdlib Require Import Zmod.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Utility.Words32Naive.
Require Import t8.T8Validate t8.T8Sim t8.T8Mem t8.T8Ext t8.T8Real.
Require Import compcert.lib.Integers.

Require Import t8.T8Validate t8.T8Sim t8.T8Link t8.T8Mem t8.T8Ext t8.T8Run2 t8.T8Real t8.T8Kernel t8.T8KernelSp t8.T8LinkStart2 t8.T8LinkStart3.
Require Import t8.T8Producer t8.T8Prod t8.T8Consumer t8.T8Cons KChain8 KImageStat.
Require Import compcert.common.Globalenvs compcert.common.Memory.
Local Open Scope Z_scope.

Section LinkDyn.
  Context {mmio_spec : MMIOSpec}.
  Variables (curp : W) (ctxs : list W) (qs : list (list W * list W)) (R : mem32 -> Prop)
            (m0 : RiscvMachine.RiscvMachine) (mc0 : Platform.MetricLogging.MetricLog) (h0 : HW).
  Variable HS2 : Stat2 imgP.
  Variable HD : Dyn imgP curp ctxs qs R m0 mc0 h0.
  Variable Hhi : UHi (RiscvMachine.getMem m0).

  Theorem prod_link_dyn (Hp : Archi.ptr64 = false) (mm : Memory.Mem.mem) (Hmm : Genv.init_mem (T8Prod.prog Hp) = Some mm)
    (Hpc : RiscvMachine.getPc m0 = pcZ 0x2000) :
    Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU (reduce m0) m0 /\ Rz (reduce m0) /\
    T8Sim.step (Auipc 2 16384) (reduce m0) (fun s1 => T8Sim.step (Addi 2 2 0) s1 (fun s2 => T8Sim.step (Jal 1 16) s2 (fun s3 =>
       srel (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) T8Prod.rs0 s3 /\
       mrel (laddr T8Prod.bmain 8216 (T8Producer.code_main Hp) T8Prod.symaddr) mm s3))).
  Proof. exact (prod_link Hp mm Hmm m0 _ _ _ (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) Hpc). Qed.

  Theorem cons_link_dyn (Hp : Archi.ptr64 = false) (mm : Memory.Mem.mem) (Hmm : Genv.init_mem (T8Cons.prog Hp) = Some mm)
    (Hpc : RiscvMachine.getPc m0 = pcZ 0x3000) :
    Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU (reduce m0) m0 /\ Rz (reduce m0) /\
    T8Sim.step (Auipc 2 20480) (reduce m0) (fun s1 => T8Sim.step (Addi 2 2 0) s1 (fun s2 => T8Sim.step (Jal 1 16) s2 (fun s3 =>
       srel (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) T8Cons.rs0 s3 /\
       mrel (laddr T8Cons.bmain 12312 (T8Consumer.code_main Hp) T8Cons.symaddr) mm s3))).
  Proof. exact (cons_link Hp mm Hmm m0 _ _ _ (UEnv_of_Dyn imgP curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) Hpc). Qed.
End LinkDyn.
Print Assumptions prod_link_dyn.
Print Assumptions cons_link_dyn.