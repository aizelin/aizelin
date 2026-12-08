(** * Journal de sortie avec interruptions : énoncé de [GoodOQ] et automate [AutoQ] (c2, point (4), étape (iii-a)). *)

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
Require Import processor.KernelProgs processor.KernelUT processor.KernelUProd processor.KernelUCons processor.KernelUSys processor.KernelUIdle.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import KChain8 KLayout KExist KImageMem.
Require Import processor.KernelMT processor.KernelMT2 processor.KernelEmbedS processor.KernelFrame processor.KernelGateImg.
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KRTEmbedQ KSafeImg.
Require Import processor.KernelUSysR processor.KernelPmpProc coqutil.Byte riscv.Utility.runsToNonDet.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).
Require Import KStepIGF KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV KOutP KStepIF KGoodIB.

Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation ic k := (Z.of_nat (k mod 20)).

(** ** Le producteur sauvé à un pc de boucle arbitraire

    [PCtx ctxs n j] : le contexte sauvé du processus 0 (producteur) est au pc [n] avec des registres [regs] qui
    satisfont [ProdPcOK]/[ProdRegsV] pour l'indice de cycle [j].  C'est ce que l'interruption doit établir
    (nœud interrompu du producteur) et que la reprise ([user_ut_cpp_xv]) consomme. *)
Definition PCtx (ctxs : list word) (n j : Z) : Prop :=
  ctxw ctxs 0 32 = pcZ n /\
  exists regs : regsT, (forall r, In r save_regs -> getReg regs r = ctxw ctxs 0 (Z.to_nat r)) /\
    ProdPcOK n (getReg regs 8) j /\ ProdRegsV n regs j.

(** Producteur sauvé « après envoi » : son prochain site est le [yield] 0x2094 ; l'indice du caractère déjà envoyé est [j]. *)
Definition PSavedAfter (ctxs : list word) (j : Z) : Prop := exists n, PCtx ctxs n j /\ psite n = 0x2094.

(** Producteur sauvé « avant envoi » : son prochain site est le [send] 0x2074 et il enverra le caractère [px8 n j] = [x]. *)
Definition PSavedBefore (ctxs : list word) (x : Z) : Prop := exists n j, PCtx ctxs n j /\ psite n = 0x2074 /\ px8 n j = x.

(** ** L'automate avec le producteur sauvé à un pc quelconque

    Mêmes neuf états que [Auto] ; A (départ) est inchangé, C et E (producteur courant) sont [AutoPC], et le
    producteur sauvé en 0x2078 (B, GB, F, GF) /\ 0x2098 (D, GD) devient [PSavedAfter] /\ [PSavedBefore]. *)
Definition AutoQ0 (k : nat) (curp : word) (ctxs : list word) (qs : list (list word * list word))
  (m0 : RiscvMachine.RiscvMachine) : Prop :=
  let pc := RiscvMachine.getPc m0 in
  let rg := RiscvMachine.getRegs m0 in
  let i := ic k in
  let i1 := ic (S k) in
  let i2 := ic (S (S k)) in
  (* A : le producteur démarre *)
  (W2N curp = 0%nat /\ pc = pcZ 0x2000 /\ k = 0%nat /\ q0of qs = [] /\ q1of qs = [] /\ ctxw ctxs 1 32 = pcZ 0x3000 /\ ctxw ctxs 2 32 = pcZ 0x1C00) \/
  (* B : le consommateur démarre *)
  (W2N curp = 1%nat /\ pc = pcZ 0x3000 /\ k = 0%nat /\ q0of qs = [msgw 0] /\ q1of qs = [] /\ PSavedAfter ctxs 0 /\ ctxw ctxs 2 32 = pcZ 0x1C00) \/
  (* GB : le relais démarre (0x1C00) *)
  (W2N curp = 2%nat /\ pc = pcZ 0x1C00 /\ k = 0%nat /\ q0of qs = [msgw 0] /\ q1of qs = [] /\ PSavedAfter ctxs 0 /\ ctxw ctxs 1 32 = pcZ 0x3068 /\ ctxw ctxs 1 11 = ZToReg (-1)) \/
  (* T4 : le producteur cède en 0x2078 exactement (k = 0) *)
  (W2N curp = 0%nat /\ pc = pcZ 0x2078 /\ k = 0%nat /\ getReg rg 8 = ZToReg i /\ getReg rg 1 = pcZ 0x2048 /\ q0of qs = [] /\ q1of qs = [] /\ ctxw ctxs 1 32 = pcZ 0x3068 /\ ctxw ctxs 1 11 = ZToReg (-1) /\ ctxw ctxs 2 32 = pcZ 0x1C10 /\ ctxw ctxs 2 11 = msgw i) \/
  (* T5 : le consommateur reprend avec la sentinelle *)
  (W2N curp = 1%nat /\ pc = pcZ 0x3068 /\ k = 0%nat /\ getReg rg 11 = ZToReg (-1) /\ q0of qs = [] /\ q1of qs = [] /\ PSavedBefore ctxs i1 /\ ctxw ctxs 2 32 = pcZ 0x1C10 /\ ctxw ctxs 2 11 = msgw i) \/
  (* S6 : le relais (0x1C10) envoie [msgw i] *)
  (W2N curp = 2%nat /\ pc = pcZ 0x1C10 /\ getReg rg 11 = msgw i /\ q0of qs = [] /\ q1of qs = [] /\ PSavedBefore ctxs i1 /\ ctxw ctxs 1 32 = pcZ 0x3078) \/
  (* S2 : le consommateur (0x3078) reçoit *)
  (W2N curp = 1%nat /\ pc = pcZ 0x3078 /\ q0of qs = [msgw i1] /\ q1of qs = [msgw i] /\ PSavedAfter ctxs i1 /\ ctxw ctxs 2 32 = pcZ 0x1C24) \/
  (* S3 : le relais (0x1C24) reçoit [msgw i1] *)
  (W2N curp = 2%nat /\ pc = pcZ 0x1C24 /\ q0of qs = [msgw i1] /\ q1of qs = [] /\ PSavedAfter ctxs i1 /\ ctxw ctxs 1 32 = pcZ 0x3068 /\ ctxw ctxs 1 11 = msgw i) \/
  (* S5 : le consommateur (0x3068) écrit [msgw i] puis cède *)
  (W2N curp = 1%nat /\ pc = pcZ 0x3068 /\ getReg rg 11 = msgw i /\ q0of qs = [] /\ q1of qs = [] /\ PSavedBefore ctxs i2 /\ ctxw ctxs 2 32 = pcZ 0x1C10 /\ ctxw ctxs 2 11 = msgw i1).

Definition AutoQ k curp ctxs qs m0 : Prop := AutoQ0 k curp ctxs qs m0 \/ AutoPC k curp ctxs qs m0.

(** ** [GoodOQ k] : un état de la chaîne [QQIF] (avec ou sans interruption pendante) dont le journal est [outlog k] et dont
    l'automate est dans un des états [AutoQ]. *)
Definition QInfo (k : nat) (s : MPrivMachine) : Prop :=
  exists curp ctxs qs R m0 mc0 h0,
    s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn imgP curp ctxs qs R m0 mc0 h0 /\
    RiscvMachine.getLog m0 = outlog k /\ AutoQ k curp ctxs qs m0.

Definition GoodOQ (k : nat) (s : MPrivMachine) : Prop := QQIF cs_img s /\ QInfo k s.

Lemma GoodOQ_QQIF k s : GoodOQ k s -> QQIF cs_img s.
Proof. intros H. exact (proj1 H). Qed.

Lemma GoodOQ_log k s : GoodOQ k s -> RiscvMachine.getLog (getMachine (mpbase s)) = outlog k.
Proof.
  intros (_ & curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & _ & Hl & _). subst s. exact Hl.
Qed.

Lemma GoodOQ_user k s : GoodOQ k s -> mpmode s = User.
Proof.
  intros (_ & curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & _). subst s. reflexivity.
Qed.

Lemma PCtx_site ctxs n j : PCtx ctxs n j -> psite n = 0x2074 \/ psite n = 0x2094.
Proof. intros _. exact (psite_cases n). Qed.

Lemma PCtx_range ctxs n j : PCtx ctxs n j -> 0x2030 <= n <= 0x2098 /\ 0 <= j <= 19.
Proof. intros (_ & regs & _ & Hok & _). exact (ProdPcOK_range n _ j Hok). Qed.

Lemma PSavedAfter_idx ctxs j : PSavedAfter ctxs j -> 0 <= j <= 19.
Proof. intros (n & H & _). exact (proj2 (PCtx_range ctxs n j H)). Qed.

Print Assumptions GoodOQ_log.
