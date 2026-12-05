(** * Invariant de nœud du producteur interrompu (c2, point (4), étape (iii-b), point (a)).

    [ProdNode mem xa lg h u] : [u] est un état utilisateur exact [USt (pcZ n) regs mem xa lg h] avec [ProdPcOK n (a0..) i] et
    [ProdRegsW n regs i] pour un indice de cycle [i].  [ProdRegsW] est [ProdRegsV] sans la clause « a0 = 0 » hors des pc d'envoi
    (0x2034-0x2044, 0x2070, 0x2074) : [ProdRegsV] la demande aussi en 0x2048-0x206c, or après le retour de [sys_send] (0x2078)
    a0 est la valeur rendue par le noyau, que rien ne contrôle ; le pas 0x2078 -> 0x2048 casserait [ProdRegsV].
    [prodnode_step] : un pas utilisateur depuis un nœud mène à un nœud ou au mode M (trap de l'[ecall] 0x2074/0x2094).
    [UT_XSI_PN] : [UT_XSI_I] avec cet invariant.  [ProdNode_irq]/[ProdNode_PCtxW] : à l'entrée d'interruption. *)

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
Require Import processor.KernelPmpProc processor.KernelUSysR processor.KernelProg processor.KernelAnd processor.KernelConf2 processor.KernelPhase processor.KernelUT.
Require Import riscv.Spec.Machine riscv.Spec.Execute riscv.Spec.ExecuteI.
Require Import KStepIGF KChain9 KUCon KUConImg KOut KUConPcP KUConPcPV KOutP KOutQ KHwInvI.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope. Open Scope bool_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.


Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
Local Notation M := (free action result).
Local Notation sP m mc cs md := (mkMPrivMachine (mkMetricRiscvMachine m mc) cs md).

(** Copies des tactiques de [KernelUT] (celles d'une section ne sont pas visibles). *)
Ltac uloopN :=
  repeat first
    [ rewrite sat_bind | rewrite sat_ret | rewrite sat_getRegister | rewrite sat_getPC | rewrite sat_leakEvent
    | rewrite sat_setRegister | rewrite sat_setPC | rewrite sat_endCycleNormal | (progress cbn beta) ].

Ltac ufinN :=
  lazymatch goal with
  | |- USt _ _ _ _ _ _ (sP (updatePc (RiscvMachine.withRegs _ (RiscvMachine.withLeakageEvent _ (RiscvMachine.withLeakageEvent _ ?m)))) _ _ _) =>
      destruct m as [?r0 ?p0 ?n0 ?m0 ?x0 ?l0 ?t0]
  end;
  cbn in *; subst;
  (split; [assumption|]); eexists _, _; (split; [reflexivity|]); cbn; repeat split; reflexivity.

Ltac ufin2N :=
  cbn in *; subst;
  (split; [assumption|]); eexists _, _; (split; [reflexivity|]); cbn; repeat split; reflexivity.

Ltac udestrN m Hpc Hnp Hr Hm Hx :=
  destruct m as [?r0 ?p0 ?n0 ?m0 ?x0 ?l0 ?t0];
  cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
       RiscvMachine.getXAddrs] in Hpc, Hnp, Hr, Hm, Hx; subst.

Ltac uprepN :=
  unfold tail_of;
  cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I];
  uloopN; cbv [Execute.execute ExecuteI.execute]; uloopN;
  cbn [RiscvMachine.getPc RiscvMachine.getRegs RiscvMachine.withLeakageEvent].

Ltac unotmisN Hal :=
  rewrite Hal;
  match goal with |- context [if ?c then _ else _] => replace c with false by (symmetry; exact (negb_reg_eqb_refl _)) end;
  cbn iota.

Ltac pfetN HC HX k :=
  split;
  [ eapply (fetchable_nth _ _ prod_prog (pcZ 0x2000) k _ _ HC HX); [reflexivity | vm_compute; reflexivity]
  | match goal with
    | [Hp: PmpC ?c ?h0 |- pmp_fetchR (of_hw ?h0) User (regToZ_unsigned (pcZ ?n)) = true] =>
        apply (gate_code_fetch c h0 n); [first [left; split; [reflexivity | lia] | right; split; [reflexivity | lia] ] | exact Hp]
    end ].

Section NodeP.

  (** ** Un pas depuis un état utilisateur exact *)
  Lemma ST_tail pc regs mem xa lg h i (Q : MPrivMachine -> Prop) s :
    ufetchable h pc mem xa i ->
    (forall m mc, @hw_ok 32 h -> RiscvMachine.getPc m = pc -> RiscvMachine.getNextPc m = Zmod.add pc 4 ->
        RiscvMachine.getRegs m = regs -> RiscvMachine.getMem m = mem -> RiscvMachine.getXAddrs m = xa ->
        RiscvMachine.getLog m = lg ->
        mcomp_sat_priv (tail_of i)
          (sP (RiscvMachine.withLeakageEvent (Some (LeakageOfInstr.fetchInstr pc)) m) (Platform.MetricLogging.addMetricLoads 1 mc) (of_hw h) User)
          (fun _ => Q) Q) ->
    USt pc regs mem xa lg h s -> sat_step (run1 RV32IM : M unit) s Q.
  Proof.
    intros ((Hx & Hl & Hv) & Hg) Htail (Hok & m & mc & -> & Hpc & Hnp & Hr & Hm & Hxa & Hlg).
    unfold sat_step.
    destruct m as [r0 p0 n0 m0 x0 l0 t0]. cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs
      RiscvMachine.getMem RiscvMachine.getXAddrs RiscvMachine.getLog] in Hpc, Hnp, Hr, Hm, Hxa, Hlg. subst.
    apply (proj2 (run1_pre RV32IM (RiscvMachine.mkRiscvMachine regs pc (Zmod.add pc 4) mem xa lg t0) mc _ User (encode i) i _ _ Hg Hx Hl (decode_fetched _ _ Hv eq_refl))).
    exact (Htail (RiscvMachine.mkRiscvMachine regs pc (Zmod.add pc 4) mem xa lg t0) mc Hok eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
  Qed.

  Lemma stw (u : MPrivMachine) (Q Q' : MPrivMachine -> Prop) :
    sat_step (run1 RV32IM : M unit) u Q -> (forall t, Q t -> Q' t) -> sat_step (run1 RV32IM : M unit) u Q'.
  Proof.
    intros H HQ. unfold sat_step in *. eapply sat_weaken; [ | | exact H ]; intros; apply HQ; assumption.
  Qed.

  Lemma ST_addi pc regs mem xa lg h rd rs imm s :
    ufetchable h pc mem xa (IInstruction (Addi rd rs imm)) -> USt pc regs mem xa lg h s ->
    sat_step (run1 RV32IM : M unit) s
      (USt (Zmod.add pc 4) (setReg rd (Utility.add (getReg regs rs) (ZToReg imm)) regs) mem xa lg h).
  Proof.
    intros Hf Hu. refine (ST_tail _ _ _ _ _ _ _ _ _ Hf _ Hu).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. uprepN. ufinN.
  Qed.

  Lemma ST_add pc regs mem xa lg h rd rs1 rs2 s :
    ufetchable h pc mem xa (IInstruction (Decode.Add rd rs1 rs2)) -> USt pc regs mem xa lg h s ->
    sat_step (run1 RV32IM : M unit) s
      (USt (Zmod.add pc 4) (setReg rd (Utility.add (getReg regs rs1) (getReg regs rs2)) regs) mem xa lg h).
  Proof.
    intros Hf Hu. refine (ST_tail _ _ _ _ _ _ _ _ _ Hf _ Hu).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. uprepN. ufinN.
  Qed.

  Lemma ST_auipc pc regs mem xa lg h rd imm s :
    ufetchable h pc mem xa (IInstruction (Auipc rd imm)) -> USt pc regs mem xa lg h s ->
    sat_step (run1 RV32IM : M unit) s
      (USt (Zmod.add pc 4) (setReg rd (Utility.add (ZToReg imm) pc) regs) mem xa lg h).
  Proof.
    intros Hf Hu. refine (ST_tail _ _ _ _ _ _ _ _ _ Hf _ Hu).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. uprepN. ufinN.
  Qed.

  Lemma ST_jal pc regs mem xa lg h rd imm s :
    ufetchable h pc mem xa (IInstruction (Jal rd imm)) ->
    Utility.remu (Utility.add pc (ZToReg imm)) (ZToReg 4) = ZToReg 0 -> USt pc regs mem xa lg h s ->
    sat_step (run1 RV32IM : M unit) s
      (USt (Utility.add pc (ZToReg imm)) (setReg rd (Utility.add pc (ZToReg 4)) regs) mem xa lg h).
  Proof.
    intros Hf Hal Hu. refine (ST_tail _ _ _ _ _ _ _ _ _ Hf _ Hu).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestrN m Hpc Hnp Hr Hm Hx.
    unfold tail_of.
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage LeakageOfInstr.leakage_of_instr_I].
    uloopN. cbv [Execute.execute ExecuteI.execute]. uloopN.
    cbn [RiscvMachine.getPc RiscvMachine.withLeakageEvent]. rewrite Hal.
    match goal with |- context [if ?c then _ else _] => replace c with false by (symmetry; exact (negb_reg_eqb_refl _)) end.
    cbn iota. uloopN.
    ufin2N.
  Qed.

  Lemma ST_jalr pc regs mem xa lg h rd rs imm s :
    ufetchable h pc mem xa (IInstruction (Jalr rd rs imm)) ->
    Utility.remu (Utility.and (Utility.add (getReg regs rs) (ZToReg imm)) (Utility.lnot (ZToReg 1))) (ZToReg 4) = ZToReg 0 ->
    USt pc regs mem xa lg h s ->
    sat_step (run1 RV32IM : M unit) s
      (USt (Utility.and (Utility.add (getReg regs rs) (ZToReg imm)) (Utility.lnot (ZToReg 1)))
         (setReg rd (Utility.add pc (ZToReg 4)) regs) mem xa lg h).
  Proof.
    intros Hf Hal Hu. refine (ST_tail _ _ _ _ _ _ _ _ _ Hf _ Hu).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestrN m Hpc Hnp Hr Hm Hx.
    uprepN. unotmisN Hal. uloopN. ufin2N.
  Qed.

  Lemma ST_beq_taken pc regs mem xa lg h rs1 rs2 imm s :
    ufetchable h pc mem xa (IInstruction (Beq rs1 rs2 imm)) ->
    Utility.reg_eqb (getReg regs rs1) (getReg regs rs2) = true ->
    Utility.remu (Utility.add pc (ZToReg imm)) (ZToReg 4) = ZToReg 0 ->
    USt pc regs mem xa lg h s ->
    sat_step (run1 RV32IM : M unit) s (USt (Utility.add pc (ZToReg imm)) regs mem xa lg h).
  Proof.
    intros Hf Heq Hal Hu. refine (ST_tail _ _ _ _ _ _ _ _ _ Hf _ Hu).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestrN m Hpc Hnp Hr Hm Hx.
    uprepN. rewrite Heq. cbv [when]. cbn iota. unotmisN Hal. uloopN. ufin2N.
  Qed.

  Lemma ST_beq_not pc regs mem xa lg h rs1 rs2 imm s :
    ufetchable h pc mem xa (IInstruction (Beq rs1 rs2 imm)) ->
    Utility.reg_eqb (getReg regs rs1) (getReg regs rs2) = false ->
    USt pc regs mem xa lg h s ->
    sat_step (run1 RV32IM : M unit) s (USt (Zmod.add pc 4) regs mem xa lg h).
  Proof.
    intros Hf Heq Hu. refine (ST_tail _ _ _ _ _ _ _ _ _ Hf _ Hu).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestrN m Hpc Hnp Hr Hm Hx.
    uprepN. rewrite Heq. cbv [when]. cbn iota. uloopN. ufin2N.
  Qed.

  Lemma ST_lbu pc regs mem xa lg h rd rs imm z s :
    ufetchable h pc mem xa (IInstruction (Lbu rd rs imm)) ->
    pmp_gate Execute (of_hw h) User Load (regToZ_unsigned (Utility.add (getReg regs rs) (ZToReg imm))) 1 = true ->
    Memory.load_Z mem (Utility.add (getReg regs rs) (ZToReg imm)) 1 = Some z ->
    USt pc regs mem xa lg h s ->
    sat_step (run1 RV32IM : M unit) s
      (USt (Zmod.add pc 4) (setReg rd (Utility.uInt8ToReg (Zmod.of_Z (2 ^ (8 * Z.of_nat 1)) z)) regs) mem xa lg h).
  Proof.
    intros Hf Hg Hlz Hu. refine (ST_tail _ _ _ _ _ _ _ _ _ Hf _ Hu).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. udestrN m Hpc Hnp Hr Hm Hx.
    uprepN. cbv [Spec.VirtualMemory.translate DefaultRiscvState]. uloopN.
    rewrite (sat_loadByte_exec _ z);
      [ cbn beta; uloopN | exact Hg | cbn [RiscvMachine.getMem RiscvMachine.withLeakageEvent]; exact Hlz ].
    ufin2N.
  Qed.

  Lemma TrapState_mode h s t : TrapState h s t -> mpmode t = Machine.
  Proof. intros (c & i & m & mc & _ & _ & _ & _ & _ & Ht & _). rewrite Ht. reflexivity. Qed.

  Lemma ST_ecall pc regs mem xa lg h s :
    ufetchable h pc mem xa (CSRInstruction Ecall) -> USt pc regs mem xa lg h s ->
    sat_step (run1 RV32IM : M unit) s (fun t => mpmode t = Machine).
  Proof.
    intros Hf Hu. refine (ST_tail pc regs mem xa lg h _ _ s Hf _ Hu).
    intros m mc Hok Hpc Hnp Hr Hm Hx Hlg. subst pc regs mem xa lg.
    unfold tail_of.
    cbv [LeakageOfInstr.leakage_of_instr LeakageOfInstr.instr_leakage].
    uloopN. cbn [Execute.execute].
    apply (sat_ecall_user (Hw := eq_refl)); [exact Hok|].
    cbv [trap_out]. rewrite !getPc_wle, !getRegs_wle.
    refine (TrapState_mode h _ _ (TrapState_of_out m mc h 8 0 _ Hok _ _)); lia.
  Qed.

  (** ** L'invariant *)
  Definition SendPc (n : Z) : Prop := (0x2034 <= n <= 0x2044) \/ n = 0x2070 \/ n = 0x2074.

  Definition ProdRegsW (n : Z) (r : regsT) (i : Z) : Prop :=
    ProdRegs n r i /\ (SendPc n -> getReg r 10 = ZToReg 0) /\
    ((n = 0x2044 \/ n = 0x2070 \/ n = 0x2074) -> getReg r 11 = msgw i).

  Lemma ProdRegsV_W n r i : ProdRegsV n r i -> ProdRegsW n r i.
  Proof.
    intros (A & B & C). refine (conj A (conj _ C)). intros H. apply B. unfold SendPc in H. lia.
  Qed.

  Lemma ProdRegsW_V n r i : (0x2034 <= n <= 0x2074 -> SendPc n) -> ProdRegsW n r i -> ProdRegsV n r i.
  Proof. intros Hs (A & B & C). exact (conj A (conj (fun H => B (Hs H)) C)). Qed.

  Definition ProdNode mem xa lg h (u : MPrivMachine) : Prop :=
    exists n i regs, ProdPcOK n (getReg regs 8) i /\ ProdRegsW n regs i /\ USt (pcZ n) regs mem xa lg h u.

  Lemma nodeI mem xa lg h n' i' regs' pc t :
    USt pc regs' mem xa lg h t -> pc = pcZ n' -> ProdPcOK n' (getReg regs' 8) i' -> ProdRegsW n' regs' i' ->
    ProdNode mem xa lg h t \/ mpmode t = Machine.
  Proof. intros Ht -> Hp Hr. left. exists n', i', regs'. exact (conj Hp (conj Hr Ht)). Qed.

  Lemma pokA n x8 i : 0 <= i <= 19 ->
    (n = 0x2030 \/ n = 0x2034 \/ n = 0x2038 \/ n = 0x203c \/ n = 0x2040 \/ n = 0x2044 \/ n = 0x2048 \/ n = 0x204c \/
     n = 0x2050 \/ n = 0x2054 \/ n = 0x2058 \/ n = 0x2070 \/ n = 0x2074 \/ n = 0x2078) ->
    x8 = ZToReg i -> ProdPcOK n x8 i.
  Proof. intros Hi Hn H8. exact (conj Hi (or_introl (conj Hn H8))). Qed.

  Lemma pokB n x8 i : 0 <= i <= 19 -> i <> 19 -> n = 0x205c -> x8 = ZToReg i -> ProdPcOK n x8 i.
  Proof. intros Hi Hne Hn H8. exact (conj Hi (or_intror (or_introl (conj Hn (conj H8 Hne))))). Qed.

  Lemma pokC n x8 i : 0 <= i <= 19 ->
    (n = 0x2060 \/ n = 0x2068 \/ n = 0x206c \/ n = 0x2090 \/ n = 0x2094 \/ n = 0x2098) ->
    x8 = ZToReg (nextz i) -> ProdPcOK n x8 i.
  Proof. intros Hi Hn H8. exact (conj Hi (or_intror (or_intror (or_introl (conj Hn H8))))). Qed.

  Lemma pokD n x8 i : i = 19 -> n = 0x2064 -> ProdPcOK n x8 i.
  Proof.
    intros Hi Hn. refine (conj _ (or_intror (or_intror (or_intror (conj Hn Hi))))). lia.
  Qed.

  (** Spécialise les hypothèses « n = c -> … » du pc courant (littéral) et efface les autres. *)
  Ltac sp :=
    repeat match goal with
    | H : ?a = ?b -> _ |- _ => first [ specialize (H eq_refl) | clear H ]
    | H : SendPc _ -> _ |- _ => first [ specialize (H ltac:(unfold SendPc; lia)) | clear H ]
    | H : (?a = ?b \/ ?c) -> _ |- _ => first [ specialize (H ltac:(lia)) | clear H ]
    end.

  Ltac rwr := repeat (match goal with H : getReg ?r _ = _ |- _ => rewrite H end).

  Ltac cl := rsimp; rwr;
    try (first [ reflexivity | (repeat rewrite add_ZToReg32; reflexivity) | (unfold pcZ; repeat rewrite add_ZToReg32; reflexivity) ]).

  Ltac prw := unfold ProdRegsW, ProdRegs, SendPc; repeat split; intros;
    first [ (exfalso; lia) | (repeat split; cl) ].

  Ltac nxt n' i' :=
    intros t Ht; eapply (nodeI _ _ _ _ n' i');
    [ exact Ht | vm_compute; reflexivity | | ].

  Ltac pA := apply pokA; [ lia | lia | cl ].
  Ltac pC := apply pokC; [ lia | lia | cl ].

  Ltac stp ST k Hu HC HX :=
    eapply stw; [ (eapply ST; [ | exact Hu]); pfetN HC HX k | ].

  Ltac stp2 ST k Hu HC HX := (* jal et jalr : Hf puis Hal *)
    eapply stw; [ (eapply ST; [ | | exact Hu]); [ pfetN HC HX k | idtac ] | ].

  (** ** Le pas *)
  Lemma prodnode_succ mem xa lg h u :
    UEnv cfgP0 mem xa h -> ProdNode mem xa lg h u ->
    sat_step (run1 RV32IM : M unit) u (fun t => ProdNode mem xa lg h t \/ mpmode t = Machine).
  Proof.
    intros HE (n & i & regs & Hok & HRW & Hu).
    pose proof HE as (HC & HX & Hpmp & Hmsg & Hz & Hram & HCc & HXc & Hl0 & _ & _).
    destruct HRW as (HR & V10 & V11).
    destruct HR as (R38 & R3c & R40 & R4c & R50 & R54 & R58 & R70 & R74 & R78 & R90 & R94 & R98).
    pose proof Hok as (Hi & Hpc).
    destruct Hpc as [ (Hn & H8) | [ (-> & H8 & Hne) | [ (Hn & H8) | (-> & Hi19) ] ] ].
    - destruct Hn as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ] ] ] ] ] ] ] ] ].
      + (* 0x2030 *)
        sp. stp ST_addi 12%nat Hu HC HX. nxt 0x2034 i. { pA. } { prw. }
      + (* 0x2034 *)
        sp. stp ST_auipc 13%nat Hu HC HX. nxt 0x2038 i. { pA. } { prw. }
      + (* 0x2038 *)
        sp. stp ST_addi 14%nat Hu HC HX. nxt 0x203c i. { pA. } { prw. }
      + (* 0x203c *)
        sp. stp ST_add 15%nat Hu HC HX. nxt 0x2040 i. { pA. } { prw. }
      + (* 0x2040 : lbu a1, 0(a3) *)
        sp. pose proof (Hmsg i ltac:(lia)) as Hz0.
        eapply stw; [ (eapply (ST_lbu _ _ _ _ _ _ _ _ _ (msgz i)); [ | | | exact Hu]);
          [ pfetN HC HX 16%nat
          | rsimp; rewrite R40; rewrite add_ZToReg32;
            apply (gate_code_load cfgP0); [left; split; [reflexivity | lia] | exact Hpmp | lia]
          | rsimp; rewrite R40; rewrite add_ZToReg32;
            replace (0x20a0 + i + 0) with (0x20a0 + i) by lia; exact Hz0 ] | ].
        nxt 0x2044 i. { pA. } { prw. }
      + (* 0x2044 : jal ra, sys_send *)
        sp. stp2 ST_jal 17%nat Hu HC HX; [ vm_compute; reflexivity | ]. nxt 0x2070 i. { pA. } { prw. }
      + (* 0x2048 *)
        sp. stp ST_auipc 18%nat Hu HC HX. nxt 0x204c i. { pA. } { prw. }
      + (* 0x204c *)
        sp. stp ST_addi 19%nat Hu HC HX. nxt 0x2050 i. { pA. } { prw. }
      + (* 0x2050 *)
        sp. stp ST_add 20%nat Hu HC HX. nxt 0x2054 i. { pA. } { prw. }
      + (* 0x2054 : lbu a4, 1(a5) *)
        sp. pose proof (Hmsg (i + 1) ltac:(lia)) as Hz1.
        eapply stw; [ (eapply (ST_lbu _ _ _ _ _ _ _ _ _ (msgz (i + 1))); [ | | | exact Hu]);
          [ pfetN HC HX 21%nat
          | rsimp; rewrite R54; rewrite add_ZToReg32;
            apply (gate_code_load cfgP0); [left; split; [reflexivity | lia] | exact Hpmp | lia]
          | rsimp; rewrite R54; rewrite add_ZToReg32;
            replace (0x20a0 + i + 1) with (0x20a0 + (i + 1)) by lia; exact Hz1 ] | ].
        nxt 0x2058 i. { pA. }
        { unfold ProdRegsW, ProdRegs, SendPc; repeat split; intros;
            first [ (exfalso; lia) | (repeat split; rsimp; rwr; try (first [ reflexivity | exact (msgw_next_zero i Hi) ])) ]. }
      + (* 0x2058 : beq a4, 0 *)
        sp.
        destruct (Utility.reg_eqb (getReg regs 14) (getReg regs 0)) eqn:Hb.
        * assert (E19 : i = 19).
          { rewrite getReg_x0' in Hb. rewrite Hb in R58. symmetry in R58. apply Z.eqb_eq in R58. exact R58. }
          subst i.
          eapply stw; [ (eapply ST_beq_taken; [ | exact Hb | | exact Hu]); [ pfetN HC HX 22%nat | vm_compute; reflexivity ] | ].
          nxt 0x2064 19. { apply pokD; reflexivity. } { prw. }
        * assert (Hn : i <> 19).
          { intro E. subst i. rewrite getReg_x0' in Hb. rewrite Hb in R58. discriminate R58. }
          eapply stw; [ (eapply ST_beq_not; [ | exact Hb | exact Hu]); pfetN HC HX 22%nat | ].
          nxt 0x205c i. { apply pokB; [ lia | exact Hn | reflexivity | cl ]. } { prw. }
      + (* 0x2070 *)
        sp. stp ST_addi 28%nat Hu HC HX. nxt 0x2074 i. { pA. } { prw. }
      + (* 0x2074 : ecall *)
        stp ST_ecall 29%nat Hu HC HX. intros t Ht. right. exact Ht.
      + (* 0x2078 : ret *)
        sp. stp2 ST_jalr 30%nat Hu HC HX; [ rewrite R78; vm_compute; reflexivity | ].
        intros t Ht. eapply (nodeI _ _ _ _ 0x2048 i);
          [ exact Ht | rewrite R78; vm_compute; reflexivity | pA | prw ].
    - (* 0x205c : s0 += 1 *)
      assert (E : nextz i = i + 1) by (unfold nextz; rewrite (proj2 (Z.eqb_neq i 19) Hne); reflexivity).
      sp. stp ST_addi 23%nat Hu HC HX. nxt 0x2060 i.
      + apply pokC; [ lia | lia | ]. rewrite E. rsimp. rewrite H8. rewrite add_ZToReg32. reflexivity.
      + prw.
    - pose proof (nextz_rng i Hi) as Hr.
      destruct Hn as [-> | [-> | [-> | [-> | [-> | ->] ] ] ] ].
      + (* 0x2060 *)
        sp. stp2 ST_jal 24%nat Hu HC HX; [ vm_compute; reflexivity | ]. nxt 0x2068 i. { pC. } { prw. }
      + (* 0x2068 *)
        sp. stp2 ST_jal 26%nat Hu HC HX; [ vm_compute; reflexivity | ]. nxt 0x2090 i. { pC. } { prw. }
      + (* 0x206c *)
        sp. stp2 ST_jal 27%nat Hu HC HX; [ vm_compute; reflexivity | ]. nxt 0x2030 (nextz i).
        { apply pokA; [ exact Hr | lia | cl ]. } { prw. }
      + (* 0x2090 *)
        sp. stp ST_addi 36%nat Hu HC HX. nxt 0x2094 i. { pC. } { prw. }
      + (* 0x2094 : ecall *)
        stp ST_ecall 37%nat Hu HC HX. intros t Ht. right. exact Ht.
      + (* 0x2098 : ret *)
        sp. stp2 ST_jalr 38%nat Hu HC HX; [ rewrite R98; vm_compute; reflexivity | ].
        intros t Ht. eapply (nodeI _ _ _ _ 0x206c i);
          [ exact Ht | rewrite R98; vm_compute; reflexivity | pC | prw ].
    - (* 0x2064 : s0 := 0 *)
      subst i. sp. stp ST_addi 25%nat Hu HC HX. nxt 0x2068 19. { pC. } { prw. }
  Qed.

  Theorem prodnode_step mem xa lg h u mid :
    UEnv cfgP0 mem xa h -> ProdNode mem xa lg h u -> mpmode u = User ->
    sat_step (run1 RV32IM : M unit) u mid ->
    sat_step (run1 RV32IM : M unit) u (fun t => mid t /\ (ProdNode mem xa lg h t \/ mpmode t = Machine)).
  Proof.
    intros HE Hn Hmu Hs.
    exact (proj2 (UStep_and u mid _ (conj Hmu Hs) (conj Hmu (prodnode_succ mem xa lg h u HE Hn)))).
  Qed.

  Theorem UT_XSI_PN mem xa lg h s P Q :
    UEnv cfgP0 mem xa h -> UT s P -> ProdNode mem xa lg h s ->
    (forall t, P t -> runsToNonDet.runsTo XSI t Q) ->
    (forall u b, UT u P -> ProdNode mem xa lg h u -> irq_taken b u ->
       r_mtvm (mpcsrs u) = 0 /\ runsToNonDet.runsTo XSI (irq_entry u) Q) ->
    runsToNonDet.runsTo XSI s Q.
  Proof.
    intros HE HUT Hn0 Hc Hi.
    refine (UT_XSI_I (ProdNode mem xa lg h) s P Q HUT Hn0 _ Hc Hi).
    intros u mid Hn Hmu Hs. exact (prodnode_step mem xa lg h u mid HE Hn Hmu Hs).
  Qed.

  (** ** Établissement : reprise du producteur après [send] (0x2078) ou [yield] (0x2098) *)
  Lemma ProdNode_resume78 mem xa lg h u regs s :
    USt (pcZ 0x2078) regs mem xa lg h u -> getReg regs 1 = pcZ 0x2048 -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    ProdNode mem xa lg h u.
  Proof.
    intros Hu Hra H8 Hs. exists 0x2078, s, regs. refine (conj _ (conj _ Hu)).
    - apply pokA; [ exact Hs | lia | exact H8 ].
    - unfold ProdRegsW, ProdRegs, SendPc; repeat split; intros; first [ (exfalso; lia) | exact Hra ].
  Qed.

  Lemma ProdNode_resume98 mem xa lg h u regs s :
    USt (pcZ 0x2098) regs mem xa lg h u -> getReg regs 1 = pcZ 0x206c -> getReg regs 8 = ZToReg s -> 0 <= s <= 19 ->
    ProdNode mem xa lg h u.
  Proof.
    intros Hu Hra H8 Hs.
    assert (Hj : exists j, 0 <= j <= 19 /\ nextz j = s).
    { destruct (Z.eqb s 0) eqn:E.
      - apply Z.eqb_eq in E. subst s. exists 19. split; [lia | reflexivity].
      - apply Z.eqb_neq in E. exists (s - 1). split; [lia|].
        unfold nextz. destruct (Z.eqb (s - 1) 19) eqn:E2; [apply Z.eqb_eq in E2; lia | lia]. }
    destruct Hj as (j & Hj & Hnj).
    exists 0x2098, j, regs. refine (conj _ (conj _ Hu)).
    - apply pokC; [ exact Hj | lia | rewrite Hnj; exact H8 ].
    - unfold ProdRegsW, ProdRegs, SendPc; repeat split; intros; first [ (exfalso; lia) | exact Hra ].
  Qed.

  (** ** Entrée d'interruption : contexte sauvé du producteur *)
  Lemma ProdNode_irq mem xa lg h u :
    ProdNode mem xa lg h u ->
    exists n i regs, ProdPcOK n (getReg regs 8) i /\ ProdRegsW n regs i /\
      RiscvMachine.getRegs (getMachine (mpbase u)) = regs /\
      RiscvMachine.getPc (getMachine (mpbase u)) = pcZ n /\
      RiscvMachine.getRegs (getMachine (mpbase (irq_entry u))) = regs /\
      r_mepc (mpcsrs (irq_entry u)) = Z.land (regToZ_unsigned (pcZ n)) (-4) /\ mpmode (irq_entry u) = Machine.
  Proof.
    intros (n & i & regs & Hp & Hr & (Hok & m & mc & -> & Hpc & Hnp & Hrg & _)).
    exists n, i, regs. refine (conj Hp (conj Hr _)). cbn in Hpc, Hrg |- *.
    refine (conj Hrg (conj Hpc (conj _ (conj _ eq_refl)))).
    - cbv [irq_entry]. cbn. destruct m as [r0 p0 n0 m0 x0 l0 t0]. cbn in Hrg |- *. exact Hrg.
    - cbv [irq_entry irq_final]. cbn. rewrite Hpc. reflexivity.
  Qed.

  Definition PCtxW (ctxs : list word) (n j : Z) : Prop :=
    ctxw ctxs 0 32 = pcZ n /\
    exists regs : regsT, (forall r, In r save_regs -> getReg regs r = ctxw ctxs 0 (Z.to_nat r)) /\
      ProdPcOK n (getReg regs 8) j /\ ProdRegsW n regs j.

  Lemma PCtx_PCtxW ctxs n j : PCtx ctxs n j -> PCtxW ctxs n j.
  Proof.
    intros (Hp & regs & Hs & Hok & Hv). refine (conj Hp (ex_intro _ regs (conj Hs (conj Hok _)))).
    exact (ProdRegsV_W _ _ _ Hv).
  Qed.

  (** Le contexte sauvé [ctxs] reçoit pc et registres de l'état interrompu [u] : c'est un [PCtxW]. *)
  Definition SavedFrom (ctxs : list word) (u : MPrivMachine) : Prop :=
    ctxw ctxs 0 32 = RiscvMachine.getPc (getMachine (mpbase u)) /\
    forall r, In r save_regs -> ctxw ctxs 0 (Z.to_nat r) = getReg (RiscvMachine.getRegs (getMachine (mpbase u))) r.

  Theorem ProdNode_PCtxW mem xa lg h u ctxs :
    ProdNode mem xa lg h u -> SavedFrom ctxs u -> exists n j, PCtxW ctxs n j.
  Proof.
    intros (n & i & regs & Hp & Hr & (Hok & m & mc & -> & Hpc & Hnp & Hrg & _)) (Hc & Hs).
    cbn in Hc, Hs. exists n, i. refine (conj _ (ex_intro _ regs (conj _ (conj Hp Hr)))).
    - rewrite Hc. exact Hpc.
    - intros r Hin. rewrite (Hs r Hin). rewrite Hrg. reflexivity.
  Qed.
End NodeP.

Print Assumptions prodnode_step.
Print Assumptions UT_XSI_PN.
Print Assumptions ProdNode_resume78.
Print Assumptions ProdNode_resume98.
Print Assumptions ProdNode_irq.
Print Assumptions ProdNode_PCtxW.
