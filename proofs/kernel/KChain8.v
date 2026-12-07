(** * J7 : le système à deux programmes — `UT` des états bons et bouclage des phases avec l'invariant utilisateur.

    [Good2] : un état [Good] dont on connaît en plus le point de reprise de l'utilisateur ([USt3] : pc, ra, s0), la
    mémoire utilisateur (RAM présente, port de sortie absent de la mémoire), la configuration PMP de [boot.s] et
    l'invariant des contextes sauvés ([CtxAll] : chaque processus reprendra à un des points sains).  Le code et le
    rodata viennent de l'empreinte du noyau ([UEnv_of_Dyn]).  [loop_step2] : une phase utilisateur suivie du cycle
    du noyau mène de [Good2] à [Good2] ; la sûreté du noyau est l'hypothèse [KS]. *)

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
Require Import KUCon.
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
Require Import riscv.Utility.runsToNonDet.
Require Import coqutil.Byte.
Require Import processor.KernelPmpProc.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Ltac solve_len2 := first [ lia | (rewrite length_setn; solve_len2) ].

Section Loop2.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).
  Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).
  Context {UC : UCon}.
  Local Notation USt3 := (@ust UC).
  Local Notation TrapSite := (@site UC).
  Local Notation TrapAny := (TrapAnyG (@site UC)).

  Lemma no_inv_prod : forall i, In i prod_prog -> GoFlatToRiscv.not_InvalidInstruction i.
  Proof.
    intros i Hi. unfold prod_prog in Hi.
    repeat (destruct Hi as [ <- | Hi ]; [exact I|]). destruct Hi.
  Qed.

  Lemma no_inv_idle : forall i, In i idle_prog -> GoFlatToRiscv.not_InvalidInstruction i.
  Proof.
    intros i Hi. unfold idle_prog in Hi.
    repeat (destruct Hi as [ <- | Hi ]; [exact I|]). destruct Hi.
  Qed.

  Lemma no_inv_cons : forall i, In i cons_prog -> GoFlatToRiscv.not_InvalidInstruction i.
  Proof.
    intros i Hi. unfold cons_prog in Hi.
    repeat (destruct Hi as [ <- | Hi ]; [exact I|]). destruct Hi.
  Qed.

  (** Le rodata du producteur, dans la donnée du noyau [R00] : les 21 octets de [msg] ([msgz], le dernier est nul). *)
  Definition MsgR00 (m : mem32) : Prop :=
    forall k, 0 <= k <= 20 -> map.get m (pcZ (0x20a0 + k)) = Some (byte.of_Z (msgz k)).

  Lemma MsgR00_sep (P Q : mem32 -> Prop) (m : mem32) :
    (P * Q)%sep m -> (forall m1, P m1 -> MsgR00 m1) -> MsgR00 m.
  Proof.
    intros (mp & mq & (Hm & Hd) & HP & HQ) Hmsg.
    pose proof (Hmsg _ HP) as H1.
    assert (Hg: forall a b, map.get mp a = Some b -> map.get m a = Some b).
    { intros a b Ha. rewrite Hm, map.get_putmany_dec.
      destruct (map.get mq a) as [w|] eqn:E; [exfalso; exact (Hd a b w Ha E)|exact Ha]. }
    intros k Hk. exact (Hg _ _ (H1 k Hk)).
  Qed.

  Lemma load1_of_get (m : mem32) (a : word) (b : byte) :
    map.get m a = Some b -> Memory.load_Z m a 1 = Some (byte.unsigned b).
  Proof.
    intros H. cbv [Map.Memory.load_Z Map.Memory.load_bytes Map.Memory.footprint].
    cbn [seq List.map Z.of_nat Pos.of_succ_nat]. rewrite add_of_Z0, H. cbn.
    f_equal. first [apply LittleEndianList.le_combine_1 | (unfold LittleEndianList.le_combine; cbn; lia)].
  Qed.

  Definition UHi (mem : mem32) : Prop := RamMapped mem /\ map.get mem (pcZ 0x1001200c) = None.

  Definition Stat2 (P : Params) : Prop :=
    Stat P /\ pr_lo P <= 0x4000 /\ (forall m, pr_R00 P m -> MsgR00 m).

  (** Le code, le rodata et les adresses exécutables viennent de l'empreinte du noyau. *)
  Lemma UEnv_of_Dyn (P : Params) curp ctxs qs R m0 mc0 h0 :
    Stat2 P -> Dyn P curp ctxs qs R m0 mc0 h0 -> UHi (RiscvMachine.getMem m0) ->
    UEnv (h_pmpcfg0 h0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) h0.
  Proof.
    intros (HS & Hlo & HR00) HD (Hram & Hled).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbn [pr_R00] in HR00.
    cbv [Dyn] in HD.
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
    assert (Hpmp : PmpC (h_pmpcfg0 h0) h0) by (destruct HPD as (_ & HPA & _); exact (conj eq_refl HPA)).
    unfold Fk, Aker, Bker, RdataK in HF0.
    assert (Hprod : CodeAt (RiscvMachine.getMem m0) (pcZ 0x2000) prod_prog).
    { eapply program_CodeAt; [exact no_inv_prod|]. unfold pcZ. unfold RexE, RexecKx, RexecK, RuserCode in HF0. ecancel_assumption. }
    assert (Hcons : CodeAt (RiscvMachine.getMem m0) (pcZ 0x3000) cons_prog).
    { eapply program_CodeAt; [exact no_inv_cons|]. unfold pcZ. unfold RexE, RexecKx, RexecK, RuserCode in HF0. ecancel_assumption. }
    assert (Hidle : CodeAt (RiscvMachine.getMem m0) (pcZ 0x1C00) idle_prog).
    { eapply program_CodeAt; [exact no_inv_idle|]. unfold pcZ. unfold RexE, RexecKx, RexecK, RuserCode in HF0. ecancel_assumption. }
    assert (Hmsg : MsgR00 (RiscvMachine.getMem m0)).
    { assert (HR : exists Rr, (R00 * Rr)%sep (RiscvMachine.getMem m0)) by (eexists; ecancel_assumption).
      destruct HR as [Rr HR]. exact (MsgR00_sep _ _ _ HR HR00). }
    assert (H3 : PropSet.subset (footpr (RuserCode)) (PropSet.of_list (RiscvMachine.getXAddrs m0))).
    { pose proof (footpr_sep_subset_r _ _ _ Hsub0) as H1. unfold RexE, RexecKx in H1.
      pose proof (footpr_sep_subset_r _ _ _ H1) as H2.
      exact (footpr_sep_subset_r _ _ _ H2). }
    unfold RuserCode in H3.
    refine (conj Hprod (conj _ (conj Hpmp (conj _ (conj _ (conj Hram (conj Hcons (conj _ (conj Hled (conj Hidle _)))))))))).
    - assert (Hlen : length prod_prog = 39%nat) by reflexivity.
      rewrite <- Hlen. apply program_XAt. exact (footpr_sep_subset_l _ _ _ H3).
    - intros k Hk. rewrite (load1_of_get _ _ _ (Hmsg k Hk)), byte.unsigned_of_Z. unfold byte.wrap.
      rewrite Z.mod_small by (pose proof (msgz_range k); lia). reflexivity.
    - rewrite (load1_of_get _ _ _ (Hmsg 20 ltac:(lia))). vm_compute. reflexivity.
    - assert (Hlen : length cons_prog = 31%nat) by reflexivity.
      rewrite <- Hlen. apply program_XAt. exact (footpr_sep_subset_l _ _ _ (footpr_sep_subset_r _ _ _ H3)).
    - assert (Hlen : length idle_prog = 10%nat) by reflexivity.
      rewrite <- Hlen. apply program_XAt. exact (footpr_sep_subset_r _ _ _ (footpr_sep_subset_r _ _ _ H3)).
  Unshelve. all: try reflexivity.
  Qed.
  Lemma nodup_save_regs : NoDup save_regs.
  Proof.
    pose proof (nodup_fst_save_list (width := 32)) as H. unfold save_list in H.
    rewrite map_map in H. cbn [fst] in H. rewrite map_id in H. exact H.
  Qed.

  Lemma saves_ctxs_nth_in p (regs : regsT) (Lr : Datatypes.list BinInt.Z.t) : forall ctxs r,
    NoDup Lr -> (forall x, In x Lr -> 1 <= x <= 31) -> (36 * p + 32 <= length ctxs)%nat -> In r Lr ->
    nth (36 * p + Z.to_nat r) (saves_ctxs p regs (List.map (fun r => (r, 4 * r)) Lr) ctxs) (bits.of_Z 32 0) = getReg regs r.
  Proof.
    induction Lr as [|r0 Lr IH]; intros ctxs r Hnd Hrg Hlen Hin; [destruct Hin|].
    cbn [List.map saves_ctxs fold_left].
    change (nth (36 * p + Z.to_nat r)
              (saves_ctxs p regs (List.map (fun r => (r, 4 * r)) Lr)
                 (setn (36 * p + Z.to_nat (4 * r0 / 4)) (getReg regs r0) ctxs)) (bits.of_Z 32 0) = getReg regs r).
    assert (Hd: Z.to_nat (4 * r0 / 4) = Z.to_nat r0) by (rewrite Z.mul_comm, Z.div_mul by lia; reflexivity).
    rewrite Hd.
    assert (Hr0 := Hrg r0 (or_introl eq_refl)).
    assert (Hlen1 : length (setn (36 * p + Z.to_nat r0) (getReg regs r0) ctxs) = length ctxs).
    { apply length_setn. lia. }
    apply NoDup_cons_iff in Hnd as [Hnotin Hnd'].
    destruct Hin as [<-|Hin].
    - rewrite (nth_saves_ctxs_far p regs (List.map (fun r => (r, 4 * r)) Lr)).
      + apply nth_setn_same. lia.
      + intros ro Hro. apply in_map_iff in Hro as (x & <- & Hx). cbn [snd].
        assert (Hdx: Z.to_nat (4 * x / 4) = Z.to_nat x) by (rewrite Z.mul_comm, Z.div_mul by lia; reflexivity).
        rewrite Hdx. assert (Hx' := Hrg x (or_intror Hx)).
        assert (Hne: x <> r0) by (intro E; subst; exact (Hnotin Hx)).
        split; [lia|]. rewrite Hlen1. lia.
    - rewrite IH; auto.
      + intros x Hx. apply Hrg. right. exact Hx.
      + rewrite Hlen1. exact Hlen.
  Qed.

  Lemma length_saves_save_list p (regs : regsT) ctxs :
    (36 * p + 35 <= length ctxs)%nat -> length (saves_ctxs p regs save_list ctxs) = length ctxs.
  Proof.
    intros Hl. apply length_saves_ctxs. intros ro Hro. cbv [save_list] in Hro.
    apply in_map_iff in Hro as (x & <- & Hx). cbn [snd].
    pose proof (save_regs_range (width := 32) x Hx) as Rg.
    assert (Hd: Z.to_nat (4 * x / 4) = Z.to_nat x) by (rewrite Z.mul_comm, Z.div_mul by lia; reflexivity).
    rewrite Hd. lia.
  Qed.

  Lemma nth_entry_saved p (regs : regsT) h ctxs r :
    (36 * p + 35 <= length ctxs)%nat -> In r save_regs ->
    nth (36 * p + Z.to_nat r) (entry_ctxs p regs h ctxs) (bits.of_Z 32 0) = getReg regs r.
  Proof.
    intros Hl Hr.
    assert (Hrg := save_regs_range (width := 32) r Hr).
    assert (Hr2 : r <> 2) by (intro E; subst; exact (not_in_save_regs_2 Hr)).
    assert (Hl32 : (36 * p + 32 <= length ctxs)%nat) by lia.
    pose proof (length_saves_save_list p regs ctxs Hl) as Hl1.
    unfold entry_ctxs.
    rewrite nth_setn_other by solve_len2.
    rewrite nth_setn_other by solve_len2.
    rewrite nth_setn_other by solve_len2.
    rewrite nth_setn_other by solve_len2.
    exact (saves_ctxs_nth_in p regs save_regs ctxs r nodup_save_regs
             (fun x Hx => save_regs_range (width := 32) x Hx) Hl32 Hr).
  Qed.

  Lemma nth_entry_32 p (regs : regsT) h ctxs :
    (36 * p + 35 <= length ctxs)%nat ->
    nth (36 * p + 32) (entry_ctxs p regs h ctxs) (bits.of_Z 32 0) = ZToReg (h_mepc h).
  Proof.
    intros Hl. pose proof (length_saves_save_list p regs ctxs Hl) as Hl1.
    unfold entry_ctxs.
    rewrite nth_setn_other by solve_len2.
    rewrite nth_setn_other by solve_len2.
    rewrite nth_setn_same by solve_len2.
    reflexivity.
  Qed.

  Lemma bit31_small (z : Z) : bitSlice z 31 32 = 0 -> z mod 2 ^ 32 < 2 ^ 31.
  Proof.
    intros H. rewrite riscv.Utility.BitSlice.bitSlice_alt in H by lia.
    change (2 ^ (32 - 31)) with 2 in H. change (2 ^ 31) with 2147483648 in *. change (2 ^ 32) with 4294967296.
    Z.div_mod_to_equations. lia.
  Qed.

  (** Trap synchrone (bit 31 de [mcause] nul) : le contexte rangé par [trap_entry] n'est pas celui d'une interruption. *)
  Lemma irq_of_entry p (regs : regsT) h ctxs :
    (36 * p + 35 <= length ctxs)%nat -> bitSlice (h_mcause h) 31 32 = 0 ->
    irq_of (entry_ctxs p regs h ctxs) p = false.
  Proof.
    intros Hl Hc. pose proof (length_saves_save_list p regs ctxs Hl) as Hl1.
    unfold irq_of, entry_ctxs.
    rewrite nth_setn_other by solve_len2.
    rewrite nth_setn_same by solve_len2.
    apply is_irq_small.
    pose proof (bit31_small _ Hc) as Hs.
    change (Zmod.unsigned (Zmod.of_Z (2 ^ 32) (h_mcause h)) < 2 ^ 31).
    rewrite Zmod.unsigned_of_Z. exact Hs.
  Qed.

  Lemma mci_of_trap (h' h0 : HW) md pc cause info :
    of_hw h' = of_hw (trap_hw_i h0 md pc cause info) -> 0 <= cause < 2 ^ 31 -> bitSlice (h_mcause h') 31 32 = 0.
  Proof.
    intros E Hc. pose proof (f_equal r_mci E) as E1. cbv [of_hw r_mci] in E1.
    change (32 - 1) with 31 in E1. rewrite E1. cbv [trap_hw_i]. cbn [h_mcause].
    exact (@bitSlice_small_hi 32 cause 31 32 Hc ltac:(lia) ltac:(lia)).
  Qed.

  Lemma nth_entry_other p q k (regs : regsT) h ctxs :
    (36 * p + 35 <= length ctxs)%nat -> p <> q -> (k < 36)%nat ->
    nth (36 * q + k) (entry_ctxs p regs h ctxs) (bits.of_Z 32 0) = nth (36 * q + k) ctxs (bits.of_Z 32 0).
  Proof.
    intros Hl Hpq Hk.
    assert (Hsl: forall ro, In ro save_list -> (36 * p + Z.to_nat (snd ro / 4) <> 36 * q + k /\
                                              36 * p + Z.to_nat (snd ro / 4) < length ctxs)%nat).
    { intros ro Hro. cbv [save_list] in Hro. apply in_map_iff in Hro as (x & <- & Hx). cbn [snd].
      pose proof (save_regs_range (width := 32) x Hx) as Rg.
      assert (Hd: Z.to_nat (4 * x / 4) = Z.to_nat x) by (rewrite Z.mul_comm, Z.div_mul by lia; reflexivity).
      rewrite Hd. split; lia. }
    pose proof (length_saves_save_list p regs ctxs Hl) as Hl1.
    unfold entry_ctxs.
    rewrite nth_setn_other by solve_len2.
    rewrite nth_setn_other by solve_len2.
    rewrite nth_setn_other by solve_len2.
    rewrite nth_setn_other by solve_len2.
    exact (nth_saves_ctxs_far p regs save_list ctxs _ Hsl).
  Qed.
  (** ** L'invariant bon-plus *)
  (** C4a, C4c : la routine PMP d'un processus (mot 0 de son contexte) est celle de son programme (producteur < 0x3000 : 0x60,
      consommateur sinon : 0x9C). *)

  Definition CtxAll (npn : nat) (ctxs : list word) : Prop :=
    (forall q, (q < npn)%nat ->
      USt3 (nth (36 * q + 32) ctxs (bits.of_Z 32 0)) (nth (36 * q + 1) ctxs (bits.of_Z 32 0))
           (nth (36 * q + 8) ctxs (bits.of_Z 32 0))) /\
    (forall q, (q < npn)%nat -> PcCfg (nth (36 * q) ctxs (bits.of_Z 32 0)) (nth (36 * q + 32) ctxs (bits.of_Z 32 0))).

  Lemma CtxAll_CtxCfg npn ctxs : CtxAll npn ctxs -> CtxCfg npn ctxs.
  Proof.
    intros (_ & HB) q Hq. destruct (HB q Hq) as (B2 & B0 & B1).
    destruct (Z_lt_dec (Zmod.unsigned (nth (36 * q + 32) ctxs (bits.of_Z 32 0))) 0x2000) as [Hl2 | Hge2].
    - right; right. exact (B2 Hl2).
    - destruct (Z_lt_dec (Zmod.unsigned (nth (36 * q + 32) ctxs (bits.of_Z 32 0))) 0x3000) as [Hl | Hge].
      + left. exact (B0 (conj (proj1 (Z.nlt_ge _ _) Hge2) Hl)).
      + right; left. apply B1. lia.
  Qed.

  Lemma PmpDyn_Any lo npn curp ctxs h0 : (W2N curp < npn)%nat -> PmpDyn lo npn curp ctxs h0 -> PmpAny h0.
  Proof.
    intros Hc (HC & HPA & Hl & _). unfold PmpAny, PmpC.
    destruct (HC _ Hc) as [E | [E | E] ]; rewrite E in Hl; [left | right; left | right; right]; exact (conj Hl HPA).
  Qed.

  Definition Good2 (P : Params) (s : MPrivMachine) : Prop :=
    exists curp ctxs qs R m0 mc0 h0,
      s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn P curp ctxs qs R m0 mc0 h0 /\
      PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
      RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
      USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) /\
      CtxAll (pr_npn P) ctxs /\ PmpPc (RiscvMachine.getPc m0) h0.

  (** A4 : le lien avec l'exécution abstraite.  [Good2L P cs s] : [s] est un bon état ([Good2]) dont l'état concret
      abstrait [(ctxs, qs, curp)] est atteint depuis l'état abstrait [cs] par une exécution [CRun] de [KIso]. *)
  Definition cs_of (curp : word) (ctxs : list word) (qs : list (list word * list word)) : CS :=
    mkCS ctxs qs (W2N curp).

  Definition AbsRun (P : Params) (cs cs' : CS) : Prop :=
    exists as_, CRun (pr_npn P) (pr_nen P) (pr_capn P) (pr_doms P) (pr_srcs P) (pr_dsts P) cs as_ cs'.

  (** Les deux actions abstraites d'une phase, en fonction des registres [regs] à la trap et du réglage [h] des CSR
      (c'est [entry_ctxs] qui range les registres dans le contexte du processus [p]) : l'action [Compute] porte le mot
      a1 sauvegardé, l'action décodée lit les arguments de l'appel dans les mêmes contextes. *)
  Definition phase_acts (p : nat) (regs : regsT) (h : HW) (ctxs : list word) (nen : nat) : list (AbsKernel.Action (V := word)) :=
    [AbsKernel.Act p (AbsKernel.Compute (fun _ => nth (36 * p + 11) (entry_ctxs p regs h ctxs) (bits.of_Z 32 0)));
     decode_k (entry_ctxs p regs h ctxs) p nen].

  Definition Good2L (P : Params) (cs : CS) (s : MPrivMachine) : Prop :=
    exists curp ctxs qs R m0 mc0 h0,
      s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn P curp ctxs qs R m0 mc0 h0 /\
      PmpAny h0 /\ UHi (RiscvMachine.getMem m0) /\
      RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) /\
      USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) /\
      CtxAll (pr_npn P) ctxs /\ PmpPc (RiscvMachine.getPc m0) h0 /\ AbsRun P cs (cs_of curp ctxs qs).

  Lemma Good2L_Good2 P cs s : Good2L P cs s -> Good2 P s.
  Proof.
    intros (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & H1 & H2 & H3 & H4 & H5 & H6 & _).
    exists curp, ctxs, qs, R, m0, mc0, h0. exact (conj Hs (conj HD (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 H6))))))).

  Qed.

  Lemma entry_outside p (regs : regsT) h ctxs i :
    (36 * p + 35 <= length ctxs)%nat -> ((i < 36 * p)%nat \/ (36 * p + 36 <= i)%nat) ->
    nth i (entry_ctxs p regs h ctxs) (bits.of_Z 32 0) = nth i ctxs (bits.of_Z 32 0).
  Proof.
    intros Hl Hi.
    pose proof (Nat.div_mod_eq i 36) as Hdm. pose proof (Nat.mod_upper_bound i 36 ltac:(lia)) as Hmu.
    assert (Hq : (i / 36 <> p)%nat) by (intro E; lia).
    replace i with (36 * (i / 36) + i mod 36)%nat by lia.
    exact (nth_entry_other p (i / 36) (i mod 36) regs h ctxs Hl ltac:(lia) (Nat.mod_upper_bound i 36 ltac:(lia))).
  Qed.

  Lemma USt3_align (w r1 r8 : word) : USt3 w r1 r8 -> ZToReg (Z.land (Zmod.unsigned w) (-4)) = w.
  Proof. exact (ust_align w r1 r8). Qed.

  Lemma trapsite_ctx pcE (r : regsT) :
    TrapSite pcE r -> USt3 (Zmod.add (ZToReg pcE : word) (bits.of_Z 32 4)) (getReg r 1) (getReg r 8).
  Proof. exact (site_ctx pcE r). Qed.

  Lemma pccfg_site pcE (r : regsT) (cfg : word) :
    SnipPc pcE (Zmod.unsigned cfg) -> TrapSite pcE r ->
    PcCfg cfg (Zmod.add (ZToReg pcE : word) (bits.of_Z 32 4)).
  Proof. exact (site_cfg pcE r cfg). Qed.

  (** Au-dessus de [lo], la mémoire après le cycle est celle de l'état d'arrivée du trap (mêmes octets présents ou absents). *)
  Lemma hi_transport (Fk' : mem32 -> Prop) (mQ Tm Fm : mem32) (lo : Z) :
    (Fk' * eq mQ)%sep Fm ->
    (forall x : word, lo <= Zmod.unsigned x -> ~ footprint_overapprox Fk' x) ->
    (forall x, map.get mQ x <> None -> map.get mQ x = map.get Tm x) ->
    (forall x : word, lo <= Zmod.unsigned x -> map.get Tm x <> None -> map.get mQ x <> None) ->
    forall x : word, lo <= Zmod.unsigned x ->
      (map.get Tm x <> None -> map.get Fm x <> None) /\ (map.get Tm x = None -> map.get Fm x = None).
  Proof.
    intros (m1 & m2 & (Hm & Hd) & HF' & Hq2) Hk' H1 H2 x Hx. subst m2.
    rewrite Hm, map.get_putmany_dec.
    split.
    - intros Hn. pose proof (H2 x Hx Hn) as Hq.
      destruct (map.get mQ x) as [v|] eqn:E; [discriminate|exfalso; exact (Hq eq_refl)].
    - intros Ht. destruct (map.get mQ x) as [v|] eqn:E.
      + exfalso. assert (Hq: map.get mQ x <> None) by (rewrite E; discriminate).
        pose proof (H1 x Hq) as H1x. rewrite E in H1x. rewrite Ht in H1x. discriminate.
      + destruct (map.get m1 x) as [v|] eqn:E1; [|reflexivity].
        exfalso. apply (Hk' x Hx). exists m1, v. split; [exact HF'|exact E1].
  Qed.
  Lemma mod36 p k : (k < 36)%nat -> ((36 * p + k) mod 36 = k)%nat.
  Proof.
    intros Hk. replace (36 * p + k)%nat with (k + p * 36)%nat by lia.
    first [rewrite Nat.Div0.mod_add | rewrite Nat.mod_add by lia]. apply Nat.mod_small. exact Hk.
  Qed.

  Lemma In_save_regs_1 : In 1 save_regs.
  Proof. vm_compute. left. reflexivity. Qed.
  Lemma In_save_regs_8 : In 8 save_regs.
  Proof. vm_compute. repeat (try (left; reflexivity); right). Qed.

  Lemma good2_after_cycle_w (P : Params) curp ctxs qs R m0 mc0 h0 (h' : HW) (b_in b' : MetricRiscvMachine) mQ sf pcE :
    Stat2 P -> Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAll (pr_npn P) ctxs ->
    h_mpp h' = 0 -> Z.shiftl (h_mtvec h') (-2) = Z.shiftl (h_mtvec h0) (-2) ->
    h_pmpcfg0 h' = h_pmpcfg0 h0 -> h_pmpaddr0 h' = h_pmpaddr0 h0 -> h_pmpaddr1 h' = h_pmpaddr1 h0 ->
    h_pmpaddr2 h' = h_pmpaddr2 h0 -> h_pmpaddr3 h' = h_pmpaddr3 h0 ->
    KPostP P curp ctxs qs (eq mQ) (getRegs b_in) h' b' -> ExitP P curp h' b' sf ->
    CfgOfPc pcE (h_pmpcfg0 h0) ->
    h_mepc h' = pcE -> TrapSite pcE (getRegs b_in) -> UHi (getMem b_in) ->
    bitSlice (h_mcause h') 31 32 = 0 ->
    (forall x, map.get mQ x <> None -> map.get mQ x = map.get (getMem b_in) x) ->
    (forall x : word, pr_lo P <= Zmod.unsigned x -> map.get (getMem b_in) x <> None -> map.get mQ x <> None) ->
    exists curp' ctxs' qs' R' m mc h2,
      (sf = mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User /\ Dyn P curp' ctxs' qs' R' m mc h2 /\
       PmpAny h2 /\ UHi (RiscvMachine.getMem m) /\
       RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) /\
       USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8) /\
       CtxAll (pr_npn P) ctxs' /\ PmpPc (RiscvMachine.getPc m) h2 /\ AbsRun P (cs_of curp ctxs qs) (cs_of curp' ctxs' qs')) /\
      W2N curp' = ((W2N curp + 1) mod pr_npn P)%nat /\
      (length qs' = pr_nen P /\
       agree_abs (pr_npn P) (pr_nen P) (absOf ctxs' qs')
         (AbsKernel.step (fun p => W2N (nth p (pr_doms P) (bits.of_Z 32 0))) (fun e => W2N (nth e (pr_srcs P) (bits.of_Z 32 0)))
            (fun e => W2N (nth e (pr_dsts P) (bits.of_Z 32 0))) (pr_capn P)
            (absOf (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) qs)
            (decode_k (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) (W2N curp) (pr_nen P)))) /\
      ctxs_k (W2N curp) (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) ctxs' /\
      RiscvMachine.getPc m = ZToReg (Z.land (Zmod.unsigned (nth (36 * W2N curp' + 32) ctxs' (bits.of_Z 32 0))) (-4)) /\
      (forall r, In r save_regs -> getReg (RiscvMachine.getRegs m) r = nth (36 * W2N curp' + Z.to_nat r) ctxs' (bits.of_Z 32 0)) /\
      CRun (pr_npn P) (pr_nen P) (pr_capn P) (pr_doms P) (pr_srcs P) (pr_dsts P) (cs_of curp ctxs qs)
        (phase_acts (W2N curp) (getRegs b_in) h' ctxs (pr_nen P)) (cs_of curp' ctxs' qs').
  Proof.
    intros HS2 HD Hpmp Hctx Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE Hsc Hmepc Hsite Hhi Hmci HQ1 HQ2.
    destruct HS2 as (HS & Hlo & HR00).
    destruct (good_after_cycle_x P curp ctxs qs R m0 mc0 h0 h' (getRegs b_in) (eq mQ) b' sf HS HD Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE)
      as (curp' & ctxs' & qs' & m & mc & h2 & Hsf & HD' & Hq' & Habs & Htrap & Hpc & Hregs & Hnp & Hf0 & Hf1 & Hf2 & Hf3 & Hf4).
    pose proof HD' as HD'c.
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbn [pr_lo pr_npn] in *.
    cbv [Stat] in HS. cbv [Dyn] in HD, HD'.
    destruct HS as (Hne & Hcap & Hnp0 & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
    destruct HD' as (Hl1' & Hl2' & Hcur' & Hinv' & Hok0' & Hent' & Hmscr' & Hksp' & HF0' & Hsub0' & Hregs0' & Hvalid0' & Hwr' & HPD').
    set (p := W2N curp) in *.
    assert (Hlen_e : length (entry_ctxs p (getRegs b_in) h' ctxs) = (36 * npn)%nat).
    { rewrite length_entry_ctxs by (rewrite Hl1; lia). exact Hl1. }
    pose proof Htrap as Htrap0.
    destruct (ctxs_k_sync _ _ _ (irq_of_entry p (getRegs b_in) h' ctxs ltac:(rewrite Hl1; lia) Hmci) Htrap) as (Htl & Htu & Htpc).
    assert (Hslot : forall q k, (k < 36)%nat -> k <> 11%nat -> (q <> p \/ k <> 32%nat) -> (q < npn)%nat ->
              nth (36 * q + k) ctxs' (bits.of_Z 32 0) = nth (36 * q + k) (entry_ctxs p (getRegs b_in) h' ctxs) (bits.of_Z 32 0)).
    { intros q k Hk H11 Hqk Hq. apply Htu; [rewrite Hlen_e; lia| rewrite mod36 by exact Hk; exact H11 | intro E; destruct Hqk as [Hqk|Hqk]; lia]. }
    destruct Hctx as (HctxA & HctxB).
    assert (HC'A : forall q, (q < npn)%nat ->
      USt3 (nth (36 * q + 32) ctxs' (bits.of_Z 32 0)) (nth (36 * q + 1) ctxs' (bits.of_Z 32 0))
           (nth (36 * q + 8) ctxs' (bits.of_Z 32 0))).
    { intros q Hq.
      destruct (Nat.eq_dec p q) as [Hpq|Hpq].
      - subst q.
        rewrite (Hslot p 1%nat ltac:(lia) ltac:(lia) ltac:(right; lia) Hq).
        rewrite (Hslot p 8%nat ltac:(lia) ltac:(lia) ltac:(right; lia) Hq).
        rewrite Htpc, nth_entry_32 by (rewrite Hl1; lia).
        change (nth (36 * p + 1) _ _) with (nth (36 * p + Z.to_nat 1) (entry_ctxs p (getRegs b_in) h' ctxs) (bits.of_Z 32 0)).
        rewrite (nth_entry_saved p (getRegs b_in) h' ctxs 1) by (try exact In_save_regs_1; rewrite Hl1; lia).
        change (nth (36 * p + 8) _ _) with (nth (36 * p + Z.to_nat 8) (entry_ctxs p (getRegs b_in) h' ctxs) (bits.of_Z 32 0)).
        rewrite (nth_entry_saved p (getRegs b_in) h' ctxs 8) by (try exact In_save_regs_8; rewrite Hl1; lia).
        rewrite Hmepc. exact (trapsite_ctx pcE _ Hsite).
      - rewrite (Hslot q 32%nat ltac:(lia) ltac:(lia) ltac:(left; lia) Hq).
        rewrite (Hslot q 1%nat ltac:(lia) ltac:(lia) ltac:(right; lia) Hq).
        rewrite (Hslot q 8%nat ltac:(lia) ltac:(lia) ltac:(right; lia) Hq).
        rewrite (nth_entry_other p q 32%nat _ _ ctxs ltac:(rewrite Hl1; lia) Hpq ltac:(lia)).
        rewrite (nth_entry_other p q 1%nat _ _ ctxs ltac:(rewrite Hl1; lia) Hpq ltac:(lia)).
        rewrite (nth_entry_other p q 8%nat _ _ ctxs ltac:(rewrite Hl1; lia) Hpq ltac:(lia)).
        exact (HctxA q Hq). }
    assert (Hcfgq : forall q, (q < npn)%nat -> nth (36 * q) ctxs' (bits.of_Z 32 0) = nth (36 * q) ctxs (bits.of_Z 32 0)).
    { intros q Hq. pose proof (Hslot q 0%nat ltac:(lia) ltac:(lia) ltac:(right; lia) Hq) as E.
      rewrite Nat.add_0_r in E. rewrite E.
      exact (nth_entry_ctxs_zero p (getRegs b_in) h' ctxs npn q Hcur Hq Hl1). }
    assert (HC'B : forall q, (q < npn)%nat -> PcCfg (nth (36 * q) ctxs' (bits.of_Z 32 0)) (nth (36 * q + 32) ctxs' (bits.of_Z 32 0))).
    { intros q Hq. rewrite (Hcfgq q Hq).
      destruct (Nat.eq_dec p q) as [Hpq|Hpq].
      - subst q.
        rewrite Htpc, nth_entry_32 by (rewrite Hl1; lia).
        rewrite Hmepc.
        destruct HPD as (HPDc & _ & HPDl & _).
        refine (pccfg_site pcE (getRegs b_in) _ _ Hsite).
        destruct Hsc as (Hsc2 & Hsc0 & Hsc1).
        refine (conj (fun Hlt => _) (conj (fun Hlt => _) (fun Hge => _))).
        + exact (snip_of_cfg2 _ (HPDc _ Hcur) (eq_trans (eq_sym HPDl) (Hsc2 Hlt))).
        + exact (snip_of_cfg0 _ (HPDc _ Hcur) (eq_trans (eq_sym HPDl) (Hsc0 Hlt))).
        + exact (snip_of_cfg1 _ (HPDc _ Hcur) (eq_trans (eq_sym HPDl) (Hsc1 Hge))).
      - rewrite (Hslot q 32%nat ltac:(lia) ltac:(lia) ltac:(left; lia) Hq).
        rewrite (nth_entry_other p q 32%nat _ _ ctxs ltac:(rewrite Hl1; lia) Hpq ltac:(lia)).
        exact (HctxB q Hq). }
    assert (HC' : CtxAll npn ctxs') by exact (conj HC'A HC'B).
    assert (Hlink2 : CRun npn nen capn doms srcs dsts (mkCS ctxs qs p) (phase_acts p (getRegs b_in) h' ctxs nen) (mkCS ctxs' qs' (W2N curp'))).
    { cbn [pr_nen pr_npn pr_doms pr_srcs pr_dsts pr_capn] in Habs.
      destruct Habs as (Hqn & Hag).
      assert (S1 : CStep npn nen capn doms srcs dsts (mkCS ctxs qs p)
                (AbsKernel.Act p (AbsKernel.Compute (fun _ => nth (36 * p + 11) (entry_ctxs p (getRegs b_in) h' ctxs) (bits.of_Z 32 0))))
                (mkCS (entry_ctxs p (getRegs b_in) h' ctxs) qs p)).
      { refine (CUser npn nen capn doms srcs dsts (mkCS ctxs qs p) (entry_ctxs p (getRegs b_in) h' ctxs) _ _).
        - cbn [cctxs]. rewrite Hlen_e, Hl1. reflexivity.
        - intros i Hi. cbn [cctxs ccur] in *. apply entry_outside; [rewrite Hl1; lia|exact Hi]. }
      assert (S2 : CStep npn nen capn doms srcs dsts (mkCS (entry_ctxs p (getRegs b_in) h' ctxs) qs p)
                (decode_k (entry_ctxs p (getRegs b_in) h' ctxs) p nen)
                (mkCS ctxs' qs' ((p + 1) mod npn))).
      { refine (KIso.CTrap npn nen capn doms srcs dsts (mkCS (entry_ctxs p (getRegs b_in) h' ctxs) qs p) ctxs' qs' _ _ _).
        - cbn [cctxs]. exact Htl.
        - cbn [cqs]. rewrite Hqn, Hl2. reflexivity.
        - cbn [cctxs cqs ccur]. exact Hag. }
      unfold phase_acts. eapply CRcons; [exact S1|]. eapply CRcons; [exact S2|]. rewrite Hq'. apply CRnil. }
    assert (Hlink : exists as_, CRun npn nen capn doms srcs dsts (mkCS ctxs qs p) as_ (mkCS ctxs' qs' (W2N curp'))) by (eexists; exact Hlink2).
    assert (Hkfk' : forall x : word, lo <= Zmod.unsigned x -> ~ footprint_overapprox (Fk pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                 cur cbase qbase tdom tsrc tdst curp' ctxs' qs' doms srcs dsts npn capn) x).
    { intros x Hx Hov. pose proof (Hklt curp' ctxs' qs' Hl1' Hl2' Hinv' x (or_introl Hov)). lia. }
    exists curp', ctxs', qs', (eq mQ), m, mc, h2.
    split; [|exact (conj Hq' (conj Habs (conj Htrap0 (conj Hpc (conj Hregs Hlink2)))))].
    refine (conj Hsf (conj HD'c _)).
    pose proof (hi_transport _ mQ (getMem b_in) (getMem m) lo HF0' Hkfk' HQ1 HQ2) as Hht.
    destruct Hhi as (Hram & Hledn).
    assert (Hu' : USt3 (RiscvMachine.getPc m) (getReg (RiscvMachine.getRegs m) 1) (getReg (RiscvMachine.getRegs m) 8)).
    { pose proof (HC'A (W2N curp') ltac:(lia)) as Hu. (* l'état repris est un point sain *)
      rewrite Hpc.
      rewrite (USt3_align _ _ _ Hu).
      pose proof (Hregs 1 In_save_regs_1) as H1. pose proof (Hregs 8 In_save_regs_8) as H8.
      change (Z.to_nat 1) with 1%nat in H1. change (Z.to_nat 8) with 8%nat in H8.
      rewrite H1, H8. exact Hu. }
    assert (Hpcc : PmpPc (RiscvMachine.getPc m) h2).
    { pose proof (HC'B (W2N curp') ltac:(lia)) as Hb.
      pose proof (HC'A (W2N curp') ltac:(lia)) as Hu.
      rewrite Hpc, (USt3_align _ _ _ Hu).
      unfold PmpPc. rewrite Hf0. destruct Hb as (Hb2 & Hb0 & Hb1).
      refine (conj (fun Hlt => _) (conj (fun Hlt => _) (fun Hge => _))).
      - rewrite (Hb2 Hlt). reflexivity.
      - rewrite (Hb0 Hlt). reflexivity.
      - rewrite (Hb1 Hge). reflexivity. }
    refine (conj _ (conj _ (conj Hnp (conj Hu' (conj HC' (conj Hpcc Hlink)))))).
    - exact (PmpDyn_Any lo npn curp' ctxs' h2 Hcur' HPD').
    - split.
      + intros x Hx. refine (proj1 (Hht x _) (Hram x Hx)). lia.
      + refine (proj2 (Hht (pcZ 0x1001200c) _) Hledn).
        unfold pcZ. rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia).
        pose proof (Hlo). lia.
  Qed.

  Lemma good2_after_cycle (P : Params) curp ctxs qs R m0 mc0 h0 (h' : HW) (b_in b' : MetricRiscvMachine) mQ sf pcE :
    Stat2 P -> Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAll (pr_npn P) ctxs ->
    h_mpp h' = 0 -> Z.shiftl (h_mtvec h') (-2) = Z.shiftl (h_mtvec h0) (-2) ->
    h_pmpcfg0 h' = h_pmpcfg0 h0 -> h_pmpaddr0 h' = h_pmpaddr0 h0 -> h_pmpaddr1 h' = h_pmpaddr1 h0 ->
    h_pmpaddr2 h' = h_pmpaddr2 h0 -> h_pmpaddr3 h' = h_pmpaddr3 h0 ->
    KPostP P curp ctxs qs (eq mQ) (getRegs b_in) h' b' -> ExitP P curp h' b' sf ->
    CfgOfPc pcE (h_pmpcfg0 h0) ->
    h_mepc h' = pcE -> TrapSite pcE (getRegs b_in) -> UHi (getMem b_in) ->
    bitSlice (h_mcause h') 31 32 = 0 ->
    (forall x, map.get mQ x <> None -> map.get mQ x = map.get (getMem b_in) x) ->
    (forall x : word, pr_lo P <= Zmod.unsigned x -> map.get (getMem b_in) x <> None -> map.get mQ x <> None) ->
    Good2L P (cs_of curp ctxs qs) sf.
  Proof.
    intros HS2 HD Hpmp Hctx Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE Hsc Hmepc Hsite Hhi Hmci HQ1 HQ2.
    destruct (good2_after_cycle_w P curp ctxs qs R m0 mc0 h0 h' b_in b' mQ sf pcE HS2 HD Hpmp Hctx Hmpp Hbase
                Hp0 Hp1 Hp2 Hp3 Hp4 HK HE Hsc Hmepc Hsite Hhi Hmci HQ1 HQ2)
      as (curp' & ctxs' & qs' & R' & m & mc & h2 & HG & _).
    exists curp', ctxs', qs', R', m, mc, h2. exact HG.
  Qed.
  Lemma TrapAny_mode lg h t : TrapAny lg h t -> t.(mpmode) = Machine.
  Proof.
    intros (m & mc & (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht & _) & _). rewrite Ht. reflexivity.
  Qed.

  (** Sûreté du noyau : le cycle du noyau est sûr depuis tout état d'arrivée de trap d'un état bon. *)
  Definition KSafe (P : Params) : Prop :=
    forall curp ctxs qs R m0 mc0 h0 sl lg t,
      Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 ->
      PC (Kset_of P curp ctxs qs) (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
      TrapState h0 sl t -> TrapAny lg h0 t -> RT t PostU.

  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Theorem loop_step2 (P : Params) curp ctxs qs R m0 mc0 h0 :
    Stat2 P -> Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) ->
    RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) ->
    USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) ->
    CtxAll (pr_npn P) ctxs -> PmpPc (RiscvMachine.getPc m0) h0 -> KSafe P ->
    Phase (Kset_of P curp ctxs qs) h0
      (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User)
      (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User)
      (fun _ t => Next P (Good2L P (cs_of curp ctxs qs)) t).
  Proof.
    intros HS2 HD Hpmp Hhi Hnpc Hu Hctx Hpcc HKS.
    pose proof HS2 as HS2c. destruct HS2 as (HS & Hlo & HR00).
    pose proof HS as HS0. pose proof HD as HD0.
    pose proof (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2c HD Hhi) as HE0.
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbv [Kset_of].
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (HUT : UT s0 (fun t => t.(mpmode) = Machine /\ TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t)).
    { refine (UTs_weak _ _ _ (user_ut Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hu) _ s0 _).
      - intros t Ht. exact (conj (TrapAny_mode _ _ _ (proj1 Ht)) (proj1 Ht)).
      - refine (conj (proj1 Hok0) (ex_intro _ m0 (ex_intro _ mc0 _))).
        refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    pose proof (prot_of_range (Hw := eq_refl) (of_hw h0) lo _ Hwr (Hklt curp ctxs qs Hl1 Hl2 Hinv)) as Hprot.
    pose proof (phase_of_UT (Hw := eq_refl) _ s0 h0 (fun t => t.(mpmode) = Machine /\ TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t) (proj1 Hok0) eq_refl eq_refl
                  Hprot (fun t Ht => proj1 Ht) s0 HUT (PC_refl _ _) Hvalid0) as Hph.
    eapply Phase_mono; [| exact Hph].
    intros sl t HPC HTS HP.
    pose proof (HKS curp ctxs qs R m0 mc0 h0 sl _ t HD0 Hpmp HPC HTS (proj2 HP)) as HRT.
    pose proof (leaf_cycle pf shi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
                  R slo R00 m0 mc0 h0 entry ie it sl t Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 (proj1 HPD)
                  Hok0 Hent Hmscr (Hksp _ Hcur) Hea Her (Hdisj _ Hcur) Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4
                  (Hcodefar _ Hcur) Hca Hcb HF0 Hsub0 Hregs0 Hvalid0 HPC (TrapState_G _ _ _ HTS) HRT) as HQ.
    unfold Qcycle in HQ. destruct HQ as (b_in & h' & mQ & Ht & HQ1 & HQ2 & b1 & Hb1pc & Hrt1).
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht' & _).
    pose proof (f_equal mpcsrs (eq_trans (eq_sym Ht) Ht')) as Hcs.
    assert (Hp0 : h_pmpcfg0 h' = h_pmpcfg0 h0) by exact (f_equal r_pmpcfg0 Hcs).
    assert (Hp1 : h_pmpaddr0 h' = h_pmpaddr0 h0) by exact (f_equal r_pmpaddr0 Hcs).
    assert (Hp2 : h_pmpaddr1 h' = h_pmpaddr1 h0) by exact (f_equal r_pmpaddr1 Hcs).
    assert (Hp3 : h_pmpaddr2 h' = h_pmpaddr2 h0) by exact (f_equal r_pmpaddr2 Hcs).
    assert (Hp4 : h_pmpaddr3 h' = h_pmpaddr3 h0) by exact (f_equal r_pmpaddr3 Hcs).
    assert (Hbase : Z.shiftl (h_mtvec h') (-2) = Z.shiftl (h_mtvec h0) (-2)) by exact (f_equal r_mtvb Hcs).
    assert (Hmpp : h_mpp h' = 0) by exact (f_equal r_mpp Hcs).
    (* les informations du point d'arrêt *)
    destruct (proj2 HP) as (m & mc & HTS2 & pcE & Hpcm & Hsite & Hsc & HUE & Hlg0).
    destruct HTS2 as (cause2 & info2 & mach2 & mc2 & _ & _ & _ & Hc2 & _ & Ht2 & _ & _ & Hr2 & Hm2 & Hx2 & _).
    cbn [mpbase getMachine] in Hr2, Hm2, Hx2, Ht2.
    pose proof (eq_trans (eq_sym Ht) Ht2) as Hbt.
    assert (Hbin : b_in = mkMetricRiscvMachine mach2 mc2) by exact (f_equal mpbase Hbt).
    pose proof (f_equal mpcsrs Hbt) as Hcs2.
    assert (Hmepc : h_mepc h' = pcE).
    { pose proof (f_equal r_mepc Hcs2) as E. cbn in E. rewrite E. cbv [trap_hw_i]. cbn [h_mepc].
      rewrite Hpcm. unfold pcZ.
      pose proof (site_range _ _ Hsite) as (Hs1 & Hs2 & Hs3); rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia); exact Hs3. }
    destruct HUE as (_ & _ & _ & _ & _ & Hram & _ & _ & Hled0 & _ & _).
    exists b_in, h'. split; [exact Ht|].
    exists b1. split; [exact Hb1pc|].
    eapply RT_bind; [exact Hrt1|].
    intros s (b' & Hs & HK & sf & HE & HRs). apply RT_done.
    exists b', sf. split; [exact Hs|]. split; [|exact HRs].
    refine (good2_after_cycle _ curp ctxs qs R m0 mc0 h0 h' b_in b' mQ sf pcE HS2c HD0 Hpmp Hctx Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE
              Hsc Hmepc _ _ _ HQ1 _).
    - rewrite Hbin. change (TrapSite pcE (RiscvMachine.getRegs mach2)). rewrite Hr2. exact Hsite.
    - rewrite Hbin. change (UHi (RiscvMachine.getMem mach2)). rewrite Hm2. exact (conj Hram Hled0).
    - exact (mci_of_trap _ _ _ _ _ _ Hcs2 Hc2).
    - intros x Hx Hn.
      apply (HQ2 x); [|exact Hn].
      intro Hov. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x (or_introl Hov)). change (lo <= Zmod.unsigned x) in Hx. lia.
  Qed.
  (** Le système peut exécuter autant de phases qu'on veut depuis tout bon état. *)
  Theorem live_all2 (P : Params) : Stat2 P -> KSafe P -> forall n s, Good2 P s -> Live P n s.
  Proof.
    intros HS2 HKS n. induction n as [|n IH]; intros s Hg; [exact I|].
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hu & Hctx & Hpc).
    exists curp, ctxs, qs, R, m0, mc0, h0. split; [exact Hs|]. split; [exact HD|].
    subst s.
    pose proof (loop_step2 P curp ctxs qs R m0 mc0 h0 HS2 HD Hpmp Hhi Hnpc Hu Hctx Hpc HKS) as Hph.
    eapply Phase_mono; [| exact Hph].
    intros sl t _ _ HN. exact (Next_mono P _ _ t (fun sf Hg => IH sf (Good2L_Good2 P _ sf Hg)) HN).
  Qed.

  (** A4 : [LiveA P n cs s] est [Live] avec, pour chaque phase, le lien [CRun] (un pas [CUser] suivi d'un pas
      [CTrap]) entre l'état abstrait de la phase précédente [cs] et celui de [s]. *)
  Fixpoint LiveA (P : Params) (n : nat) (cs : CS) (s : MPrivMachine) : Prop :=
    match n with
    | O => True
    | S n' => exists curp ctxs qs R m0 mc0 h0,
        s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn P curp ctxs qs R m0 mc0 h0 /\
        AbsRun P cs (cs_of curp ctxs qs) /\
        Phase (Kset_of P curp ctxs qs) h0 s s (fun _ t => Next P (LiveA P n' (cs_of curp ctxs qs)) t)
    end.

  Lemma Good2_Good2L P s : Good2 P s -> exists cs, Good2L P cs s.
  Proof.
    intros (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & H1 & H2 & H3 & H4 & H5 & H6).
    exists (cs_of curp ctxs qs).
    exists curp, ctxs, qs, R, m0, mc0, h0.
    refine (conj Hs (conj HD (conj H1 (conj H2 (conj H3 (conj H4 (conj H5 (conj H6 _)))))))).
    exists []. apply CRnil.
  Qed.

  Theorem live_allA (P : Params) : Stat2 P -> KSafe P -> forall n cs s, Good2L P cs s -> LiveA P n cs s.
  Proof.
    intros HS2 HKS n. induction n as [|n IH]; intros cs s Hg; [exact I|].
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD & Hpmp & Hhi & Hnpc & Hu & Hctx & Hpc & Hlink).
    exists curp, ctxs, qs, R, m0, mc0, h0. refine (conj Hs (conj HD (conj Hlink _))).
    subst s.
    pose proof (loop_step2 P curp ctxs qs R m0 mc0 h0 HS2 HD Hpmp Hhi Hnpc Hu Hctx Hpc HKS) as Hph.
    eapply Phase_mono; [| exact Hph].
    intros sl t _ _ HN. exact (Next_mono P _ _ t (fun sf Hg => IH _ sf Hg) HN).
  Qed.

  (** Du démarrage : le premier état utilisateur est bon. *)
  Theorem boot_good2 (P : Params) (mb : RiscvMachine.RiscvMachine) (h : HW) curp ctxs qs R :
    pr_lo P = 0x4000 -> pr_entry P = ZToReg 0x100 -> ZToReg 0x840 = ctx_of (pr_cbase P) (W2N curp) ->
    @hw_okM 32 h -> DynBoot P curp ctxs qs R mb -> UHi (RiscvMachine.getMem mb) -> CtxAll (pr_npn P) ctxs ->
    Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0)) = 0x60 ->
    forall s0, StRet (boot_regs (RiscvMachine.getRegs mb) h) (RiscvMachine.getMem mb)
                 (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 -> Good2 P s0.
  Proof.
    intros Hlo Hentry Hctx Hok DB Hhi Hctxall Hc0 s0 Hs0.
    destruct Hs0 as (Hok1 & m & mc & Hs & Hpc & Hnp' & Hr & Hm & Hx & Hlg).
    destruct m as [r0 p0 n0 m0 x0 l0 t0].
    cbn [RiscvMachine.getPc RiscvMachine.getNextPc RiscvMachine.getRegs RiscvMachine.getMem
         RiscvMachine.getXAddrs] in Hpc, Hnp', Hr, Hm, Hx.
    subst r0 m0 x0.
    destruct (boot_first h) as (Hscr & Htt & _ & Hmode & _ & _).
    assert (Hmode' : decodePrivMode (h_mpp (hboot h)) = User) by exact Hmode.
    rewrite Hmode' in Hs.
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbn [pr_lo pr_entry pr_cbase] in Hlo, Hentry, Hctx.
    cbv [DynBoot] in DB.
    destruct DB as (Hl1 & Hl2 & Hcur & Hinv & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0).
    exists curp, ctxs, qs, R, (RiscvMachine.mkRiscvMachine (boot_regs (RiscvMachine.getRegs mb) h) p0 n0
                                 (RiscvMachine.getMem mb) (RiscvMachine.getXAddrs mb) l0 t0), mc, (hfirst h).
    split; [exact Hs|].
    refine (conj _ (conj _ (conj Hhi (conj _ (conj _ (conj Hctxall _)))))).
    - cbv [Dyn].
      refine (conj Hl1 (conj Hl2 (conj Hcur (conj Hinv (conj (conj Hok1 (eq_refl : h_mprv (hfirst h) = 0)) (conj _ (conj _ (conj Hksp (conj HF0 (conj Hsub0
                (conj _ (conj Hvalid0 (conj _ _))))))))))))).
      + rewrite Hentry. exact (eq_sym Htt).
      + rewrite Hscr. exact Hctx.
      + exact (ri_boot_regs _ _ Hregs0).
      + rewrite Hlo. exact (boot_first_pmp (width := 32) h).
      + refine (conj (CtxAll_CtxCfg _ _ Hctxall) (conj (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))) (conj _ _))).
        * rewrite Hc0. reflexivity.
        * rewrite Hlo. lia.
    - left. exact (conj eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
    - change (n0 = Zmod.add p0 (bits.of_Z 32 4)). rewrite Hpc, Hnp'. reflexivity.
    - cbn [RiscvMachine.getPc]. rewrite Hpc. exact (ust_init _ _).
    - unfold PmpPc. cbn [RiscvMachine.getPc]. rewrite Hpc. refine (conj (fun Hl => _) (conj (fun _ => _) (fun Hge => _))).
      + exfalso. vm_compute in Hl. discriminate Hl.
      + reflexivity.
      + exfalso. cbv in Hge. exact (Hge eq_refl).
  Qed.

  Theorem boot_live2 (P : Params) (mb : RiscvMachine.RiscvMachine) (h : HW) curp ctxs qs R :
    Stat2 P -> KSafe P -> pr_lo P = 0x4000 -> pr_entry P = ZToReg 0x100 -> ZToReg 0x840 = ctx_of (pr_cbase P) (W2N curp) ->
    @hw_okM 32 h -> DynBoot P curp ctxs qs R mb -> UHi (RiscvMachine.getMem mb) -> CtxAll (pr_npn P) ctxs ->
    Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0)) = 0x60 ->
    forall s0, StRet (boot_regs (RiscvMachine.getRegs mb) h) (RiscvMachine.getMem mb)
                 (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
    forall n, Live P n s0.
  Proof.
    intros HS2 HKS Hlo Hentry Hctx Hok DB Hhi Hctxall Hc0 s0 Hs0 n.
    exact (live_all2 P HS2 HKS n s0 (boot_good2 P mb h curp ctxs qs R Hlo Hentry Hctx Hok DB Hhi Hctxall Hc0 s0 Hs0)).
  Qed.

  (** A4 : depuis l'amorçage, il existe un état abstrait initial [cs] tel que le système exécute autant de phases
      qu'on veut, chacune liée à un pas abstrait [CUser] puis [CTrap]. *)
  Theorem boot_liveA (P : Params) (mb : RiscvMachine.RiscvMachine) (h : HW) curp ctxs qs R :
    Stat2 P -> KSafe P -> pr_lo P = 0x4000 -> pr_entry P = ZToReg 0x100 -> ZToReg 0x840 = ctx_of (pr_cbase P) (W2N curp) ->
    @hw_okM 32 h -> DynBoot P curp ctxs qs R mb -> UHi (RiscvMachine.getMem mb) -> CtxAll (pr_npn P) ctxs ->
    Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0)) = 0x60 ->
    forall s0, StRet (boot_regs (RiscvMachine.getRegs mb) h) (RiscvMachine.getMem mb)
                 (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
    exists cs, forall n, LiveA P n cs s0.
  Proof.
    intros HS2 HKS Hlo Hentry Hctx Hok DB Hhi Hctxall Hc0 s0 Hs0.
    destruct (Good2_Good2L P s0 (boot_good2 P mb h curp ctxs qs R Hlo Hentry Hctx Hok DB Hhi Hctxall Hc0 s0 Hs0)) as (cs & Hg).
    exists cs. intros n. exact (live_allA P HS2 HKS n cs s0 Hg).
  Qed.
End Loop2.
