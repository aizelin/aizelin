(** * J8 (partiel) : le bouclage des phases.

    [loop_step] : depuis un état utilisateur « bon » (les hypothèses de [KChain4.user_phase_cycle], regroupées
    dans [Dyn] pour les données qui changent et [Stat] pour la disposition qui ne change pas), toute exécution
    de la phase utilisateur se termine par un trap, le cycle du noyau s'applique, et **tous les états
    utilisateur atteints à la sortie du noyau sont de nouveau « bons »** ([good_after_cycle]) : le noyau
    n'a modifié ni le code d'entrée (exécutable, grâce à [RexE]), ni les mots [ksp] des contextes
    ([ctxs_rel]), ni les CSR de configuration (vecteur de trap, PMP), et il a rendu le contexte du processus
    suivant dans [mscratch].

    [Live n s] : le système peut exécuter [n] phases complètes à partir de [s] ; [live_all] : si toute
    exécution utilisateur d'un état bon est sûre (hypothèse [UT]), alors [Live n s] pour tout [n]. *)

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
Require Import KSend KRecv KArr Kernel KTrapIrq KCompile KLink KIso KEnd KChain KStore KDom KChain2 KConf KChain4 KTrapG.
Require Import processor.KernelPmpProc processor.KernelUProd processor.KernelProt processor.KernelPmpSnip.
Require Import processor.PrivPlatform processor.CsrSpec processor.KernelRT processor.KernelTrip processor.KernelSaves
  processor.KernelEntry processor.KernelExit processor.KernelRoundtrip processor.KernelForget processor.KernelTramp
  processor.KernelUser processor.KernelConf processor.KernelConf2 processor.KernelPhase processor.Transfer processor.KernelProt.
Require Import bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars bedrock2.footpr.
Require compiler.SeparationLogic compiler.regs_initialized.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import riscv.Utility.runsToNonDet.

Open Scope Z_scope. Open Scope string_scope. Open Scope ilist_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.localsH32. Existing Instance KCompile.localsH32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Existing Instance coqutil.Map.SortedListString.map.
Existing Instance coqutil.Map.SortedListString.ok.

Section Loop.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.
  Local Notation word := (bits 32).
  Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).
  Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).

  (** Les paramètres de l'image : adresses du noyau, de la pile, des tables ; code d'entrée ; borne [lo] au-dessus
      de laquelle la PMP permet d'écrire. *)
  Record Params := mkParams {
    pr_pf : word; pr_shi : word; pr_slo : word;
    pr_cur : word; pr_cbase : word; pr_qbase : word; pr_tdom : word; pr_tsrc : word; pr_tdst : word;
    pr_ne : word; pr_cap : word;
    pr_doms : list word; pr_srcs : list word; pr_dsts : list word;
    pr_npn : nat; pr_nen : nat; pr_capn : nat;
    pr_R00 : mem32 -> Prop; pr_entry : word; pr_ie : Z; pr_it : Z; pr_lo : Z }.

  (** Ce qui ne change pas d'une phase à l'autre : la disposition de l'image. *)
  Definition Stat (P : Params) : Prop :=
    let 'mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo := P in
    ne = N2W nen /\ cap = N2W capn /\ (0 < npn)%nat /\
    length doms = npn /\ length srcs = nen /\ length dsts = nen /\
    Z.of_nat (npn + nen + capn)%nat < 2 ^ 20 /\
    req_stack_size_kernel <= Zmod.unsigned (Zmod.sub shi slo) / SeparationLogic.bytes_per_word /\
    Zmod.unsigned (Zmod.sub shi slo) mod SeparationLogic.bytes_per_word = 0 /\
    Zmod.unsigned entry mod 4 = 0 /\ Zmod.unsigned entry + 4 * 42 < 2 ^ 32 /\
    (forall p, (p < npn)%nat ->
       Zmod.unsigned (ctx_of cbase p) + 144 <= Zmod.unsigned entry \/
       Zmod.unsigned entry + 168 <= Zmod.unsigned (ctx_of cbase p)) /\
    Utility.remu (tramp_of entry ie) (ZToReg 4) = ZToReg 0 /\
    Zmod.unsigned (tramp_of entry ie) mod 4 = 0 /\
    Utility.add (adv (tramp_of entry ie) 9) (ZToReg it) = Zmod.add pf (bits.of_Z 32 f_rel_pos_kernel) /\
    Utility.remu (Zmod.add pf (bits.of_Z 32 f_rel_pos_kernel)) (ZToReg 4) = ZToReg 0 /\
    Zmod.unsigned (Zmod.add pf (bits.of_Z 32 f_rel_pos_kernel)) mod 4 = 0 /\
    Zmod.unsigned (ret_of entry) mod 4 = 0 /\
    Zmod.unsigned shi mod 4 = 0 /\ Zmod.unsigned shi + 144 <= 2 ^ 32 /\
    (forall p, (p < npn)%nat ->
       forall b, footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM pf instrs_kernel)
                                  (RexE entry ie it)) b ->
         forall o, zone_p o -> forall i, (i < 4)%nat ->
           b <> Zmod.add (slot (ctx_of cbase p) o) (bits.of_Z 32 (Z.of_nat i))) /\
    Zmod.unsigned cbase mod 4 = 0 /\ Zmod.unsigned cbase + 144 * Z.of_nat npn <= 2 ^ 32 /\
    (* le noyau est entièrement au-dessous de [lo], quelles que soient les données *)
    (forall curp ctxs qs,
       length ctxs = (36 * npn)%nat -> length qs = nen ->
       (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = capn)%nat) ->
       forall x, Kset pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                   cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn x ->
                 Zmod.unsigned x < lo).

  (** C4a, C4c : la PMP du processus courant.  Le mot 0 de son contexte est l'adresse de sa routine de réglage ;
      [pmpcfg0] est la configuration qu'elle désigne, les registres d'adresse sont ceux de cette configuration. *)
  Definition PmpDyn (lo : Z) (npn : nat) (curp : word) (ctxs : list word) (h0 : HW) : Prop :=
    CtxCfg npn ctxs /\ PmpA h0 /\ h_pmpcfg0 h0 = cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0))) /\
    lo <= 0x4000.

  (** Ce qui change : les données du noyau et l'état de la machine utilisateur. *)
  Definition Dyn (P : Params) (curp : word) (ctxs : list word) (qs : list (list word * list word))
    (R : mem32 -> Prop) (m0 : RiscvMachine.RiscvMachine) (mc0 : Platform.MetricLogging.MetricLog) (h0 : HW) : Prop :=
    let 'mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo := P in
    length ctxs = (36 * npn)%nat /\ length qs = nen /\ (W2N curp < npn)%nat /\
    (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = capn)%nat) /\
    @hw_okM 32 h0 /\ entry = trap_target h0 /\
    ZToReg (h_mscratch h0) = ctx_of cbase (W2N curp) /\
    (forall p, (p < npn)%nat -> nth (36 * p + 35) ctxs (bits.of_Z 32 0) = shi) /\
    (Separation.sep (Fk pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                       cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn) R)
      (RiscvMachine.getMem m0) /\
    PropSet.subset (footpr.footpr (Separation.sep (compiler.SeparationLogic.program RV32IM pf instrs_kernel)
                                     (RexE entry ie it)))
                   (PropSet.of_list (RiscvMachine.getXAddrs m0)) /\
    regs_initialized.regs_initialized (RiscvMachine.getRegs m0) /\
    ValidB m0 /\
    pmp_writable_from (of_hw h0) lo /\ PmpDyn lo npn curp ctxs h0.

  Definition Good (P : Params) (s : MPrivMachine) : Prop :=
    exists curp ctxs qs R m0 mc0 h0,
      s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn P curp ctxs qs R m0 mc0 h0.

  Definition Kset_of (P : Params) (curp : word) (ctxs : list word) (qs : list (list word * list word)) : word -> Prop :=
    let 'mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo := P in
    Kset pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
      cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn.

  (** Après le trap : le noyau s'exécute en sécurité jusqu'à la sortie, et les états utilisateur atteints
      satisfont [G] (et sont sûrs jusqu'au prochain mode non-Machine). *)
  Definition Next (P : Params) (G : MPrivMachine -> Prop) (t : MPrivMachine) : Prop :=
    exists b_in h', t = mkMPrivMachine b_in (of_hw h') Machine /\
      exists b1 : MetricRiscvMachine,
        getPc b1 = Zmod.add (pr_pf P) (bits.of_Z 32 f_rel_pos_kernel) /\
        RT (mkMPrivMachine b1 (of_hw (hclr (hs_mscratch h' 0))) Machine)
           (fun s => exists b' sf, s = mkMPrivMachine b' (of_hw (hclr (hs_mscratch h' 0))) Machine /\ G sf /\ RT sf PostU).

  Lemma Next_mono P (G G' : MPrivMachine -> Prop) t :
    (forall s, G s -> G' s) -> Next P G t -> Next P G' t.
  Proof.
    intros HG (b_in & h' & Ht & b1 & Hpc & Hrt). exists b_in, h'. split; [exact Ht|].
    exists b1. split; [exact Hpc|].
    eapply RT_bind; [exact Hrt|]. intros s (b' & sf & Hs & Hg & Hr). apply RT_done.
    exists b', sf. split; [exact Hs|]. split; [apply HG; exact Hg|exact Hr].
  Qed.

  (** ** Les champs de configuration survivent au trap et au noyau *)
  Lemma pmp_wf_eq (cs1 cs2 : PrivRegs) lo :
    r_pmpcfg0 cs1 = r_pmpcfg0 cs2 -> r_pmpaddr0 cs1 = r_pmpaddr0 cs2 -> r_pmpaddr1 cs1 = r_pmpaddr1 cs2 ->
    r_pmpaddr2 cs1 = r_pmpaddr2 cs2 -> r_pmpaddr3 cs1 = r_pmpaddr3 cs2 ->
    pmp_writable_from cs1 lo -> pmp_writable_from cs2 lo.
  Proof.
    intros E0 E1 E2 E3 E4 H. unfold pmp_writable_from in *.
    rewrite <- E0, <- E1, <- E2, <- E3, <- E4. exact H.
  Qed.

  Lemma pmp_wf_mono (cs : PrivRegs) lo lo' : lo <= lo' -> pmp_writable_from cs lo' -> pmp_writable_from cs lo.
  Proof.
    intros Hle H i l h Hi Hr Hw. destruct (H i l h Hi Hr Hw) as [A B]. split; [lia | exact B].
  Qed.

  (** Les mots [ksp] (indice 35) des contextes ne sont pas touchés par [trap_entry]. *)
  Lemma nth_saves_ctxs_far p (regs : regsT) L : forall ctxs i,
    (forall ro, In ro L -> (36 * p + Z.to_nat (snd ro / 4) <> i /\ 36 * p + Z.to_nat (snd ro / 4) < length ctxs)%nat) ->
    nth i (saves_ctxs p regs L ctxs) (bits.of_Z 32 0) = nth i ctxs (bits.of_Z 32 0).
  Proof.
    induction L as [|ro L IH]; intros ctxs i H; [reflexivity|].
    cbn [saves_ctxs fold_left].
    change (nth i (saves_ctxs p regs L (setn (36 * p + Z.to_nat (snd ro / 4)) (getReg regs (fst ro)) ctxs)) (bits.of_Z 32 0)
            = nth i ctxs (bits.of_Z 32 0)).
    destruct (H ro (or_introl eq_refl)) as [Hne Hlt].
    rewrite IH.
    - apply nth_setn_other; [exact Hlt|lia].
    - intros ro' Hro'. destruct (H ro' (or_intror Hro')) as [A B]. split; [exact A|].
      rewrite length_setn by exact Hlt. exact B.
  Qed.

  Ltac solve_len := first [ lia | (rewrite length_setn; solve_len) ].

  Lemma nth_entry_ctxs_ksp p (regs : regsT) (h : HW) ctxs npn j :
    (p < npn)%nat -> (j < npn)%nat -> length ctxs = (36 * npn)%nat ->
    nth (36 * j + 35) (entry_ctxs p regs h ctxs) (bits.of_Z 32 0) = nth (36 * j + 35) ctxs (bits.of_Z 32 0).
  Proof.
    intros Hp Hj Hl.
    assert (Hsl: forall ro, In ro save_list -> (36 * p + Z.to_nat (snd ro / 4) <> 36 * j + 35 /\
                                              36 * p + Z.to_nat (snd ro / 4) < length ctxs)%nat).
    { intros ro Hro. cbv [save_list] in Hro. apply in_map_iff in Hro as [ r [ <- Hr ] ]. cbn [snd].
      pose proof (save_regs_range (width := 32) r Hr) as Rg.
      assert (Hd: Z.to_nat (4 * r / 4) = Z.to_nat r) by (rewrite Z.mul_comm, Z.div_mul by lia; reflexivity).
      rewrite Hd. split; lia. }
    assert (Hl0: length (saves_ctxs p regs save_list ctxs) = length ctxs).
    { apply length_saves_ctxs. intros ro Hro. destruct (Hsl ro Hro) as [_ H2]. exact H2. }
    unfold entry_ctxs.
    rewrite nth_setn_other by solve_len.
    rewrite nth_setn_other by solve_len.
    rewrite nth_setn_other by solve_len.
    rewrite nth_setn_other by solve_len.
    exact (nth_saves_ctxs_far p regs save_list ctxs _ Hsl).
  Qed.

  (** La postcondition du noyau et l'état de sortie, pour les paramètres [P]. *)
  Definition KPostP (P : Params) (curp : word) (ctxs : list word) (qs : list (list word * list word))
    (R' : mem32 -> Prop) (regs_in : regsT) (h' : HW) (b' : MetricRiscvMachine) : Prop :=
    let 'mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo := P in
    KPostM pf (ret_of entry) slo shi (RdataK shi (args8 cur cbase qbase tdom tsrc tdst ne cap) R00) (RexE entry ie it)
      cur cbase qbase tdom tsrc tdst curp (entry_ctxs (W2N curp) regs_in h' ctxs) qs doms srcs dsts npn nen capn R' b'.

  Definition ExitP (P : Params) (curp : word) (h' : HW) (b' : MetricRiscvMachine) (sf : MPrivMachine) : Prop :=
    let 'mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo := P in
    ExitFinalA (ret_of entry) (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)))
      (hclr (hs_mscratch h' 0)) b' sf.

  (** ** Le cycle du noyau rétablit les hypothèses de la phase suivante *)
  Lemma good_after_cycle_x (P : Params) curp ctxs qs R m0 mc0 h0 (h' : HW) (regs_in : regsT) R' (b' : MetricRiscvMachine) sf :
    Stat P -> Dyn P curp ctxs qs R m0 mc0 h0 ->
    h_mpp h' = 0 -> Z.shiftl (h_mtvec h') (-2) = Z.shiftl (h_mtvec h0) (-2) ->
    h_pmpcfg0 h' = h_pmpcfg0 h0 -> h_pmpaddr0 h' = h_pmpaddr0 h0 -> h_pmpaddr1 h' = h_pmpaddr1 h0 ->
    h_pmpaddr2 h' = h_pmpaddr2 h0 -> h_pmpaddr3 h' = h_pmpaddr3 h0 ->
    KPostP P curp ctxs qs R' regs_in h' b' -> ExitP P curp h' b' sf ->
    exists curp' ctxs' qs' m mc h2,
      sf = mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h2) User /\
      Dyn P curp' ctxs' qs' R' m mc h2 /\
      W2N curp' = ((W2N curp + 1) mod pr_npn P)%nat /\
      (length qs' = pr_nen P /\
       agree_abs (pr_npn P) (pr_nen P) (absOf ctxs' qs')
         (AbsKernel.step (fun p => W2N (nth p (pr_doms P) (bits.of_Z 32 0))) (fun e => W2N (nth e (pr_srcs P) (bits.of_Z 32 0)))
            (fun e => W2N (nth e (pr_dsts P) (bits.of_Z 32 0))) (pr_capn P)
            (absOf (entry_ctxs (W2N curp) regs_in h' ctxs) qs) (decode_k (entry_ctxs (W2N curp) regs_in h' ctxs) (W2N curp) (pr_nen P)))) /\
      ctxs_k (W2N curp) (entry_ctxs (W2N curp) regs_in h' ctxs) ctxs' /\
      RiscvMachine.getPc m = ZToReg (Z.land (Zmod.unsigned (nth (36 * W2N curp' + 32) ctxs' (bits.of_Z 32 0))) (-4)) /\
      (forall r, In r save_regs -> getReg (RiscvMachine.getRegs m) r = nth (36 * W2N curp' + Z.to_nat r) ctxs' (bits.of_Z 32 0)) /\
      RiscvMachine.getNextPc m = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) /\
      h_pmpcfg0 h2 = cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp') ctxs' (bits.of_Z 32 0))) /\ PmpA h2.
  Proof.
    intros HS HD Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE.
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbv [KPostP] in HK. cbv [ExitP] in HE.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HCfg & HPA & HCL & HLo).
    destruct HK as (mH' & nextctx & ctxs' & qs' & Hargs & Hpc & Hsep & Hnx & Hrel & Hlq & Hinv' & Hag & Hmok).
    destruct HE as (regs'' & h'' & z128 & z8 & z0 & Hst & Hl128 & Hl8 & Hl0 & Hcfg0 & Hh'' & Hsp & Hregs & Hinit).
    destruct Hst as (Hok1 & m & mc & Hsf & Hpc1 & Hnp1 & Hr1 & Hm1 & Hx1 & Hlg1).
    unfold LowerPipeline.machine_ok in Hmok.
    destruct Hmok as (Hmem & Hsub & Hal4' & Hnpc' & Hinit' & Hsp' & Hvalid).
    subst h''.
    assert (Hp32 : 2 ^ 32 = 4294967296) by reflexivity.
    assert (Hp20 : 2 ^ 20 = 1048576) by reflexivity.
    assert (Hpn : ((W2N curp + 1) mod npn < npn)%nat) by (apply Nat.mod_upper_bound; lia).
    assert (Hw2n : W2N (N2W ((W2N curp + 1) mod npn)) = ((W2N curp + 1) mod npn)%nat).
    { apply W2N_N2W. lia. }
    assert (Hmode : decodePrivMode (h_mpp (hs_pmp (hs_mscratch (hs_mepc (hs_mscratch (hclr (hs_mscratch h' 0))
                      (Zmod.unsigned (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)))))
                      (Z.land z128 (-4)))
                      (Zmod.unsigned (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)))))
                      (cfg_of_snip z0))) = User).
    { rewrite h_mpp_hs_pmp. cbv [hs_mscratch hs_mepc]. cbn [h_mpp]. rewrite h_mpp_hclr. cbn [h_mpp]. rewrite Hmpp. reflexivity. }
    pose proof Hrel as Hrel0.
    destruct (ctxs_k_unch _ _ _ Hrel) as (Hrl & Hru).
    assert (Hlen_e : length (entry_ctxs (W2N curp) regs_in h' ctxs) = (36 * npn)%nat).
    { rewrite length_entry_ctxs by (rewrite Hl1; lia). exact Hl1. }
    pose proof (sep_eq_mem _ _ _ _ Hmem Hsep) as HM2'.
    eassert (Harr3 : (array scalar32 (bits.of_Z 32 4) cbase ctxs' * ?[R3])%sep (getMem b')).
    { unfold KArrs in HM2'. ecancel_assumption. }
    assert (Hz0v : z0 = Zmod.unsigned (nth (36 * ((W2N curp + 1) mod npn)) ctxs' (bits.of_Z 32 0))).
    { assert (Hq0 : Memory.load_Z (getMem b') (slot (ctx_of cbase ((W2N curp + 1) mod npn)) (4 * Z.of_nat 0)) 4
                    = Some (Zmod.unsigned (nth (36 * ((W2N curp + 1) mod npn) + 0) ctxs' (bits.of_Z 32 0)))).
      { exact (ctx_load_val cbase ctxs' ((W2N curp + 1) mod npn) 0 _ _ ltac:(rewrite Hrl, Hlen_e; lia) Harr3). }
      pose proof (eq_trans (eq_sym Hl0) Hq0) as E. injection E as E. rewrite Nat.add_0_r in E. exact E. }
    assert (HCfg' : CtxCfg npn ctxs').
    { intros j Hj.
      assert (Hnth : nth (36 * j) ctxs' (bits.of_Z 32 0) = nth (36 * j) ctxs (bits.of_Z 32 0)).
      { rewrite Hru.
        - exact (nth_entry_ctxs_zero (W2N curp) regs_in h' ctxs npn j Hcur Hj Hl1).
        - rewrite Hlen_e. lia.
        - rewrite Nat.mul_comm, Nat.mod_mul by lia. lia.
        - lia. }
      rewrite Hnth. exact (HCfg j Hj). }
    destruct HPA as (HA0 & HA1 & HA2 & HA3).
    exists (N2W ((W2N curp + 1) mod npn)), ctxs', qs', m, mc.
    eexists. split.
    - rewrite Hsf. rewrite Hmode. reflexivity.
    - refine (conj _ _).
      { cbv [Dyn].
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))))))))).
      + rewrite Hrl. exact Hlen_e.
      + exact Hlq.
      + rewrite Hw2n. exact Hpn.
      + exact Hinv'.
      + split; [exact Hok1 |].   (* isa-conf2 lot C : mret vers U remet MPRV à 0 *)
        cbv [mret_hw]. cbn [h_mprv]. cbv [mret_mprv]. rewrite h_mpp_hs_pmp. cbv [hs_mscratch hs_mepc]. cbn [h_mpp]. rewrite h_mpp_hclr. cbn [h_mpp]. rewrite Hmpp. reflexivity.
      + unfold trap_target.
        change (h_mtvec (mret_hw (hs_pmp (hs_mscratch (hs_mepc (hs_mscratch (hclr (hs_mscratch h' 0)) _) _) _) _))) with (h_mtvec h').
        rewrite Hbase, Hent. reflexivity.
      + change (h_mscratch (mret_hw (hs_pmp (hs_mscratch (hs_mepc (hs_mscratch (hclr (hs_mscratch h' 0)) _) _) _) _)))
          with (Zmod.unsigned (Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat)))).
        rewrite (ZToReg_unsigned (Hw := eq_refl)). unfold ctx_of. rewrite Hw2n. reflexivity.
      + intros j Hj.
        assert (Hm35 : ((36 * j + 35) mod 36 = 35)%nat).
        { replace (36 * j + 35)%nat with (35 + j * 36)%nat by lia.
          first [rewrite Nat.Div0.mod_add | rewrite Nat.mod_add by lia]. reflexivity. }
        rewrite Hru.
        * rewrite (nth_entry_ctxs_ksp (W2N curp) regs_in h' ctxs npn j Hcur Hj Hl1).
          exact (Hksp j Hj).
        * rewrite Hlen_e. lia.
        * rewrite Hm35. lia.
        * lia.
      + rewrite Hm1. pose proof (sep_eq_mem _ _ _ _ Hmem Hsep) as HM2.
        unfold Fk, Aker, Bker. ecancel_assumption.
      + rewrite Hx1. exact Hsub.
      + rewrite Hr1. exact Hinit.
      + unfold ValidB. rewrite Hm1, Hx1. exact Hvalid.
      + apply (pmp_wf_mono _ lo 0x4000 HLo). apply (pmp_writable_P (width := 32)); [ exact (cfg_of_snip_ok z0 Hcfg0) | reflexivity .. ].
      + refine (conj HCfg' (conj _ (conj _ HLo))).
        * exact (conj eq_refl (conj eq_refl (conj eq_refl eq_refl))).
        * rewrite Hw2n, <- Hz0v. reflexivity.
      }
      { pose proof (sep_eq_mem _ _ _ _ Hmem Hsep) as HM2.
        set (q := ((W2N curp + 1) mod npn)%nat) in *.
        assert (Hlq' : (36 * q + 35 < length ctxs')%nat) by (rewrite Hrl, Hlen_e; lia).
        eassert (Harr2 : (array scalar32 (bits.of_Z 32 4) cbase ctxs' * ?[R2])%sep (getMem b')).
        { unfold KArrs in HM2. ecancel_assumption. }
        assert (Hz128 : Memory.load_Z (getMem b') (slot (ctx_of cbase q) (4 * Z.of_nat 32)) 4
                        = Some (Zmod.unsigned (nth (36 * q + 32) ctxs' (bits.of_Z 32 0)))).
        { exact (ctx_load_val cbase ctxs' q 32 _ _ ltac:(lia) Harr2). }
        assert (Hzz : z128 = Zmod.unsigned (nth (36 * q + 32) ctxs' (bits.of_Z 32 0))).
        { pose proof (eq_trans (eq_sym Hl128) Hz128) as E. injection E as E. exact E. }
        rewrite Hw2n.
        refine (conj eq_refl (conj (conj Hlq Hag) (conj Hrel0 (conj _ (conj _ (conj _ _)))))).
        - rewrite Hpc1. cbv [hs_mscratch hs_mepc]. cbn [h_mepc]. rewrite h_mepc_hclr. cbn [h_mepc]. rewrite Hzz. reflexivity.
        - intros r Hr.
          assert (Hrg := save_regs_range (width := 32) r Hr).
          assert (Hzr : Memory.load_Z (getMem b') (slot (ctx_of cbase q) (4 * r)) 4
                        = Some (Zmod.unsigned (nth (36 * q + Z.to_nat r) ctxs' (bits.of_Z 32 0)))).
          { replace (4 * r) with (4 * Z.of_nat (Z.to_nat r)) by lia.
            exact (ctx_load_val cbase ctxs' q (Z.to_nat r) _ _ ltac:(lia) Harr2). }
          rewrite Hr1. rewrite (Hregs r _ Hr Hzr).
          apply Zmod.unsigned_inj. rewrite (unsigned_int32ToReg (Hw := eq_refl)).
          + reflexivity.
          + apply bits.unsigned_range; lia.
        - rewrite Hnp1, Hpc1. reflexivity.
        - refine (conj _ (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))). rewrite <- Hz0v. reflexivity. }
  Qed.

  Lemma good_after_cycle (P : Params) curp ctxs qs R m0 mc0 h0 (h' : HW) (regs_in : regsT) R' (b' : MetricRiscvMachine) sf :
    Stat P -> Dyn P curp ctxs qs R m0 mc0 h0 ->
    h_mpp h' = 0 -> Z.shiftl (h_mtvec h') (-2) = Z.shiftl (h_mtvec h0) (-2) ->
    h_pmpcfg0 h' = h_pmpcfg0 h0 -> h_pmpaddr0 h' = h_pmpaddr0 h0 -> h_pmpaddr1 h' = h_pmpaddr1 h0 ->
    h_pmpaddr2 h' = h_pmpaddr2 h0 -> h_pmpaddr3 h' = h_pmpaddr3 h0 ->
    KPostP P curp ctxs qs R' regs_in h' b' -> ExitP P curp h' b' sf ->
    Good P sf.
  Proof.
    intros. destruct (good_after_cycle_x P curp ctxs qs R m0 mc0 h0 h' regs_in R' b' sf H H0 H1 H2 H3 H4 H5 H6 H7 H8 H9)
      as (c & xx & qq & m & mc & h2 & Hs & HD & _).
    exists c, xx, qq, R', m, mc, h2. split; assumption.
  Qed.

  (** ** Une phase utilisateur suivie du cycle du noyau : les états de sortie sont de nouveau bons *)
  Theorem loop_step (P : Params) curp ctxs qs R m0 mc0 h0 :
    Stat P -> Dyn P curp ctxs qs R m0 mc0 h0 ->
    UT (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User)
       (fun t => t.(mpmode) = Machine /\ RT t PostU) ->
    Phase (Kset_of P curp ctxs qs) h0
      (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User)
      (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User)
      (fun _ t => Next P (Good P) t).
  Proof.
    intros HS HD HUT.
    pose proof HS as HS0. pose proof HD as HD0.
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbv [Kset_of].
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HCfg & HPA & HCL & HLo).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    pose proof (prot_of_range (Hw := eq_refl) (of_hw h0) lo _ Hwr (Hklt curp ctxs qs Hl1 Hl2 Hinv)) as Hprot.
    pose proof (phase_of_UT (Hw := eq_refl) _ s0 h0 (fun t => t.(mpmode) = Machine /\ RT t PostU) (proj1 Hok0) eq_refl eq_refl
                  Hprot (fun t Ht => proj1 Ht) s0 HUT (PC_refl _ _) Hvalid0) as Hph.
    eapply Phase_mono; [| exact Hph].
    intros sl t HPC HTS HP.
    pose proof (leaf_cycle pf shi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
                  R slo R00 m0 mc0 h0 entry ie it sl t Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 HCfg
                  Hok0 Hent Hmscr (Hksp _ Hcur) Hea Her (Hdisj _ Hcur) Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4
                  (Hcodefar _ Hcur) Hca Hcb HF0 Hsub0 Hregs0 Hvalid0 HPC (TrapState_G _ _ _ HTS) (proj2 HP)) as HQ.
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
    exists b_in, h'. split; [exact Ht|].
    exists b1. split; [exact Hb1pc|].
    eapply RT_bind; [exact Hrt1|].
    intros s (b' & Hs & HK & sf & HE & HRs). apply RT_done.
    exists b', sf. split; [exact Hs|]. split; [|exact HRs].
    exact (good_after_cycle _ curp ctxs qs R m0 mc0 h0 h' (RiscvMachine.getRegs (getMachine b_in)) (eq mQ) b' sf
             HS0 HD0 Hmpp Hbase Hp0 Hp1 Hp2 Hp3 Hp4 HK HE).
  Qed.

  (** ** Le système peut exécuter autant de phases qu'on veut *)
  Fixpoint Live (P : Params) (n : nat) (s : MPrivMachine) : Prop :=
    match n with
    | O => True
    | S n' => exists curp ctxs qs R m0 mc0 h0,
        s = mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User /\ Dyn P curp ctxs qs R m0 mc0 h0 /\
        Phase (Kset_of P curp ctxs qs) h0 s s (fun _ t => Next P (Live P n') t)
    end.

  Theorem live_all (P : Params) :
    Stat P ->
    (forall s, Good P s -> UT s (fun t => t.(mpmode) = Machine /\ RT t PostU)) ->
    forall n s, Good P s -> Live P n s.
  Proof.
    intros HS Hsafe n. induction n as [|n IH]; intros s Hg; [exact I|].
    destruct Hg as (curp & ctxs & qs & R & m0 & mc0 & h0 & Hs & HD).
    exists curp, ctxs, qs, R, m0, mc0, h0. split; [exact Hs|]. split; [exact HD|].
    subst s.
    pose proof (loop_step P curp ctxs qs R m0 mc0 h0 HS HD (Hsafe _ (ex_intro _ curp (ex_intro _ ctxs (ex_intro _ qs
                  (ex_intro _ R (ex_intro _ m0 (ex_intro _ mc0 (ex_intro _ h0 (conj eq_refl HD)))))))))) as Hph.
    eapply Phase_mono; [| exact Hph].
    intros sl t _ _ HN. exact (Next_mono P _ _ t IH HN).
  Qed.

End Loop.
