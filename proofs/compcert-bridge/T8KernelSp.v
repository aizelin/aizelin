(** * T8 (lot L2) : de l'exécution du noyau à [ecall_contract], sans hypothèse sur [sp] ni sur la mémoire.

    Les preuves du noyau (proofs/kernel, proofs/priv) ne sont pas modifiées.  Ce fichier reprend la preuve de
    [KChain9.ksafeGW_of_dom] avec une postcondition plus riche ([KSafeGWS]) et la compose sur deux phases.

    DÉMONTRÉ (pour l'image, deux processus, ports de sortie [Hled_img]) :
    - [ksafeGWS_img] : depuis la trappe d'un [ecall], tout cycle du noyau atteint un état de reprise [s] tel que
      [KChain9.NextW] (contexts, [pc], registres sauvegardés), [SpResume] (le [sp] repris est celui du contexte du processus
      suivant : [ctxs[36 q + 2]], lu en mémoire par [dyn_ctx_load] et relié à [ctxs] par [nth_entry_other]) et [KIsoMem.HighSame]
      (rien au-dessus de [pr_lo P] n'a changé) tiennent ensemble pour le même [s] ;
    - [phaseS] : une phase complète (utilisateur jusqu'à la trappe, cycle du noyau) avec ces faits et [PhaseIso], à
      témoins explicites (le [Good2L] existentiel de [good2L_iso_step] ne permet pas de relier deux phases) ;
    - [ecall_exec], [ecall_exec_img] : en [runsTo XS], depuis un bon état, la phase du processus [p], puis celle de l'autre,
      mènent à un état de reprise de [p] dont la machine [m2] a, par rapport à la machine [m] de l'[ecall] : mêmes registres de
      [save_regs] sauf [a1], même [sp] ([nth_entry_2]), [pc] + 4, et même mémoire au-dessus de [pr_lo P] hors pile de l'autre
      processus ([ExecOut]) ;
    - [ecall_contract_exec], [ecall_contract_img] : [ecall_contract] (T8Ext.v) entre tout état réduit en relation ([Rm]) avec
      [m] et tout état réduit en relation avec [m2].  Hypothèses restantes (la liste à jour est celle d'[ecall_contract_img] : [Hread], [Hdiff], [Rz]) ; anciennement :
      [Hdom] (la région [URof P c1] est dans le domaine de la mémoire réelle), [Hcov] (elle couvre tout octet que CompCert
      peut lire : exige que la pile et les données de [p] soient au-dessus de [pr_lo P] et hors de la pile de l'autre
      processus, [c1] étant la configuration PMP de l'autre processus), [Rz] (invariant du réduit).
    - [UEnv_code_same], [CodeReg], [CodeReg_low] : le code et le rodata des deux programmes (0x2000–0x4000, sous [pr_lo P], hors
      de [HighSame]) ont les mêmes octets en deux états [UEnv] ; avec [RamOnly] (phase utilisateur) cela donne le dernier
      conjoint d'[ExecOut], donc la région [URc P c1] = [URof P c1] ∪ [CodeReg].
    - [dyn_cfg], [own_disjoint], [ExecOut] (dernier conjoint) : la configuration PMP de [p] et celle de l autre processus
      viennent des cases de configuration des contextes (conservées par [ctxs_trap]) ; si les snippets des deux contextes
      diffèrent ([Hdiff], hypothèse sur l état de départ), leurs piles sont disjointes ; [Hread] (les octets lus par
      CompCert sont dans la pile de [p] ou dans le code et le rodata) donne alors [Hcov].
    - [DomU], [UEnv_code_mapped], dernier conjoint d'[ExecOut] : la RAM utilisateur [0x4000, 0x8000), le code et le rodata sont
      en mémoire dans la machine de l'[ecall] et dans celle de la reprise ; [Rm DomU] est donc réalisable ([reduce_Rm]) et
      [ecall_contract_img] n'a plus d'hypothèse [Hdom] (la région [URof] est bornée à 0x8000).
    - [Wspec], [abs_local_wspec], [step_other_locals], [decode_actor], dernier conjoint d'[ExecOut] : la valeur [w] de [a1] à la
      reprise est [Wspec P p qs a1 a7 a0] : pour une réception (a7 = 2, endpoint a0 < nen, domaine récepteur de [p]) la tête de la
      file de l'endpoint à la trappe (celle de [qs]), sinon [a1] inchangé.  C'est le contenu du noyau abstrait ([AbsKernel.step],
      [decode], [agree_abs] de [NextW] aux deux cycles : l'action de l'autre processus ne change pas le local de [p]).
    NON DÉMONTRÉ : plus de deux processus ; que [c1] diffère de la configuration de [p] (celle de [p] donne ses octets hors
    de [OwnSt c1], ce que [Hcov] suppose) ;
    le lien entre la valeur [w] de [a1] à la reprise et le message envoyé par l'autre processus (T8Ext.v l'exige pour
    [sys_recv] : [Hw]). *)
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

Require Import KChain9 KChain10 KIsoMem.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.
Local Notation word := (bits 32).
Local Notation regsT := (@Interface.map.rep Z word KCompile.localsL32).

Open Scope Z_scope.

(** La case de [sp] (indice 2) du bloc de [p] dans [entry_ctxs]. *)
Lemma nth_entry_2 (p : nat) (regs : regsT) (h : HW) (ctxs : list word) :
  (36 * p + 35 <= length ctxs)%nat ->
  nth (36 * p + 2) (entry_ctxs p regs h ctxs) (bits.of_Z 32 0) = getReg regs 2.
Proof.
  intros Hl. unfold entry_ctxs.
  assert (Hlen1: length (saves_ctxs p regs save_list ctxs) = length ctxs).
  { apply length_saves_ctxs. intros ro Hro. cbv [save_list] in Hro.
    apply in_map_iff in Hro as [ r [ <- Hr ] ]. cbn [snd].
    pose proof (save_regs_range (width := 32) r Hr) as Rg.
    assert (Hd: Z.to_nat (4 * r / 4) = Z.to_nat r) by (rewrite Z.mul_comm, Z.div_mul by lia; reflexivity).
    rewrite Hd. lia. }
  set (c0 := saves_ctxs p regs save_list ctxs) in *.
  assert (l1: length (setn (36 * p + 2) (getReg regs 2) c0) = length ctxs) by (rewrite length_setn by lia; exact Hlen1).
  assert (l2: length (setn (36 * p + 32) (ZToReg (h_mepc h)) (setn (36 * p + 2) (getReg regs 2) c0)) = length ctxs)
    by (rewrite length_setn by lia; exact l1).
  rewrite nth_setn_other by (try rewrite length_setn; try rewrite length_setn; lia).
  rewrite nth_setn_other by (try rewrite length_setn; lia).
  rewrite nth_setn_other by lia.
  apply nth_setn_same. lia.
Qed.

(** Dans un état [Dyn], le mot [k] du contexte [j] se lit en mémoire. *)
Lemma dyn_ctx_load (P : Params) curp ctxs qs R m mc h :
  Dyn P curp ctxs qs R m mc h -> forall j k, (36 * j + k < length ctxs)%nat ->
  Memory.load_Z (RiscvMachine.getMem m) (slot (ctx_of (pr_cbase P) j) (4 * Z.of_nat k)) 4
  = Some (Zmod.unsigned (nth (36 * j + k) ctxs (bits.of_Z 32 0))).
Proof.
  intros HD j k Hlt.
  destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbv [Dyn] in HD. cbn [pr_cbase].
  destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & _).
  eassert (Harr : (array scalar32 (bits.of_Z 32 4) cbase ctxs * ?[R3])%sep (RiscvMachine.getMem m)).
  { unfold Fk, Aker, Bker, KArrs in HF0. ecancel_assumption. }
  exact (ctx_load_val cbase ctxs j k _ _ Hlt Harr).
Qed.

Lemma int32ToReg_id (w : bits 32) : int32ToReg w = w.
Proof. unfold int32ToReg. cbn. apply Zmod.of_Z_signed. Qed.

Lemma next_ne (p npn : nat) : (p < npn)%nat -> (2 <= npn)%nat -> ((p + 1) mod npn <> p)%nat.
Proof.
  intros Hp H2. destruct (Nat.eq_dec (p + 1) npn) as [E|E].
  - rewrite E, Nat.Div0.mod_same. lia.
  - rewrite Nat.mod_small by lia. lia.
Qed.

Definition SpResume (P : Params) (curp : word) (ctxs : list word) (s : MPrivMachine) : Prop :=
  getReg (RiscvMachine.getRegs (getMachine (mpbase s))) 2 =
  nth (36 * ((W2N curp + 1) mod pr_npn P) + 2) ctxs (bits.of_Z 32 0).

Definition KSafeGWS (P : Params) : Prop :=
  forall curp ctxs qs R m0 mc0 h0 sl lg t,
    Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> CtxAll (pr_npn P) ctxs ->
    PC (Kset_of P curp ctxs qs) (mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User) sl ->
    TrapState h0 sl t -> TrapAny lg h0 t ->
    RT t (fun s => logOf s = lg /\ NextW P curp ctxs qs t s /\ SpResume P curp ctxs s /\ HighSame P t s).

Lemma nOH c c' x : ~ KOwnHi.OwnStH c x -> ~ OwnSt c' x -> ~ KOwnHi.OwnStH c' x.
Proof. intros H H' [A | B]; [exact (H' A) | exact (H (or_intror B))]. Qed.

Lemma nOHlow c x : Zmod.unsigned x < 0x8000 -> ~ OwnSt c x -> ~ KOwnHi.OwnStH c x.
Proof. intros Hl H [A | [B C] ]; [exact (H A) | lia]. Qed.

Lemma lenok p n L (ctxs : list word) : length ctxs = L -> L = (36 * n)%nat -> (p < n)%nat -> (36 * p + 35 <= length ctxs)%nat.
Proof. intros -> -> H. lia. Qed.

Section KSafeGS.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.

  Lemma ksafeGWS_of_dom (P : Params) : (2 <= pr_npn P)%nat -> Stat2 P ->
    (forall curp ctxs qs, length ctxs = (36 * pr_npn P)%nat -> length qs = pr_nen P ->
       (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) ->
       Dom S_img (Fk (pr_pf P) (pr_slo P) (pr_shi P)
                    (args8 (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P) (pr_tdst P) (pr_ne P) (pr_cap P))
                    (pr_entry P) (pr_ie P) (pr_it P) (pr_R00 P) (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P)
                    (pr_tdst P) curp ctxs qs (pr_doms P) (pr_srcs P) (pr_dsts P) (pr_npn P) (pr_capn P))) ->
    KSafeGWS P.
  Proof.
    intros Hn2 HS2 Hdomf curp ctxs qs R m0 mc0 h0 sl lg t HD Hpmp Hctx HPC HTS HTA.
    pose proof HS2 as HS2c. pose proof HD as HD0.
    destruct HS2 as (HS & Hlo & HR00).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_npn pr_nen pr_capn pr_pf pr_slo pr_shi pr_cur pr_cbase pr_qbase pr_tdom pr_tsrc
      pr_tdst pr_ne pr_cap pr_doms pr_srcs pr_dsts pr_R00 pr_entry pr_ie pr_it] in Hdomf.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
    pose proof HPC as HPC0.
    cbv [Kset_of] in HPC.
    refine (leaf_safe_Q pf shi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
             R slo R00 m0 mc0 h0 entry ie it sl t _ Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 (proj1 HPD)
             Hok0 Hent Hmscr (Hksp _ Hcur) Hea Her (Hdisj _ Hcur) Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4
             (Hcodefar _ Hcur) Hca Hcb HF0 Hsub0 Hregs0 Hvalid0 HPC (KTrapG.TrapState_G _ _ _ HTS) Hpmp
             (fun ctxs' Hl' m Hm k Hk => Hdomf curp ctxs' qs (eq_trans Hl' Hl1) Hl2 Hinv m Hm k Hk) _).
    intros b_in h' mQ Ht HQ1 HQ2 b' sf HK HLk HE.
    (* les CSR de l'arrivée du trap : ceux de [h0] après l'entrée de trap *)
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
    destruct HTA as (m & mc & HTS2 & pcE & Hpcm & Hsite & Hsc & HUE & Hlg0).
    destruct HTS2 as (cause2 & info2 & mach2 & mc2 & _ & _ & _ & Hc2 & _ & Ht2 & _ & _ & Hr2 & Hm2 & Hx2 & Hlg2).
    cbn [mpbase getMachine] in Hr2, Hm2, Hx2, Ht2, Hlg2.
    pose proof (eq_trans (eq_sym Ht) Ht2) as Hbt.
    assert (Hbin : b_in = mkMetricRiscvMachine mach2 mc2) by exact (f_equal mpbase Hbt).
    pose proof (f_equal mpcsrs Hbt) as Hcs2.
    assert (Hmepc : h_mepc h' = pcE).
    { pose proof (f_equal r_mepc Hcs2) as E. cbn in E. rewrite E. cbv [trap_hw_i]. cbn [h_mepc].
      rewrite Hpcm. unfold pcZ.
      destruct Hsite as [ ( -> & _) | [ ( -> & _) | [ ( -> & _) | [ ( -> & _) | [ ( -> & _) | ( -> & _) ] ] ] ] ]; rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia); reflexivity. }
    destruct HUE as (_ & _ & _ & _ & _ & Hram & _ & _ & Hled0 & _).
    split.
    { destruct HE as (rr & hh & z1 & z2 & z3 & (_ & ms & mcs & -> & _ & _ & _ & _ & _ & HlS) & _).
      unfold logOf. cbn [mpbase getMachine]. rewrite HlS, HLk, Hbin. cbn [getMachine]. rewrite Hlg2. exact Hlg0. }
    assert (G1 : TrapSite pcE (getRegs b_in)).
    { rewrite Hbin. change (TrapSite pcE (RiscvMachine.getRegs mach2)). rewrite Hr2. exact Hsite. }
    assert (G2 : UHi (getMem b_in)).
    { rewrite Hbin. change (UHi (RiscvMachine.getMem mach2)). rewrite Hm2. exact (conj Hram Hled0). }
    assert (G3 : forall x : word, lo <= Zmod.unsigned x -> map.get (getMem b_in) x <> None -> map.get mQ x <> None).
    { intros x Hx Hn.
      apply (HQ2 x); [|exact Hn].
      intro Hov. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x (or_introl Hov)). change (lo <= Zmod.unsigned x) in Hx. lia. }
    destruct (good2_after_cycle_w _ curp ctxs qs R m0 mc0 h0 h' b_in b' mQ sf pcE HS2c HD0 Hpmp Hctx Hmpp Hbase
                Hp0 Hp1 Hp2 Hp3 Hp4 HK HE Hsc Hmepc G1 G2 (mci_of_trap _ _ _ _ _ _ Hcs2 Hc2) HQ1 G3)
      as (curp' & ctxs' & qs' & R' & mn & mcn & h2 & HG & Hrest).
    cbn [pr_npn] in Hn2.
    pose proof HG as HG0. pose proof Hrest as Hrest0.
    refine (conj _ (conj _ _)).
    - destruct Hrest as (e1 & e2 & e3 & e4 & e5 & _).
      exists b_in, h', curp', ctxs', qs', R', mn, mcn, h2. exact (conj Ht (conj HG (conj e1 (conj e2 (conj e3 (conj e4 e5)))))).
    - (* sp *)
      destruct HG0 as (Hsfn & HDn & _).
      destruct Hrest0 as (Hcur' & _ & Htrap & _). cbn [pr_npn] in Hcur'.
      pose proof HE as HEc. cbv [ExitP] in HEc.
      destruct HEc as (regs'' & h'' & z128 & z8 & z0 & Hst & Hl128 & Hl8 & Hl0 & Hcfg0 & Hh'' & Hsp & Hregs & Hinit).
      destruct Hst as (Hok1 & m1 & mc1 & Hsf1 & Hpc1 & Hnp1 & Hr1 & Hm1 & Hx1 & Hlg1).
      pose proof (f_equal (fun x => getMachine (mpbase x)) (eq_trans (eq_sym Hsf1) Hsfn)) as Em.
      cbn in Em. subst m1.
      assert (Hq : (W2N curp' < npn)%nat) by (rewrite Hcur'; apply Nat.mod_upper_bound; lia).
      assert (Hlc : length ctxs' = (36 * npn)%nat).
      { destruct HDn as (Hlc & _). exact Hlc. }
      pose proof (dyn_ctx_load _ _ _ _ _ _ _ _ HDn (W2N curp') 2%nat ltac:(rewrite Hlc; lia)) as Hld.
      assert (Hctxeq : ctx_of cbase (W2N curp') = Zmod.add cbase (bits.of_Z 32 (144 * Z.of_nat ((W2N curp + 1) mod npn)%nat))).
      { unfold ctx_of. rewrite Hcur'. reflexivity. }
      cbn [pr_cbase] in Hld. rewrite Hctxeq in Hld. rewrite Hm1 in Hld.
      change (4 * Z.of_nat 2) with 8 in Hld.
      assert (Hz8 : z8 = Zmod.unsigned (nth (36 * W2N curp' + 2) ctxs' (bits.of_Z 32 0))).
      { pose proof (eq_trans (eq_sym Hl8) Hld) as E. injection E as E. exact E. }
      unfold SpResume. rewrite Hsfn. cbn [mpbase getMachine]. rewrite Hr1, Hsp, Hz8.
      change (Zmod.of_Z (2 ^ (8 * Z.of_nat 4)) (Zmod.unsigned (nth (36 * W2N curp' + 2) ctxs' (bits.of_Z 32 0)))) with (Zmod.of_Z (2 ^ 32) (Zmod.unsigned (nth (36 * W2N curp' + 2) ctxs' (bits.of_Z 32 0)))).
      cbn [pr_npn].
      apply (ctxs_k_sync _ _ _ (irq_of_entry (W2N curp) (getRegs b_in) h' ctxs (lenok _ _ _ _ Hl1 eq_refl Hcur) (mci_of_trap _ _ _ _ _ _ Hcs2 Hc2))) in Htrap.
      destruct Htrap as (Htl & Htu & Htp).
      assert (Hlen_e : length (entry_ctxs (W2N curp) (getRegs b_in) h' ctxs) = (36 * npn)%nat).
      { rewrite length_entry_ctxs by (rewrite Hl1; lia). exact Hl1. }
      assert (Hnq : W2N curp' <> W2N curp) by (rewrite Hcur'; apply next_ne; [exact Hcur | exact Hn2]).
      rewrite Hcur'.
      assert (Hrew : nth (36 * ((W2N curp + 1) mod npn) + 2) ctxs' (bits.of_Z 32 0) =
                     nth (36 * ((W2N curp + 1) mod npn) + 2) ctxs (bits.of_Z 32 0)).
      { rewrite (Htu (36 * ((W2N curp + 1) mod npn) + 2)%nat).
        - rewrite (nth_entry_other (W2N curp) ((W2N curp + 1) mod npn) 2 (getRegs b_in) h' ctxs); try reflexivity.
          + lia.
          + rewrite <- Hcur'. exact (not_eq_sym Hnq).
          + lia.
        - rewrite Hlen_e. pose proof (Nat.mod_upper_bound (W2N curp + 1) npn ltac:(lia)). lia.
        - rewrite mod36 by lia. discriminate.
        - rewrite <- Hcur' in *. lia. }
      rewrite <- Hcur' in Hrew |- *.
      rewrite Zmod.of_Z_unsigned. rewrite int32ToReg_id. exact Hrew.
    - (* mémoire au-dessus de lo *)
      intros x Hx.
      destruct (good_after_cycle_x _ curp ctxs qs R m0 mc0 h0 h' (getRegs b_in) (eq mQ) b' sf (proj1 HS2c) HD0 Hmpp Hbase
                  Hp0 Hp1 Hp2 Hp3 Hp4 HK HE) as (curp'' & ctxs'' & qs'' & mf & mcf & h2' & Hsf & HDf & _).
      rewrite Hsf, Ht. cbn [mpbase getMachine].
      rewrite (high_of_dyn _ curp'' ctxs'' qs'' mQ mf mcf h2' (proj1 HS2c) HDf x Hx).
      assert (Hc : map.get mQ x <> None \/ map.get mQ x = None)
        by (destruct (map.get mQ x); [left; discriminate | right; reflexivity]).
      destruct Hc as [Hc | Hc]; [exact (HQ1 x Hc) |].
      rewrite Hc. symmetry.
      destruct (map.get (RiscvMachine.getMem (getMachine b_in)) x) eqn:E2; [|reflexivity].
      exfalso. refine (HQ2 x _ _ Hc).
      + intro Hov. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x (or_introl Hov)). change (lo <= Zmod.unsigned x) in Hx. lia.
      + rewrite E2. discriminate.
  Qed.
End KSafeGS.

Theorem ksafeGWS_img : KSafeGWS imgP.
Proof.
  refine (ksafeGWS_of_dom imgP _ (stat2_img E_pcode_ex) _).
  - vm_compute. lia.
  - intros curp ctxs qs Hl Hlq Hq. exact (Fk_dom_img curp ctxs qs Hl Hlq Hq).
Qed.
(** * Le code et le rodata des programmes ne changent pas (région sous [pr_lo], hors de [HighSame]) *)
Open Scope Z_scope.
Require Import coqutil.Word.LittleEndianList.

Lemma load4_bytes (m : mem32) (a : word) z :
  Memory.load_Z m a 4 = Some z -> forall j, (j < 4)%nat ->
  map.get m (Zmod.add a (bits.of_Z 32 (Z.of_nat j))) = nth_error (le_split 4 z) j.
Proof.
  intros H j Hj. unfold Memory.load_Z in H.
  destruct (coqutil.Map.Memory.load_bytes m a 4) as [bs|] eqn:E; [|discriminate].
  injection H as H.
  pose proof (length_load_bytes m a 4 bs E) as Hl.
  pose proof (nth_error_load_bytes m a 4 bs E j Hj) as Hn.
  rewrite <- Hn. rewrite <- H. rewrite <- Hl at 1. rewrite split_le_combine. reflexivity.
Qed.

Lemma CodeAt_same (l : list Instruction) :
  forall (pc : word) (m1 m2 : mem32), CodeAt m1 pc l -> CodeAt m2 pc l ->
  forall n, (n < 4 * length l)%nat ->
  map.get m1 (Zmod.add pc (bits.of_Z 32 (Z.of_nat n))) = map.get m2 (Zmod.add pc (bits.of_Z 32 (Z.of_nat n))).
Proof.
  induction l as [|i l IH]; intros pc m1 m2 H1 H2 n Hn; [cbn in Hn; lia|].
  destruct H1 as (L1 & _ & C1). destruct H2 as (L2 & _ & C2).
  destruct (Nat.lt_ge_cases n 4) as [Hlt|Hge].
  - rewrite (load4_bytes _ _ _ L1 n Hlt), (load4_bytes _ _ _ L2 n Hlt). reflexivity.
  - assert (Hn' : (n - 4 < 4 * length l)%nat) by (cbn in Hn; lia).
    pose proof (IH (Zmod.add pc (bits.of_Z 32 4)) m1 m2 C1 C2 (n - 4)%nat Hn') as E.
    assert (Ea : Zmod.add (Zmod.add pc (bits.of_Z 32 4)) (bits.of_Z 32 (Z.of_nat (n - 4))) = Zmod.add pc (bits.of_Z 32 (Z.of_nat n))).
    { rewrite <- Zmod.add_assoc. f_equal. apply Zmod.unsigned_inj.
      rewrite Zmod.unsigned_add, !Zmod.unsigned_of_Z.
      replace (Z.of_nat n) with (4 + Z.of_nat (n - 4)) by lia.
      rewrite Z.add_mod_idemp_l, Z.add_mod_idemp_r by (cbv; discriminate).
      reflexivity. }
    rewrite Ea in E. exact E.
Qed.

Lemma byte_of_load1 (m : mem32) (a : word) z :
  Memory.load_Z m a 1 = Some z -> exists y, map.get m a = Some y /\ z = byte.unsigned y.
Proof.
  intros H. unfold Memory.load_Z in H.
  destruct (coqutil.Map.Memory.load_bytes m a 1) as [bs|] eqn:E; [|discriminate].
  injection H as H.
  pose proof (length_load_bytes m a 1 bs E) as Hl.
  destruct bs as [|y bs1]; [cbn in Hl; discriminate|]. destruct bs1 as [|y2 bs2]; [|cbn in Hl; discriminate].
  pose proof (nth_error_load_bytes m a 1 _ E 0%nat ltac:(lia)) as Hn. cbn in Hn.
  exists y. split.
  - assert (Hg : map.get m (Zmod.add a (0 : word)) = Some y) by exact (eq_sym Hn).
    rewrite Zmod.add_0_r in Hg. exact Hg.
  - rewrite <- H. cbn. rewrite le_combine_1. reflexivity.
Qed.

Definition CodeReg (x : word) : Prop :=
  (exists n, (n < 4 * length prod_prog)%nat /\ x = Zmod.add (pcZ 0x2000) (bits.of_Z 32 (Z.of_nat n))) \/
  (exists n, (n < 4 * length cons_prog)%nat /\ x = Zmod.add (pcZ 0x3000) (bits.of_Z 32 (Z.of_nat n))) \/
  (exists k, 0 <= k <= 20 /\ x = pcZ (0x20a0 + k)).

(** Deux environnements utilisateur ont les mêmes octets sur le code et le rodata. *)
Lemma UEnv_code_same c1 c2 (m1 m2 : mem32) xa1 xa2 h1 h2 :
  UEnv c1 m1 xa1 h1 -> UEnv c2 m2 xa2 h2 -> forall x, CodeReg x -> map.get m1 x = map.get m2 x.
Proof.
  intros (P1 & _ & _ & M1 & _ & _ & C1 & _ & _) (P2 & _ & _ & M2 & _ & _ & C2 & _ & _) x Hx.
  destruct Hx as [ (n & Hn & ->) | [ (n & Hn & ->) | (k & Hk & ->) ] ].
  - exact (CodeAt_same _ _ _ _ P1 P2 n Hn).
  - exact (CodeAt_same _ _ _ _ C1 C2 n Hn).
  - destruct (byte_of_load1 _ _ _ (M1 k Hk)) as (y1 & G1 & E1).
    destruct (byte_of_load1 _ _ _ (M2 k Hk)) as (y2 & G2 & E2).
    rewrite G1, G2. f_equal. apply byte.unsigned_inj. congruence.
Qed.

Lemma unsigned_add_small (a n : Z) : 0 <= a -> 0 <= n -> a + n < 4294967296 ->
  Zmod.unsigned (Zmod.add (pcZ a) (bits.of_Z 32 n)) = a + n.
Proof.
  intros Ha Hn Hs. unfold pcZ. rewrite Zmod.unsigned_add, Zmod.unsigned_of_Z, unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia).
  assert (H : (a + n mod 4294967296) mod 4294967296 = a + n)
    by (rewrite (Z.mod_small n 4294967296) by lia; apply Z.mod_small; lia).
  exact H.
Qed.

Lemma CodeReg_low x : CodeReg x -> Zmod.unsigned x < 0x4000.
Proof.
  intros Hx. assert (Lp : length prod_prog = 39%nat) by (vm_compute; reflexivity).
  assert (Lc : length cons_prog = 31%nat) by (vm_compute; reflexivity).
  destruct Hx as [ (n & Hn & ->) | [ (n & Hn & ->) | (k & Hk & ->) ] ].
  - rewrite Lp in Hn. rewrite unsigned_add_small by lia. lia.
  - rewrite Lc in Hn. rewrite unsigned_add_small by lia. lia.
  - unfold pcZ. rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia). lia.
Qed.

Lemma CodeAt_mapped (l : list Instruction) :
  forall (pc : word) (m : mem32), CodeAt m pc l ->
  forall n, (n < 4 * length l)%nat -> map.get m (Zmod.add pc (bits.of_Z 32 (Z.of_nat n))) <> None.
Proof.
  induction l as [|i l IH]; intros pc m H n Hn; [cbn in Hn; lia|].
  destruct H as (L & _ & C).
  destruct (Nat.lt_ge_cases n 4) as [Hlt|Hge].
  - rewrite (load4_bytes _ _ _ L n Hlt). intro E. apply nth_error_None in E. rewrite length_le_split in E. lia.
  - assert (Hn' : (n - 4 < 4 * length l)%nat) by (cbn in Hn; lia).
    pose proof (IH (Zmod.add pc (bits.of_Z 32 4)) m C (n - 4)%nat Hn') as E.
    assert (Ea : Zmod.add (Zmod.add pc (bits.of_Z 32 4)) (bits.of_Z 32 (Z.of_nat (n - 4))) = Zmod.add pc (bits.of_Z 32 (Z.of_nat n))).
    { rewrite <- Zmod.add_assoc. f_equal. apply Zmod.unsigned_inj.
      rewrite Zmod.unsigned_add, !Zmod.unsigned_of_Z.
      replace (Z.of_nat n) with (4 + Z.of_nat (n - 4)) by lia.
      rewrite Z.add_mod_idemp_l, Z.add_mod_idemp_r by (cbv; discriminate).
      reflexivity. }
    rewrite Ea in E. exact E.
Qed.

Lemma UEnv_code_mapped c (m : mem32) xa h :
  UEnv c m xa h -> forall x, CodeReg x -> map.get m x <> None.
Proof.
  intros (P1 & _ & _ & M1 & _ & _ & C1 & _ & _) x Hx.
  destruct Hx as [ (n & Hn & ->) | [ (n & Hn & ->) | (k & Hk & ->) ] ].
  - exact (CodeAt_mapped _ _ _ P1 n Hn).
  - exact (CodeAt_mapped _ _ _ C1 n Hn).
  - destruct (byte_of_load1 _ _ _ (M1 k Hk)) as (y & G & _). rewrite G. discriminate.
Qed.

Definition DomU (x : word) : Prop := (0x4000 <= Zmod.unsigned x < 0x8000) \/ CodeReg x.

(** * La valeur [w] de [a1] à la reprise : la tête de la file de l'endpoint (réception), sinon [a1] inchangé *)
Open Scope Z_scope.

Lemma step_other_locals (dom es ed : nat -> nat) (cap : nat) (s : @AbsKernel.State word) (a : AbsKernel.Action) p :
  AbsKernel.actor a <> p -> AbsKernel.locals (AbsKernel.step dom es ed cap s a) p = AbsKernel.locals s p.
Proof.
  intros Hne. destruct a as [q op]. cbn [AbsKernel.actor] in Hne.
  destruct op as [f | e | e]; cbn [AbsKernel.step].
  - cbn [AbsKernel.locals]. unfold AbsKernel.upd. destruct (Nat.eqb_spec p q); [congruence | reflexivity].
  - destruct (Nat.eqb (es e) (dom q)); [|reflexivity]. destruct (Nat.ltb (length (AbsKernel.mbox s e)) cap); reflexivity.
  - destruct (Nat.eqb (ed e) (dom q)); [|reflexivity]. destruct (AbsKernel.mbox s e) as [|m r]; [reflexivity|].
    cbn [AbsKernel.locals]. unfold AbsKernel.upd. destruct (Nat.eqb_spec p q); [congruence | reflexivity].
Qed.

Definition Wspec (P : Params) (p : nat) (qs : list (list word * list word)) (a1 sysno ep : word) : word :=
  let e := W2N ep in
  if andb (Z.eqb (Zmod.unsigned sysno) 2) (Nat.ltb e (pr_nen P)) then
    (if Nat.eqb (W2N (nth e (pr_dsts P) (bits.of_Z 32 0))) (W2N (nth p (pr_doms P) (bits.of_Z 32 0))) then
       (match fst (nth e qs ([], [])) with m :: _ => m | [] => a1 end)
     else a1)
  else a1.

Lemma abs_local_wspec (P : Params) (E : list word) qs p :
  AbsKernel.locals (AbsKernel.step (fun p => W2N (nth p (pr_doms P) (bits.of_Z 32 0))) (fun e => W2N (nth e (pr_srcs P) (bits.of_Z 32 0)))
      (fun e => W2N (nth e (pr_dsts P) (bits.of_Z 32 0))) (pr_capn P) (absOf E qs) (decode E p (pr_nen P))) p
  = Wspec P p qs (nth (36 * p + 11) E (bits.of_Z 32 0)) (nth (36 * p + 17) E (bits.of_Z 32 0)) (nth (36 * p + 10) E (bits.of_Z 32 0)).
Proof.
  unfold decode, Wspec. cbv zeta.
  generalize (Zmod.unsigned (nth (36 * p + 17) E (bits.of_Z 32 0))) as sys.
  generalize (W2N (nth (36 * p + 10) E (bits.of_Z 32 0))) as e. intros e sys.
  destruct (Z.eqb sys 1) eqn:S1.
  - apply Z.eqb_eq in S1. subst sys.
    destruct (Nat.ltb e (pr_nen P)) eqn:L; cbn [Z.eqb Pos.eqb andb];
      cbn [AbsKernel.step AbsKernel.locals AbsKernel.mbox absOf]; unfold AbsKernel.upd;
      [destruct (Nat.eqb (W2N (nth e (pr_srcs P) (bits.of_Z 32 0))) (W2N (nth p (pr_doms P) (bits.of_Z 32 0)))); [destruct (Nat.ltb (length (fst (nth e qs ([], [])))) (pr_capn P)); reflexivity | reflexivity] | rewrite Nat.eqb_refl; reflexivity].
  - destruct (Z.eqb sys 2) eqn:S2; cbn [andb].
    + destruct (Nat.ltb e (pr_nen P)) eqn:L; cbn [andb].
      * cbn [AbsKernel.step AbsKernel.locals AbsKernel.mbox absOf]; unfold AbsKernel.upd.
        destruct (Nat.eqb _ _); [|reflexivity].
        destruct (fst (nth e qs ([], []))); [reflexivity|]. cbn [AbsKernel.locals]. rewrite Nat.eqb_refl. reflexivity.
      * cbn [AbsKernel.step AbsKernel.locals absOf]; unfold AbsKernel.upd. rewrite Nat.eqb_refl. reflexivity.
    + cbn [AbsKernel.step AbsKernel.locals absOf]; unfold AbsKernel.upd. rewrite Nat.eqb_refl. reflexivity.
Qed.

(** * Une phase complète, avec les faits de [NextW], [SpResume] et [HighSame] sur la même exécution *)
Section PhaseS.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  Definition G0 (m0 : RiscvMachine.RiscvMachine) mc0 h0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User.

  Theorem phaseS (P : Params) : Stat2 P -> KSafeGWS P ->
    forall cs curp ctxs qs R m0 mc0 h0, Dyn P curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) ->
      RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) ->
      USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) ->
      CtxAll (pr_npn P) ctxs -> PmpPc (RiscvMachine.getPc m0) h0 -> AbsRun P cs (cs_of curp ctxs qs) ->
      UT (G0 m0 mc0 h0) (fun t => t.(mpmode) = Machine /\
        (exists lg, TrapAny lg h0 t) /\
        (exists m mc, TrapState h0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User) t /\
           RamOnly (h_pmpcfg0 h0) (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) (RiscvMachine.getMem m) (RiscvMachine.getXAddrs m)) /\
        RT t (fun s2 => Good2L P cs s2 /\ NextW P curp ctxs qs t s2 /\ SpResume P curp ctxs s2 /\ HighSame P t s2 /\ PhaseIso P (G0 m0 mc0 h0) s2)).
  Proof.
    intros HS2 HKS cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs.
    pose proof (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as HE0.
    pose proof HD as HD0. pose proof HS2 as HS2c.
    destruct HS2 as (HS & Hlo & HR00).
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_lo] in Hlo.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & _).
    set (s0 := mkMPrivMachine (mkMetricRiscvMachine m0 mc0) (of_hw h0) User).
    assert (HUT : UT s0 (fun t => TrapAny (phase_log (RiscvMachine.getPc m0) (RiscvMachine.getRegs m0) (RiscvMachine.getLog m0)) h0 t /\ TrapRam h0 (RiscvMachine.getMem m0) (RiscvMachine.getXAddrs m0) t)).
    { refine (user_UTR Hled (RiscvMachine.getRegs m0) (RiscvMachine.getPc m0) (RiscvMachine.getMem m0)
                (RiscvMachine.getXAddrs m0) (RiscvMachine.getLog m0) h0 HE0 Hpcc Hu s0 _).
      refine (conj (proj1 Hok0) (ex_intro _ m0 (ex_intro _ mc0 _))).
      refine (conj eq_refl (conj eq_refl (conj Hnpc (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))))). }
    pose proof (UT_RM s0 _ HUT) as HUT'.
    unfold UT in HUT' |- *. eapply runsToNonDet.runsTo_weaken; [exact HUT'|].
    intros t ((HTA & (m & mc & HTS & HR)) & HRM).
    pose proof HTS as HTS0.
    refine (conj (TrapAny_mode _ _ _ HTA) (conj (ex_intro (fun lg => TrapAny lg h0 t) _ HTA)
              (conj (ex_intro _ m (ex_intro _ mc (conj HTS0 HR))) _))).
    destruct HTS as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht & _ & _ & Hregs' & Hmem' & _).
    assert (Hlow : forall x, Kset pf slo shi (args8 cur cbase qbase tdom tsrc tdst ne cap) entry ie it R00
                     cur cbase qbase tdom tsrc tdst curp ctxs qs doms srcs dsts npn capn x -> Low x).
    { intros x Hk. pose proof (Hklt curp ctxs qs Hl1 Hl2 Hinv x Hk). unfold Low. lia. }
    assert (HPC : PC (Kset_of (mkParams pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo)
                    curp ctxs qs) s0 (mkMPrivMachine (mkMetricRiscvMachine m mc) (of_hw h0) User)).
    { refine (conj _ (conj eq_refl eq_refl)).
      destruct HR as (R1 & R2 & R3 & R4 & _).
      cbv [Kset_of]. cbn [mpbase getMachine].
      refine (conj R1 (conj _ (conj R3 (conj _ _)))).
      - intros x Hk. exact (R2 x (Hlow x Hk)).
      - intros x Hk Hin. exact (R4 x (Hlow x Hk) Hin).
      - intros r Hr. pose proof (HRM r Hr) as Hd. rewrite Ht in Hd. cbn [mpbase getMachine] in Hd, Hregs'.
        rewrite Hregs' in Hd. exact Hd. }
    eapply runsToNonDet.runsTo_weaken; [exact (HKS curp ctxs qs R m0 mc0 h0 _ _ t HD0 Hpmp Hctx HPC HTS0 HTA)|].
    intros s' (_ & HNW & HSP & HHI).
    pose proof HNW as HNW0.
    destruct HNW0 as (b_in & h' & curp' & ctxs' & qs' & R' & mf & mcf & h2 & Ht' & (Hs' & HDn & Hpa & Huh & Hnn & Hus & Hcn & Hpp & Hab') & _).
    refine (conj _ (conj HNW (conj HSP (conj HHI _)))).
    - exists curp', ctxs', qs', R', mf, mcf, h2.
      refine (conj Hs' (conj HDn (conj Hpa (conj Huh (conj Hnn (conj Hus (conj Hcn (conj Hpp _)))))))).
      exact (AbsRun_trans _ _ _ _ Habs Hab').
    - intros x Hx Hown. rewrite (HHI x Hx), Ht. cbn [mpbase getMachine]. rewrite Hmem'. cbn [mpbase getMachine].
      exact (proj2 (proj2 (proj2 (proj2 HR))) x (KOwnHi.notOwnStH _ _ Hown)).
  Qed.
End PhaseS.

(** * L'aller-retour d'un [ecall] sur l'exécution : deux phases, deux cycles du noyau *)
Require Import KHwInv KImageHex2 t8.T8Kernel processor.KernelPmpProc processor.KernelPmpSnip.

Lemma dyn_len (P : Params) curp ctxs qs R m mc h :
  Dyn P curp ctxs qs R m mc h -> length ctxs = (36 * pr_npn P)%nat /\ (W2N curp < pr_npn P)%nat.
Proof.
  intros HD. destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbv [Dyn] in HD. cbn [pr_npn].
  destruct HD as (Hl1 & Hl2 & Hcur & _). exact (conj Hl1 Hcur).
Qed.

Lemma dyn_cfg (P : Params) curp ctxs qs R m mc h :
  Dyn P curp ctxs qs R m mc h -> h_pmpcfg0 h = cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0))).
Proof.
  intros HD. destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbv [Dyn] in HD.
  destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HCfg & HPA & HCL & HLo).
  exact HCL.
Qed.

Lemma cfg_of_snip_in a : cfg_of_snip a = cfgP0 \/ cfg_of_snip a = cfgP1 \/ cfg_of_snip a = cfgP2.
Proof. unfold cfg_of_snip. destruct (Z.eqb a 0x60); [left|]; [reflexivity|]. destruct (Z.eqb a 0x7C0); [right; right|right; left]; reflexivity. Qed.

Lemma pmpany_cfg h : PmpAny h -> h_pmpcfg0 h = cfgP0 \/ h_pmpcfg0 h = cfgP1 \/ h_pmpcfg0 h = cfgP2.
Proof. intros [(E & _) | [(E & _) | (E & _) ] ]; [left|right; left|right; right]; exact E. Qed.

Lemma own_disjoint c0 c1 : (c0 = cfgP0 \/ c0 = cfgP1 \/ c0 = cfgP2) -> (c1 = cfgP0 \/ c1 = cfgP1 \/ c1 = cfgP2) -> c0 <> c1 ->
  forall x, OwnSt c0 x -> ~ OwnSt c1 x.
Proof.
  intros Hc0 Hc1 Hne x H0 H1.
  assert (Hn01 : cfgP0 <> cfgP1) by (unfold cfgP0, cfgP1; discriminate).
  assert (Hn02 : cfgP0 <> cfgP2) by (unfold cfgP0, cfgP2; discriminate).
  assert (Hn12 : cfgP1 <> cfgP2) by (unfold cfgP1, cfgP2; discriminate).
  unfold OwnSt in H0, H1.
  destruct Hc0 as [-> | [-> | -> ] ]; destruct Hc1 as [-> | [-> | -> ] ];
    destruct H0 as [(E0 & A) | (E0 & A)]; destruct H1 as [(E1 & B) | (E1 & B)];
    first [ lia | (exfalso; apply Hn01; congruence) | (exfalso; apply Hn02; congruence) | (exfalso; apply Hn12; congruence)
          | (exfalso; apply Hne; reflexivity) ].
Qed.

Lemma decode_actor E q ne : AbsKernel.actor (decode E q ne) = q.
Proof. unfold decode. cbv zeta. destruct (andb _ _); [reflexivity|]. destruct (andb _ _); reflexivity. Qed.

(** Invariant : les champs 0 (adresse du snippet PMP) des trois contextes donnent les configurations de leurs processus :
    producteur, consommateur, processus 2 (boucle idle). *)
Definition cfgc (ctxs : list word) (i : nat) : Z := cfg_of_snip (Zmod.unsigned (nth (36 * i) ctxs (bits.of_Z 32 0))).
Definition DiffInv (ctxs : list word) : Prop := cfgc ctxs 0 = cfgP0 /\ cfgc ctxs 1 = cfgP1 /\ cfgc ctxs 2 = cfgP2.

Definition cfgI (i : nat) : Z := match i with 0%nat => cfgP0 | 1%nat => cfgP1 | _ => cfgP2 end.

(** Hypothèse de [ecall_exec] : l'invariant, pour un processus qui n'est pas le processus 2. *)
Definition Hd3 (ctxs : list word) (curp : word) : Prop := DiffInv ctxs /\ (W2N curp < 2)%nat.

Lemma diff_inv_hdiff npn curp ctxs : npn = 3%nat -> (W2N curp < 2)%nat -> DiffInv ctxs -> Hd3 ctxs curp.
Proof. intros _ H D. exact (conj D H). Qed.

Lemma trap_cell0 p j (regs : regsT) h ctxs ctxs' :
  (p < 3)%nat -> (j < 3)%nat -> length ctxs = 108%nat ->
  ctxs_trap p (entry_ctxs p regs h ctxs) ctxs' ->
  nth (36 * j) ctxs' (bits.of_Z 32 0) = nth (36 * j) ctxs (bits.of_Z 32 0).
Proof.
  intros Hp Hj Hl (Htl & Htu & _).
  assert (Hle : length (entry_ctxs p regs h ctxs) = length ctxs) by (apply length_entry_ctxs; lia).
  rewrite (Htu (36 * j)%nat).
  - exact (nth_entry_ctxs_zero p regs h ctxs 3 j Hp Hj Hl).
  - rewrite Hle; lia.
  - rewrite Nat.mul_comm, Nat.Div0.mod_mul. discriminate.
  - lia.
Qed.

Lemma diff_step p (regs : regsT) h ctxs ctxs' :
  (p < 3)%nat -> length ctxs = 108%nat -> ctxs_trap p (entry_ctxs p regs h ctxs) ctxs' -> DiffInv ctxs -> DiffInv ctxs'.
Proof.
  intros Hp Hl Ht D. unfold DiffInv, cfgc in *.
  pose proof (trap_cell0 p 0 regs h ctxs ctxs' Hp ltac:(lia) Hl Ht) as E0.
  pose proof (trap_cell0 p 1 regs h ctxs ctxs' Hp ltac:(lia) Hl Ht) as E1.
  pose proof (trap_cell0 p 2 regs h ctxs ctxs' Hp ltac:(lia) Hl Ht) as E2.
  rewrite E0, E1, E2. exact D.
Qed.

(** La configuration PMP du processus courant, d'après l'invariant. *)
Lemma dyn_cfgI (P : Params) curp ctxs qs R m mc h :
  Dyn P curp ctxs qs R m mc h -> DiffInv ctxs -> (W2N curp < 3)%nat -> h_pmpcfg0 h = cfgI (W2N curp).
Proof.
  intros HD (D0 & D1 & D2) Hc. pose proof (dyn_cfg P curp ctxs qs R m mc h HD) as E. rewrite E.
  assert (Hw : W2N curp = 0%nat \/ W2N curp = 1%nat \/ W2N curp = 2%nat) by lia.
  destruct Hw as [Hw | [Hw | Hw] ]; rewrite Hw; [exact D0 | exact D1 | exact D2].
Qed.

Lemma own_idle x : ~ OwnSt cfgP2 x.
Proof. unfold OwnSt. intros [(E & _) | (E & _)]; unfold cfgP0, cfgP1, cfgP2 in E; discriminate E. Qed.

(** Les deux autres processus d'un tour : [q = p + 1] et [r = q + 1] (modulo 3), [p] n'étant pas le processus 2.  Hors de la
    configuration [c1] du processus qui possède de la mémoire (l'autre de [0, 1]), ni [q] ni [r] n'en possèdent, et [c1] est
    disjointe de celle de [p]. *)
Definition c1_of (p : nat) : Z := if Nat.eqb p 0 then cfgP1 else cfgP0.

Lemma own_c1 p q r : (p < 2)%nat -> q = ((p + 1) mod 3)%nat -> r = ((q + 1) mod 3)%nat ->
  (forall x, ~ OwnSt (c1_of p) x -> ~ OwnSt (cfgI q) x /\ ~ OwnSt (cfgI r) x) /\
  (forall x, OwnSt (cfgI p) x -> ~ OwnSt (c1_of p) x).
Proof.
  intros Hp Hq Hr.
  assert (Hn01 : cfgP0 <> cfgP1) by (unfold cfgP0, cfgP1; discriminate).
  assert (E : p = 0%nat \/ p = 1%nat) by lia.
  destruct E as [-> | ->]; cbn in Hq; subst q; cbn in Hr; subst r; unfold c1_of; cbn.
  - split.
    + intros x H. exact (conj H (own_idle x)).
    + intros x H0 H1. unfold OwnSt in H0, H1.
      destruct H0 as [(E0 & A) | (E0 & A)]; destruct H1 as [(E1 & B) | (E1 & B)];
        first [ lia | (exfalso; apply Hn01; congruence) | (exfalso; unfold cfgP0, cfgP1 in *; discriminate) ].
  - split.
    + intros x H. exact (conj (own_idle x) H).
    + intros x H0 H1. unfold OwnSt in H0, H1.
      destruct H0 as [(E0 & A) | (E0 & A)]; destruct H1 as [(E1 & B) | (E1 & B)];
        first [ lia | (exfalso; apply Hn01; congruence) | (exfalso; unfold cfgP0, cfgP1 in *; discriminate) ].
Qed.

(** L'état du tour suivant : tout ce que demande [ecall_exec] au départ, plus la conservation de [DiffInv]. *)
Definition NextRound (P : Params) (cs : CS) (curp : word) (ctxs : list word) (s2 : MPrivMachine) : Prop :=
  exists curp2 ctxs2 qs2 R2 m2 mc2 h22,
    s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
    Dyn P curp2 ctxs2 qs2 R2 m2 mc2 h22 /\ PmpAny h22 /\ UHi (RiscvMachine.getMem m2) /\
    RiscvMachine.getNextPc m2 = Zmod.add (RiscvMachine.getPc m2) (bits.of_Z 32 4) /\
    USt3 (RiscvMachine.getPc m2) (getReg (RiscvMachine.getRegs m2) 1) (getReg (RiscvMachine.getRegs m2) 8) /\
    CtxAll (pr_npn P) ctxs2 /\ PmpPc (RiscvMachine.getPc m2) h22 /\ AbsRun P cs (cs_of curp2 ctxs2 qs2) /\
    W2N curp2 = W2N curp /\ (DiffInv ctxs -> DiffInv ctxs2).

Definition ExecOut (P : Params) (c0 : Z) (p : nat) (qs : list (list word * list word)) (m : RiscvMachine.RiscvMachine) (s2 : MPrivMachine) (c1 : Z) : Prop :=
  exists m2 mc2 h22,
    s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
    (forall r, In r save_regs -> r <> 11 -> getReg (RiscvMachine.getRegs m2) r = getReg (RiscvMachine.getRegs m) r) /\
    getReg (RiscvMachine.getRegs m2) 2 = getReg (RiscvMachine.getRegs m) 2 /\
    RiscvMachine.getPc m2 = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4) /\
    (forall x, pr_lo P <= Zmod.unsigned x -> ~ KOwnHi.OwnStH c1 x ->
       map.get (RiscvMachine.getMem m2) x = map.get (RiscvMachine.getMem m) x) /\
    (forall x, CodeReg x -> map.get (RiscvMachine.getMem m2) x = map.get (RiscvMachine.getMem m) x) /\
    (forall x, OwnSt c0 x -> ~ OwnSt c1 x) /\
    (forall x, DomU x -> map.get (RiscvMachine.getMem m) x <> None /\ map.get (RiscvMachine.getMem m2) x <> None) /\
    getReg (RiscvMachine.getRegs m2) 11 =
      Wspec P p qs (getReg (RiscvMachine.getRegs m) 11) (getReg (RiscvMachine.getRegs m) 17) (getReg (RiscvMachine.getRegs m) 10).

(** La configuration PMP courante est celle du snippet du processus courant. *)
Lemma dyn_pmpcfg (P : Params) curp ctxs qs R m0 mc0 h0 : Dyn P curp ctxs qs R m0 mc0 h0 ->
  h_pmpcfg0 h0 = cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp) ctxs (bits.of_Z 32 0))).
Proof.
  intros HD.
  destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
  cbv [Dyn] in HD.
  destruct HD as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HPD).
  exact (proj1 (proj2 (proj2 HPD))).
Qed.

Section ChainS.
  Hypothesis Hled : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).

  (** B1 : la mi-course de [ecall_exec] : le premier état utilisateur de l'AUTRE processus, atteint après la trappe
      du premier [ecall] et le cycle du noyau ([s1] : [Dyn P curp1 …] pour le processus [curp1 <> curp]). *)
  Theorem ecall_exec_mid (P : Params) (HS2 : Stat2 P) (HK : KSafeGWS P) (HnP : pr_npn P = 3%nat)
    cs curp ctxs qs R m0 mc0 h0
    (HD : Dyn P curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
    (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
    (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
    (Hctx : CtxAll (pr_npn P) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun P cs (cs_of curp ctxs qs))
    (Hdiff : Hd3 ctxs curp) :
    runsToNonDet.runsTo XS (G0 m0 mc0 h0)
      (fun s1 => exists curp1 ctxs1 qs1 R1 m1 mc1 h21,
         s1 = mkMPrivMachine (mkMetricRiscvMachine m1 mc1) (of_hw h21) User /\
         Dyn P curp1 ctxs1 qs1 R1 m1 mc1 h21 /\ PmpAny h21 /\ UHi (RiscvMachine.getMem m1) /\
         RiscvMachine.getNextPc m1 = Zmod.add (RiscvMachine.getPc m1) (bits.of_Z 32 4) /\
         USt3 (RiscvMachine.getPc m1) (getReg (RiscvMachine.getRegs m1) 1) (getReg (RiscvMachine.getRegs m1) 8) /\
         CtxAll (pr_npn P) ctxs1 /\ PmpPc (RiscvMachine.getPc m1) h21 /\ AbsRun P cs (cs_of curp1 ctxs1 qs1) /\
         W2N curp1 = ((W2N curp + 1) mod pr_npn P)%nat /\
         RiscvMachine.getPc m1 = ZToReg (Z.land (Zmod.unsigned (nth (36 * W2N curp1 + 32) ctxs (bits.of_Z 32 0))) (-4)) /\
         h_pmpcfg0 h21 = cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp1) ctxs (bits.of_Z 32 0))) /\
         (DiffInv ctxs -> DiffInv ctxs1)).
  Proof.
    pose proof (dyn_len P curp ctxs qs R m0 mc0 h0 HD) as (Hlen & Hcurlt).
    pose proof (phaseS Hled P HS2 HK cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs) as U1.
    refine (UT_XS _ _ _ U1 _).
    intros t1 (_ & (lg & HTA1) & (m1x & mc1x & HTS1x & HRam1) & HRT1).
    refine (RT_XS _ _ _ HRT1 _).
    intros s1 (HG1 & HNW1 & HSP1 & HHI1 & HISO1).
    apply runsToNonDet.runsToDone.
    destruct HNW1 as (b_in1 & h1' & curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & Ht1 & (Hs1 & HD1 & Hpa1 & Huh1 & Hnn1 & Hus1 & Hca1 & Hpp1 & Hab1) & Hcur1 & (Hlq1 & Hag1) & Htrap1 & Hpc1 & _).
    apply (ctxs_k_trap_of (W2N curp) (getRegs b_in1) h1' ctxs ctxs1 (lenok _ _ _ _ Hlen eq_refl Hcurlt) (trapstate_nomci _ _ _ HTS1x b_in1 h1' Ht1)) in Htrap1.
    exists curp1, ctxs1, qs1, R1, m1, mc1, h21.
    refine (conj Hs1 (conj HD1 (conj Hpa1 (conj Huh1 (conj Hnn1 (conj Hus1 (conj Hca1 (conj Hpp1 (conj (AbsRun_trans _ _ _ _ Habs Hab1) _))))))))).
    pose proof Hcur1 as Hcur1o.
    rewrite HnP in Hlen, Hcurlt, Hcur1. cbn in Hlen.
    assert (Hp012 : W2N curp = 0%nat \/ W2N curp = 1%nat \/ W2N curp = 2%nat) by lia.
    assert (Hpq : W2N curp <> W2N curp1 /\ (W2N curp1 < 3)%nat).
    { destruct Hp012 as [E|[E|E] ]; rewrite E in Hcur1; cbn in Hcur1; rewrite E, Hcur1; split; lia. }
    refine (conj Hcur1o _).
    assert (Hlen' : (Datatypes.length ctxs = 108)%nat) by exact Hlen.
    assert (Hbound : (36 * W2N curp + 35 <= Datatypes.length ctxs)%nat) by lia.
    assert (Hle : forall regs h, Datatypes.length (entry_ctxs (W2N curp) regs h ctxs) = Datatypes.length ctxs)
      by (intros; apply length_entry_ctxs; exact Hbound).
    assert (HDI : DiffInv ctxs -> DiffInv ctxs1)
      by (intro D; exact (diff_step (W2N curp) _ _ ctxs ctxs1 Hcurlt Hlen Htrap1 D)).
    destruct Htrap1 as (Htl & Htu & Htp).
    assert (Hn : nth (36 * W2N curp1 + 32) ctxs1 (bits.of_Z 32 0) = nth (36 * W2N curp1 + 32) ctxs (bits.of_Z 32 0)).
    { rewrite (Htu (36 * W2N curp1 + 32)%nat ltac:(rewrite Hle; lia) ltac:(rewrite mod36 by lia; discriminate) ltac:(lia)).
      exact (nth_entry_other (W2N curp) (W2N curp1) 32 _ _ ctxs Hbound (proj1 Hpq) ltac:(lia)). }
    assert (Hm : ((36 * W2N curp1) mod 36 = 0)%nat) by (rewrite Nat.mul_comm; apply Nat.mod_mul; lia).
    assert (Hoth : forall regs h, nth (36 * W2N curp1 + 0) (entry_ctxs (W2N curp) regs h ctxs) (bits.of_Z 32 0) = nth (36 * W2N curp1 + 0) ctxs (bits.of_Z 32 0))
      by (intros regs h; exact (nth_entry_other (W2N curp) (W2N curp1) 0 regs h ctxs Hbound (proj1 Hpq) ltac:(lia))).
    rewrite Nat.add_0_r in Hoth.
    assert (Hn0 : nth (36 * W2N curp1) ctxs1 (bits.of_Z 32 0) = nth (36 * W2N curp1) ctxs (bits.of_Z 32 0)).
    { rewrite (Htu (36 * W2N curp1)%nat ltac:(rewrite Hle; lia) ltac:(rewrite Hm; discriminate) ltac:(lia)). exact (Hoth _ _). }
    refine (conj _ (conj _ HDI)).
    - rewrite Hpc1, Hn. reflexivity.
    - rewrite (dyn_pmpcfg P curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1), Hn0. reflexivity.
  Qed.

  Theorem ecall_exec (P : Params) (HS2 : Stat2 P) (HK : KSafeGWS P) (HnP : pr_npn P = 3%nat)
    cs curp ctxs qs R m0 mc0 h0
    (HD : Dyn P curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
    (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
    (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
    (Hctx : CtxAll (pr_npn P) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun P cs (cs_of curp ctxs qs))
    (Hdiff : Hd3 ctxs curp) :
    runsToNonDet.runsTo XS (G0 m0 mc0 h0)
      (fun s3 => (exists m c1 pcE, RiscvMachine.getPc m = pcZ pcE /\ TrapSite pcE (RiscvMachine.getRegs m) /\ ExecOut P (h_pmpcfg0 h0) (W2N curp) qs m s3 c1) /\
                 NextRound P cs curp ctxs s3).
  Proof.
    destruct Hdiff as (HDI0 & Hp2lt).
    pose proof (dyn_len P curp ctxs qs R m0 mc0 h0 HD) as (Hlen & Hcurlt).
    pose proof (phaseS Hled P HS2 HK cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs) as U1.
    refine (UT_XS _ _ _ U1 _).
    intros t1 (_ & (lg & HTA1) & (m1x & mc1x & HTS1x & HRam1) & HRT1).
    refine (RT_XS _ _ _ HRT1 _).
    intros s1 (HG1 & HNW1 & HSP1 & HHI1 & HISO1).
    pose proof HNW1 as HNW1c.
    destruct HNW1c as (b_in1 & h1' & curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & Ht1 & (Hs1 & HD1 & Hpa1 & Huh1 & Hnn1 & Hus1 & Hca1 & Hpp1 & Hab1) & Hcur1 & (Hlq1 & Hag1) & Htrap1 & _).
    pose proof (phaseS Hled P HS2 HK cs curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1 Hpa1 Huh1 Hnn1 Hus1 Hca1 Hpp1 (AbsRun_trans _ _ _ _ Habs Hab1)) as U2.
    rewrite Hs1.
    refine (UT_XS _ _ _ U2 _).
    intros t2 (_ & _ & (m2x & mc2x & HTS2x & _) & HRT2).
    refine (RT_XS _ _ _ HRT2 _).
    intros s2 (HG2 & HNW2 & HSP2 & HHI2 & HISO2).
    pose proof HNW2 as HNW2c.
    destruct HNW2c as (b_in2 & h2' & curp2 & ctxs2 & qs2 & R2 & m2 & mc2 & h22 & Ht2 & (Hs2 & HD2 & Hpa2 & Huh2 & Hnn2 & Hus2 & Hca2 & Hpp2 & Hab2) & Hcur2 & (Hlq2 & Hag2) & Htrap2 & _).
    pose proof (phaseS Hled P HS2 HK cs curp2 ctxs2 qs2 R2 m2 mc2 h22 HD2 Hpa2 Huh2 Hnn2 Hus2 Hca2 Hpp2
                  (AbsRun_trans _ _ _ _ (AbsRun_trans _ _ _ _ Habs Hab1) Hab2)) as U3.
    rewrite Hs2.
    refine (UT_XS _ _ _ U3 _).
    intros t3 (_ & _ & (m3x & mc3x & HTS3x & _) & HRT3).
    refine (RT_XS _ _ _ HRT3 _).
    intros s3 (_ & HNW3 & HSP3 & HHI3 & HISO3).
    apply runsToNonDet.runsToDone.
    destruct HNW3 as (b_in3 & h3' & curp3 & ctxs3 & qs3 & R3 & m3 & mc3 & h23 & Ht3 & (Hs3 & HD3 & Hpa3 & Huh3 & Hnn3 & Hus3 & Hca3 & Hpp3 & Hab3) & Hcur3 & (Hlq3 & Hag3) & Htrap3 & Hpc3 & Hregs3).
    destruct HTA1 as (m & mc & HTS1 & pcE & Hpcm & Hsite & _).
    pose proof (dyn_len P curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1) as (Hlen1 & Hc1lt).
    pose proof (dyn_len P curp2 ctxs2 qs2 R2 m2 mc2 h22 HD2) as (Hlen2 & Hc2lt).
    rewrite HnP in Hlen, Hlen1, Hlen2, Hcurlt, Hc1lt, Hc2lt, Hcur1, Hcur2, Hcur3. cbn in Hlen, Hlen1, Hlen2.
    assert (Hlen' : (Datatypes.length ctxs = 108)%nat) by exact Hlen.
    assert (Hlen1' : (Datatypes.length ctxs1 = 108)%nat) by exact Hlen1.
    assert (Hlen2' : (Datatypes.length ctxs2 = 108)%nat) by exact Hlen2.
    apply (ctxs_k_trap_of (W2N curp) (getRegs b_in1) h1' ctxs ctxs1 (lenok _ 3 _ _ Hlen eq_refl Hcurlt) (trapstate_nomci _ _ _ HTS1x b_in1 h1' Ht1)) in Htrap1.
    apply (ctxs_k_trap_of (W2N curp1) (getRegs b_in2) h2' ctxs1 ctxs2 (lenok _ 3 _ _ Hlen1 eq_refl Hc1lt) (trapstate_nomci _ _ _ HTS2x b_in2 h2' Ht2)) in Htrap2.
    apply (ctxs_k_trap_of (W2N curp2) (getRegs b_in3) h3' ctxs2 ctxs3 (lenok _ 3 _ _ Hlen2 eq_refl Hc2lt) (trapstate_nomci _ _ _ HTS3x b_in3 h3' Ht3)) in Htrap3.
    rewrite (decode_k_sync _ _ _ (irq_of_entry (W2N curp) (getRegs b_in1) h1' ctxs (lenok _ 3 _ _ Hlen eq_refl Hcurlt) (trapstate_nomci _ _ _ HTS1x b_in1 h1' Ht1))) in Hag1.
    rewrite (decode_k_sync _ _ _ (irq_of_entry (W2N curp1) (getRegs b_in2) h2' ctxs1 (lenok _ 3 _ _ Hlen1 eq_refl Hc1lt) (trapstate_nomci _ _ _ HTS2x b_in2 h2' Ht2))) in Hag2.
    rewrite (decode_k_sync _ _ _ (irq_of_entry (W2N curp2) (getRegs b_in3) h3' ctxs2 (lenok _ 3 _ _ Hlen2 eq_refl Hc2lt) (trapstate_nomci _ _ _ HTS3x b_in3 h3' Ht3))) in Hag3.
    pose proof (cur3_facts (W2N curp) (W2N curp1) (W2N curp2) (W2N curp3) Hcurlt Hcur1 Hcur2 Hcur3) as Hall.
    destruct Hall as (Hq & Hr & Hpq & Hpr & Hp3).
    assert (HDI1 : DiffInv ctxs1) by exact (diff_step (W2N curp) _ _ ctxs ctxs1 Hcurlt Hlen Htrap1 HDI0).
    assert (HDI2 : DiffInv ctxs2) by exact (diff_step (W2N curp1) _ _ ctxs1 ctxs2 Hc1lt Hlen1 Htrap2 HDI1).
    refine (conj _ _).
    2: { (* l'etat du tour suivant *)
      exists curp3, ctxs3, qs3, R3, m3, mc3, h23.
      refine (conj Hs3 (conj HD3 (conj Hpa3 (conj Huh3 (conj Hnn3 (conj Hus3 (conj Hca3 (conj Hpp3 (conj _ (conj Hp3 _)))))))))).
      - exact (AbsRun_trans _ _ _ _ (AbsRun_trans _ _ _ _ (AbsRun_trans _ _ _ _ Habs Hab1) Hab2) Hab3).
      - intro D. refine (diff_step (W2N curp2) _ _ ctxs2 ctxs3 Hc2lt Hlen2 Htrap3 _).
        refine (diff_step (W2N curp1) _ _ ctxs1 ctxs2 Hc1lt Hlen1 Htrap2 _).
        exact (diff_step (W2N curp) _ _ ctxs ctxs1 Hcurlt Hlen Htrap1 D). }
    exists m, (c1_of (W2N curp)), pcE. refine (conj Hpcm (conj Hsite _)).
    exists m3, mc3, h23. refine (conj Hs3 _).
    (* le trap du premier cycle *)
    pose proof HTS1 as HTS1c.
    destruct HTS1c as (cause & info & mach' & mc' & _ & _ & _ & _ & _ & Ht & _ & _ & Hregs' & Hmem' & _).
    cbn [mpbase getMachine] in Hregs', Hmem'.
    rewrite Ht in Ht1.
    pose proof (f_equal mpbase Ht1) as Hb. pose proof (f_equal mpcsrs Ht1) as Hcs.
    cbn in Hb, Hcs. subst b_in1.
    assert (Hal : Zmod.unsigned (RiscvMachine.getPc m) mod 4 = 0 /\ Zmod.unsigned (RiscvMachine.getPc m) + 4 < 4294967296).
    { rewrite Hpcm. unfold pcZ.
      destruct Hsite as [ (E & _) | [ (E & _) | [ (E & _) | [ (E & _) | [ (E & _) | (E & _) ] ] ] ] ]; subst pcE;
        rewrite unsigned_ZToReg32 by (change (2 ^ 32) with 4294967296; lia); split; reflexivity || lia. }
    assert (Hmepc : h_mepc h1' = Zmod.unsigned (RiscvMachine.getPc m)).
    { pose proof (f_equal r_mepc Hcs) as E. cbn in E. cbv [trap_hw_i] in E. cbn [h_mepc] in E.
      unfold regToZ_unsigned in E. rewrite <- E. apply t8.T8Kernel.land_m4. exact (proj1 Hal). }
    pose proof (ctxs_roundtrip3 (W2N curp) (W2N curp1) (W2N curp2) 3 (RiscvMachine.getRegs mach') h1' ctxs ctxs1 (getRegs b_in2) h2' ctxs2
                  (getRegs b_in3) h3' ctxs3 Hpq Hpr Hcurlt Hq Hr Hlen Htrap1 Htrap2 Htrap3) as (RR & RP).
    destruct (own_c1 (W2N curp) (W2N curp1) (W2N curp2) Hp2lt Hcur1 Hcur2) as (Hoc1 & Hoc2).
    pose proof (dyn_cfgI P curp ctxs qs R m0 mc0 h0 HD HDI0 Hcurlt) as Hc0.
    pose proof (dyn_cfgI P curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1 HDI1 Hq) as Hc1.
    pose proof (dyn_cfgI P curp2 ctxs2 qs2 R2 m2 mc2 h22 HD2 HDI2 Hr) as Hc2.
    refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _))))))).
    - intros r0 Hr0 N11. rewrite (Hregs3 r0 Hr0), Hp3.
      exact (eq_trans (RR r0 Hr0 N11) (f_equal (fun rr => MinimalMMIO.getReg rr r0) Hregs')).
    - rewrite Hs3 in HSP3. unfold SpResume in HSP3. cbn [mpbase getMachine] in HSP3.
      rewrite HnP, <- Hcur3, Hp3 in HSP3. rewrite HSP3.
      rewrite (ctxs_other_trap (W2N curp) (W2N curp1) 2 3 (getRegs b_in2) h2' ctxs1 ctxs2 Hpq Hcurlt Hq Hlen1 ltac:(lia) ltac:(lia) Htrap2).
      destruct Htrap1 as (Htl & Htu & Htp).
      assert (Hbound : (36 * W2N curp + 35 <= Datatypes.length ctxs)%nat) by lia.
      assert (Hle : length (entry_ctxs (W2N curp) (RiscvMachine.getRegs mach') h1' ctxs) = length ctxs) by (apply length_entry_ctxs; exact Hbound).
      rewrite (Htu (36 * W2N curp + 2)%nat).
      + rewrite (nth_entry_2 (W2N curp) _ h1' ctxs Hbound).
        exact (f_equal (fun rr => MinimalMMIO.getReg rr 2) Hregs').
      + refine (Nat.lt_le_trans _ (Datatypes.length ctxs) _ _ (Nat.eq_le_incl _ _ (eq_sym Hle))); lia.
      + rewrite mod36 by lia. discriminate.
      + lia.
    - refine (eq_trans Hpc3 _). rewrite Hp3, RP, Hmepc. exact (pc_plus4 _ (proj1 Hal) (proj2 Hal)).
    - intros x Hx Hown.
      destruct (Hoc1 x (KOwnHi.notOwnStH _ _ Hown)) as (Hnq & Hnr).
      pose proof (HISO3 x Hx ltac:(change (~ KOwnHi.OwnStH (h_pmpcfg0 h22) x); rewrite Hc2; exact (nOH _ _ _ Hown Hnr))) as H3. rewrite Hs3 in H3. cbn [mpbase getMachine] in H3.
      pose proof (HISO2 x Hx ltac:(change (~ KOwnHi.OwnStH (h_pmpcfg0 h21) x); rewrite Hc1; exact (nOH _ _ _ Hown Hnq))) as H2. rewrite Hs2 in H2. cbn [mpbase getMachine] in H2.
      pose proof (HHI1 x Hx) as H1. rewrite Hs1, Ht in H1. cbn [mpbase getMachine] in H1.
      exact (eq_trans H3 (eq_trans H2 (eq_trans H1 (f_equal (fun mm => map.get mm x) Hmem')))).
    - intros x Hx.
      pose proof (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as E0.
      pose proof (UEnv_of_Dyn P curp3 ctxs3 qs3 R3 m3 mc3 h23 HS2 HD3 Huh3) as E3.
      pose proof (UEnv_code_same _ _ _ _ _ _ _ _ E3 E0 x Hx) as Hc.
      assert (HmemEq : RiscvMachine.getMem m = RiscvMachine.getMem m1x).
      { destruct HTS1x as (c2' & i2 & mb & mcb & _ & _ & _ & _ & _ & Htb & _ & _ & _ & Hmb & _).
        cbn [mpbase getMachine] in Hmb.
        pose proof (f_equal (fun y => RiscvMachine.getMem (getMachine (mpbase y))) (eq_trans (eq_sym Ht) Htb)) as E.
        cbn in E. rewrite Hmem' in E. rewrite E. exact Hmb. }
      rewrite Hc, HmemEq.
      exact (eq_sym (proj1 (proj2 HRam1) x (CodeReg_low x Hx))).
    - (* les regions du processus et de l'autre processus qui possede de la memoire sont disjointes *)
      rewrite Hc0. exact Hoc2.
    - (* domaine : RAM utilisateur, code et rodata sont en memoire dans [m] et [m3] *)
      intros x Hx.
      pose proof (UEnv_of_Dyn P curp ctxs qs R m0 mc0 h0 HS2 HD Hhi) as E0.
      pose proof (UEnv_of_Dyn P curp3 ctxs3 qs3 R3 m3 mc3 h23 HS2 HD3 Huh3) as E3.
      assert (HmemEq : RiscvMachine.getMem m = RiscvMachine.getMem m1x).
      { destruct HTS1x as (c2' & i2 & mb & mcb & _ & _ & _ & _ & _ & Htb & _ & _ & _ & Hmb & _).
        cbn [mpbase getMachine] in Hmb.
        pose proof (f_equal (fun y => RiscvMachine.getMem (getMachine (mpbase y))) (eq_trans (eq_sym Ht) Htb)) as E.
        cbn in E. rewrite Hmem' in E. rewrite E. exact Hmb. }
      destruct Hx as [Hram | Hcode].
      + split.
        * rewrite HmemEq.
          destruct E0 as (_ & _ & _ & _ & _ & Ram0 & _).
          pose proof (Ram0 x Hram) as N0.
          destruct (map.get (RiscvMachine.getMem m0) x) as [v|] eqn:Ev; [|exfalso; apply N0; reflexivity].
          destruct ((proj1 (proj1 HRam1)) x v Ev) as (v2 & H2). rewrite H2. discriminate.
        * destruct E3 as (_ & _ & _ & _ & _ & Ram3 & _). exact (Ram3 x Hram).
      + split.
        * rewrite HmemEq.
          rewrite (proj1 (proj2 HRam1) x (CodeReg_low x Hcode)).
          exact (UEnv_code_mapped _ _ _ _ E0 x Hcode).
        * exact (UEnv_code_mapped _ _ _ _ E3 x Hcode).
    - (* la valeur reprise dans a1 : tete de la file de l'endpoint pour une reception *)
      assert (Hnpn : (W2N curp < pr_npn P)%nat) by (rewrite HnP; exact Hcurlt).
      assert (Hbound : (36 * W2N curp + 35 <= Datatypes.length ctxs)%nat) by lia.
      assert (Hbound1 : (36 * W2N curp1 + 35 <= Datatypes.length ctxs1)%nat) by lia.
      assert (Hbound2 : (36 * W2N curp2 + 35 <= Datatypes.length ctxs2)%nat) by lia.
      assert (In11 : In 11 save_regs) by exact (in_save_regs 11 ltac:(lia) ltac:(discriminate)).
      assert (In17 : In 17 save_regs) by exact (in_save_regs 17 ltac:(lia) ltac:(discriminate)).
      assert (In10 : In 10 save_regs) by exact (in_save_regs 10 ltac:(lia) ltac:(discriminate)).
      pose proof (proj1 Hag3 (W2N curp) Hnpn) as A3.
      pose proof (proj1 Hag2 (W2N curp) Hnpn) as A2.
      pose proof (proj1 Hag1 (W2N curp) Hnpn) as A1.
      rewrite (Hregs3 11 In11), Hp3. change (Z.to_nat 11) with 11%nat.
      transitivity (AbsKernel.locals (absOf ctxs2 qs2) (W2N curp)).
      + change (nth (36 * W2N curp + 11) ctxs3 (bits.of_Z 32 0)) with (AbsKernel.locals (absOf ctxs3 qs3) (W2N curp)).
        rewrite A3.
        rewrite (step_other_locals _ _ _ _ _ _ _ (ltac:(rewrite decode_actor; intro E; apply Hpr; symmetry; exact E))).
        cbn [absOf AbsKernel.locals].
        exact (nth_entry_other (W2N curp2) (W2N curp) 11 (getRegs b_in3) h3' ctxs2 Hbound2 (not_eq_sym Hpr) ltac:(lia)).
      + transitivity (AbsKernel.locals (absOf ctxs1 qs1) (W2N curp)).
        * rewrite A2.
          rewrite (step_other_locals _ _ _ _ _ _ _ (ltac:(rewrite decode_actor; intro E; apply Hpq; symmetry; exact E))).
          cbn [absOf AbsKernel.locals].
          exact (nth_entry_other (W2N curp1) (W2N curp) 11 (getRegs b_in2) h2' ctxs1 Hbound1 (not_eq_sym Hpq) ltac:(lia)).
        * rewrite A1, abs_local_wspec.
          rewrite (nth_entry_saved (W2N curp) _ h1' ctxs 11 Hbound In11), (nth_entry_saved (W2N curp) _ h1' ctxs 17 Hbound In17),
                  (nth_entry_saved (W2N curp) _ h1' ctxs 10 Hbound In10).
          cbn [RiscvMachine.getRegs MetricRiscvMachine.getMachine].
          rewrite Hregs'. reflexivity.
  Qed.

End ChainS.

Theorem ecall_exec_img : forall cs curp ctxs qs R m0 mc0 h0, Dyn imgP curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) ->
  RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) ->
  USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) ->
  CtxAll (pr_npn imgP) ctxs -> PmpPc (RiscvMachine.getPc m0) h0 -> AbsRun imgP cs (cs_of curp ctxs qs) ->
  Hd3 ctxs curp ->
  runsToNonDet.runsTo XS (G0 m0 mc0 h0)
    (fun s2 => (exists m c1 pcE, RiscvMachine.getPc m = pcZ pcE /\ TrapSite pcE (RiscvMachine.getRegs m) /\ ExecOut imgP (h_pmpcfg0 h0) (W2N curp) qs m s2 c1) /\
               NextRound imgP cs curp ctxs s2).
Proof.
  intros. refine (ecall_exec Hled_img imgP (stat2_img E_pcode_ex) ksafeGWS_img _ cs curp ctxs qs R m0 mc0 h0 H H0 H1 H2 H3 H4 H5 H6 H7).
  vm_compute. reflexivity.
Qed.

(** [Hdiff] déchargée : vraie au départ de l'image, conservée tour après tour. *)
Lemma diff_inv_img : DiffInv ctxs_img.
Proof. unfold DiffInv, cfgc. vm_compute. repeat split; reflexivity. Qed.

(** B1 sur l'image : le premier état utilisateur de l'autre processus (consommateur si le producteur fait l'[ecall]). *)
Theorem ecall_exec_mid_img : forall cs curp ctxs qs R m0 mc0 h0, Dyn imgP curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) ->
  RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) ->
  USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) ->
  CtxAll (pr_npn imgP) ctxs -> PmpPc (RiscvMachine.getPc m0) h0 -> AbsRun imgP cs (cs_of curp ctxs qs) ->
  Hd3 ctxs curp ->
  runsToNonDet.runsTo XS (G0 m0 mc0 h0)
    (fun s1 => exists curp1 ctxs1 qs1 R1 m1 mc1 h21,
       s1 = mkMPrivMachine (mkMetricRiscvMachine m1 mc1) (of_hw h21) User /\
       Dyn imgP curp1 ctxs1 qs1 R1 m1 mc1 h21 /\ PmpAny h21 /\ UHi (RiscvMachine.getMem m1) /\
       RiscvMachine.getNextPc m1 = Zmod.add (RiscvMachine.getPc m1) (bits.of_Z 32 4) /\
       USt3 (RiscvMachine.getPc m1) (getReg (RiscvMachine.getRegs m1) 1) (getReg (RiscvMachine.getRegs m1) 8) /\
       CtxAll (pr_npn imgP) ctxs1 /\ PmpPc (RiscvMachine.getPc m1) h21 /\ AbsRun imgP cs (cs_of curp1 ctxs1 qs1) /\
       W2N curp1 = ((W2N curp + 1) mod pr_npn imgP)%nat /\
         RiscvMachine.getPc m1 = ZToReg (Z.land (Zmod.unsigned (nth (36 * W2N curp1 + 32) ctxs (bits.of_Z 32 0))) (-4)) /\
         h_pmpcfg0 h21 = cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp1) ctxs (bits.of_Z 32 0))) /\
         (DiffInv ctxs -> DiffInv ctxs1)).
Proof.
  intros. refine (ecall_exec_mid Hled_img imgP (stat2_img E_pcode_ex) ksafeGWS_img _ cs curp ctxs qs R m0 mc0 h0 H H0 H1 H2 H3 H4 H5 H6 H7).
  vm_compute. reflexivity.
Qed.

Theorem ecall_exec_img_di : forall cs curp ctxs qs R m0 mc0 h0, Dyn imgP curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) ->
  RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) ->
  USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) ->
  CtxAll (pr_npn imgP) ctxs -> PmpPc (RiscvMachine.getPc m0) h0 -> AbsRun imgP cs (cs_of curp ctxs qs) -> DiffInv ctxs -> (W2N curp < 2)%nat ->
  runsToNonDet.runsTo XS (G0 m0 mc0 h0)
    (fun s2 => (exists m c1 pcE, RiscvMachine.getPc m = pcZ pcE /\ TrapSite pcE (RiscvMachine.getRegs m) /\ ExecOut imgP (h_pmpcfg0 h0) (W2N curp) qs m s2 c1) /\
               NextRound imgP cs curp ctxs s2).
Proof.
  intros cs curp ctxs qs R m0 mc0 h0 HD H0 H1 H2 H3 H4 H5 H6 HDI Hc.
  refine (ecall_exec_img cs curp ctxs qs R m0 mc0 h0 HD H0 H1 H2 H3 H4 H5 H6 _).
  exact (diff_inv_hdiff _ curp ctxs eq_refl Hc HDI).
Qed.

(** Dyn, PmpAny, UHi, ..., Hdiff déchargées pour le premier état utilisateur de l'image, après [boot.s] : le noyau
    ([KOut.boot_good2_w]) donne l'état de départ de [ecall_exec_img_di], [diff_inv_img] donne [DiffInv]. *)
Require KOut KImageHex.
Theorem ecall_exec_boot (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (boot_regs (RiscvMachine.getRegs mb) h) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    runsToNonDet.runsTo XS s0
      (fun s2 => (exists m' c1 pcE, RiscvMachine.getPc m' = pcZ pcE /\ TrapSite pcE (RiscvMachine.getRegs m') /\
                    ExecOut imgP (h_pmpcfg0 h2) 0%nat qs_img m' s2 c1) /\
                 NextRound imgP (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img s2).
Proof.
  intros Hok DB Hhi s0 Hs0.
  assert (Hc : ZToReg 0x840 = ctx_of (pr_cbase imgP) (W2N (Wd 0))) by (vm_compute; reflexivity).
  destruct (KOut.boot_good2_w imgP mb h (Wd 0) ctxs_img qs_img KImageHex.R_img eq_refl eq_refl Hc Hok DB Hhi ctxs_img_all ctxs_img_cfg0 s0 Hs0)
    as (m & mc & h2 & Hs & HD & Hpa & Hhi2 & Hnpc & Hu & Hca & Hpp & _ & _).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  rewrite Hs.
  change 0%nat with (W2N (Wd 0)).
  refine (ecall_exec_img_di (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 HD Hpa Hhi2 Hnpc Hu Hca Hpp _ diff_inv_img ltac:(vm_compute; lia)).
  exists []. apply CRnil.
Qed.

Print Assumptions ecall_exec_boot.
Print Assumptions diff_inv_img.
Print Assumptions ecall_exec_img_di.

(** * De l'exécution à [ecall_contract] *)
Require compcert.common.Memory compcert.common.Values compcert.common.AST compcert.lib.Integers.
Require Import t8.T8Sim t8.T8Mem t8.T8Ext t8.T8Validate t8.T8Real.

Definition URof (P : Params) (c1 : Z) : word -> Prop :=
  fun a => pr_lo P <= Zmod.unsigned a /\ Zmod.unsigned a < 0x8000 /\ ~ OwnSt c1 a.

(** La région préservée : RAM utilisateur au-dessus de [pr_lo P] hors pile de l'autre processus, plus le code et le rodata. *)
Definition URc (P : Params) (c1 : Z) : word -> Prop := fun a => URof P c1 a \/ CodeReg a.

Theorem ecall_contract_exec (P : Params) (Hlo : pr_lo P <= 0x4000) (Hlo4 : 0x4000 <= pr_lo P) m m2 c0 c1
  (Hr : forall r, In r save_regs -> r <> 11 -> getReg (RiscvMachine.getRegs m2) r = getReg (RiscvMachine.getRegs m) r)
  (Hsp : getReg (RiscvMachine.getRegs m2) 2 = getReg (RiscvMachine.getRegs m) 2)
  (Hpc : RiscvMachine.getPc m2 = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4))
  (Hmem : forall x, pr_lo P <= Zmod.unsigned x -> ~ KOwnHi.OwnStH c1 x -> map.get (RiscvMachine.getMem m2) x = map.get (RiscvMachine.getMem m) x)
  (Hcode : forall x, CodeReg x -> map.get (RiscvMachine.getMem m2) x = map.get (RiscvMachine.getMem m) x)
  (Hdisj : forall x, OwnSt c0 x -> ~ OwnSt c1 x)
  {mmio_spec : MMIOSpec} (addr : compcert.common.Values.block -> Z -> Z) (s s' : st)
  (Rs : Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU s m)
  (Rs' : Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU s' m2)
  (Z0 : Rz s) (Z1 : Rz s')
  (Hread : forall mm, mrel addr mm s -> forall blk o n,
      compcert.common.Memory.Mem.load compcert.common.AST.Mint8unsigned mm blk o = Some (compcert.common.Values.Vint n) ->
      OwnSt c0 (ZToReg (addr blk o)) \/ CodeReg (ZToReg (addr blk o))) :
  ecall_contract addr s (getReg (RiscvMachine.getRegs m2) 11) s'.
Proof.
  refine (ecall_contract_from_roundtrip (MP := KCompile.mem32) (Regs := KCompile.localsL32) DomU (URc P c1) addr s s' m m2 _ Rs Rs' Z0 Z1 _ _ _).
  - refine (conj _ (conj eq_refl (conj Hpc _))).
    + intros r Hr0 N11.
      destruct (Z.eq_dec r 0) as [->|N0]; [reflexivity|].
      destruct (Z.eq_dec r 2) as [->|N2]; [exact Hsp|].
      exact (Hr r (in_save_regs r ltac:(lia) N2) N11).
    + intros a [ (Ha1 & Hlt & Ha2) | Hc ]; [exact (Hmem a Ha1 (nOHlow _ _ Hlt Ha2)) | exact (Hcode a Hc)].
  - intros a [ (Ha1 & Ha2 & _) | Hc ]; [left; split; [lia | exact Ha2] | right; exact Hc].
  - intros mm M blk o n Hl. destruct (Hread mm M blk o n Hl) as [Ho | Hc].
    + left. refine (conj _ (conj _ (Hdisj _ Ho))).
      * destruct Ho as [(_ & A) | (_ & A)]; [exact (Z.le_trans _ _ _ Hlo (proj1 A)) | exact (Z.le_trans _ _ _ Hlo (Z.le_trans _ _ _ (ltac:(lia) : (0x4000 <= 0x6000)%Z) (proj1 A)))].
      * destruct Ho as [(_ & A) | (_ & A)]; [exact (Z.lt_trans _ _ _ (proj2 A) (ltac:(lia) : (0x6000 < 0x8000)%Z)) | exact (proj2 A)].
    + right. exact Hc.
Qed.

Theorem ecall_contract_img {mmio_spec : MMIOSpec} cs curp ctxs qs R m0 mc0 h0
  (HD : Dyn imgP curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
  (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
  (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
  (Hctx : CtxAll (pr_npn imgP) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun imgP cs (cs_of curp ctxs qs))
  (Hdiff : Hd3 ctxs curp) :
  runsToNonDet.runsTo XS (G0 m0 mc0 h0)
    (fun s2 => exists m2 mc2 h22 m,
       s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
       (forall x, DomU x -> map.get (RiscvMachine.getMem m) x <> None /\ map.get (RiscvMachine.getMem m2) x <> None) /\
       getReg (RiscvMachine.getRegs m2) 11 =
         Wspec imgP (W2N curp) qs (getReg (RiscvMachine.getRegs m) 11) (getReg (RiscvMachine.getRegs m) 17) (getReg (RiscvMachine.getRegs m) 10) /\
       forall (addr : compcert.common.Values.block -> Z -> Z) (s s' : st),
         Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU s m ->
         Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU s' m2 -> Rz s -> Rz s' ->
         (forall mm, mrel addr mm s -> forall blk o n,
            compcert.common.Memory.Mem.load compcert.common.AST.Mint8unsigned mm blk o = Some (compcert.common.Values.Vint n) ->
            OwnSt (h_pmpcfg0 h0) (ZToReg (addr blk o)) \/ CodeReg (ZToReg (addr blk o))) ->
         ecall_contract addr s (getReg (RiscvMachine.getRegs m2) 11) s').
Proof.
  eapply runsToNonDet.runsTo_weaken; [exact (ecall_exec_img cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs Hdiff)|].
  intros s2 ((m & c1 & pcE & _ & _ & (m2 & mc2 & h22 & Hs2 & Hr & Hsp & Hpc & Hmem & Hcode & Hdisj & Hdom & Hw)) & _).
  exists m2, mc2, h22, m. refine (conj Hs2 (conj Hdom (conj Hw _))).
  intros addr s s' Rs Rs' Z0 Z1 Hread.
  exact (ecall_contract_exec imgP (proj1 (proj2 (stat2_img E_pcode_ex))) (ltac:(vm_compute; discriminate) : 0x4000 <= pr_lo imgP) m m2 (h_pmpcfg0 h0) c1 Hr Hsp Hpc Hmem Hcode Hdisj addr s s' Rs Rs' Z0 Z1 Hread).
Qed.


(** * Sans [Hread] : le contrat restreint aux mémoires confinées

    [Hread] (« tout octet que CompCert peut lire est dans la pile de [p] ou le code ») ne peut pas être déchargée telle
    quelle : [mrel addr mm s] ne contraint pas les blocs de [mm], donc [mm] peut avoir un bloc placé par [addr] sur la
    mémoire du noyau.  La conclusion [ecall_contract] est alors fausse pour cette [mm].  Ici le contrat est énoncé
    pour les mémoires [Confined] (tout octet lisible est dans la pile de [p] ou le code) : [Hread] disparaît des
    hypothèses et devient la propriété « la mémoire de CompCert du programme est confinée », qui ne dépend que du
    programme et de [addr]. *)
Lemma ecall_contract_conf_mono (C1 C2 : compcert.common.Memory.Mem.mem -> Prop) addr s w s' :
  (forall mm, C2 mm -> C1 mm) -> ecall_contract_conf C1 addr s w s' -> ecall_contract_conf C2 addr s w s'.
Proof. intros H (A & B & C & D). exact (conj A (conj B (conj C (fun m Hm M => D m (H m Hm) M)))). Qed.

Theorem ecall_contract_conf_exec (P : Params) (Hlo : pr_lo P <= 0x4000) (Hlo4 : 0x4000 <= pr_lo P) m m2 c0 c1
  (Hr : forall r, In r save_regs -> r <> 11 -> getReg (RiscvMachine.getRegs m2) r = getReg (RiscvMachine.getRegs m) r)
  (Hsp : getReg (RiscvMachine.getRegs m2) 2 = getReg (RiscvMachine.getRegs m) 2)
  (Hpc : RiscvMachine.getPc m2 = Zmod.add (RiscvMachine.getPc m) (bits.of_Z 32 4))
  (Hmem : forall x, pr_lo P <= Zmod.unsigned x -> ~ KOwnHi.OwnStH c1 x -> map.get (RiscvMachine.getMem m2) x = map.get (RiscvMachine.getMem m) x)
  (Hcode : forall x, CodeReg x -> map.get (RiscvMachine.getMem m2) x = map.get (RiscvMachine.getMem m) x)
  (Hdisj : forall x, OwnSt c0 x -> ~ OwnSt c1 x)
  {mmio_spec : MMIOSpec} (addr : compcert.common.Values.block -> Z -> Z) (s s' : st)
  (Rs : Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU s m)
  (Rs' : Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU s' m2)
  (Z0 : Rz s) (Z1 : Rz s') :
  ecall_contract_conf (Confined (fun a => OwnSt c0 a \/ CodeReg a) addr) addr s (getReg (RiscvMachine.getRegs m2) 11) s'.
Proof.
  refine (ecall_contract_conf_mono (Confined (URc P c1) addr) _ addr s _ s' _ _).
  - intros mm CF blk o n Hl. destruct (CF blk o n Hl) as [Ho | Hc].
    + left. refine (conj _ (conj _ (Hdisj _ Ho))).
      * destruct Ho as [(_ & A) | (_ & A)]; [exact (Z.le_trans _ _ _ Hlo (proj1 A)) | exact (Z.le_trans _ _ _ Hlo (Z.le_trans _ _ _ (ltac:(lia) : (0x4000 <= 0x6000)%Z) (proj1 A)))].
      * destruct Ho as [(_ & A) | (_ & A)]; [exact (Z.lt_trans _ _ _ (proj2 A) (ltac:(lia) : (0x6000 < 0x8000)%Z)) | exact (proj2 A)].
    + right. exact Hc.
  - refine (ecall_contract_conf_from_roundtrip (MP := KCompile.mem32) (Regs := KCompile.localsL32) DomU (URc P c1) addr s s' m m2 _ Rs Rs' Z0 Z1 _ _).
    + refine (conj _ (conj eq_refl (conj Hpc _))).
      * intros r Hr0 N11.
        destruct (Z.eq_dec r 0) as [->|N0]; [reflexivity|].
        destruct (Z.eq_dec r 2) as [->|N2]; [exact Hsp|].
        exact (Hr r (in_save_regs r ltac:(lia) N2) N11).
      * intros a [ (Ha1 & Hlt & Ha2) | Hc ]; [exact (Hmem a Ha1 (nOHlow _ _ Hlt Ha2)) | exact (Hcode a Hc)].
    + intros a [ (Ha1 & Ha2 & _) | Hc ]; [left; split; [lia | exact Ha2] | right; exact Hc].
Qed.

Theorem ecall_contract_conf_img {mmio_spec : MMIOSpec} cs curp ctxs qs R m0 mc0 h0
  (HD : Dyn imgP curp ctxs qs R m0 mc0 h0) (Hpmp : PmpAny h0) (Hhi : UHi (RiscvMachine.getMem m0))
  (Hnpc : RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4))
  (Hu : USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8))
  (Hctx : CtxAll (pr_npn imgP) ctxs) (Hpcc : PmpPc (RiscvMachine.getPc m0) h0) (Habs : AbsRun imgP cs (cs_of curp ctxs qs))
  (Hdiff : Hd3 ctxs curp) :
  runsToNonDet.runsTo XS (G0 m0 mc0 h0)
    (fun s2 => exists m2 mc2 h22 m,
       s2 = mkMPrivMachine (mkMetricRiscvMachine m2 mc2) (of_hw h22) User /\
       (forall x, DomU x -> map.get (RiscvMachine.getMem m) x <> None /\ map.get (RiscvMachine.getMem m2) x <> None) /\
       getReg (RiscvMachine.getRegs m2) 11 =
         Wspec imgP (W2N curp) qs (getReg (RiscvMachine.getRegs m) 11) (getReg (RiscvMachine.getRegs m) 17) (getReg (RiscvMachine.getRegs m) 10) /\
       forall (addr : compcert.common.Values.block -> Z -> Z) (s s' : st),
         Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU s m ->
         Rm (Mem := KCompile.mem32) (Regs := KCompile.localsL32) DomU s' m2 -> Rz s -> Rz s' ->
         ecall_contract_conf (Confined (fun a => OwnSt (h_pmpcfg0 h0) a \/ CodeReg a) addr) addr s (getReg (RiscvMachine.getRegs m2) 11) s').
Proof.
  eapply runsToNonDet.runsTo_weaken; [exact (ecall_exec_img cs curp ctxs qs R m0 mc0 h0 HD Hpmp Hhi Hnpc Hu Hctx Hpcc Habs Hdiff)|].
  intros s2 ((m & c1 & pcE & _ & _ & (m2 & mc2 & h22 & Hs2 & Hr & Hsp & Hpc & Hmem & Hcode & Hdisj & Hdom & Hw)) & _).
  exists m2, mc2, h22, m. refine (conj Hs2 (conj Hdom (conj Hw _))).
  intros addr s s' Rs Rs' Z0 Z1.
  exact (ecall_contract_conf_exec imgP (proj1 (proj2 (stat2_img E_pcode_ex))) (ltac:(vm_compute; discriminate) : 0x4000 <= pr_lo imgP) m m2 (h_pmpcfg0 h0) c1 Hr Hsp Hpc Hmem Hcode Hdisj addr s s' Rs Rs' Z0 Z1).
Qed.

Print Assumptions ecall_contract_conf_img.


(** B1' : [ecall_exec_mid_img] sous [DiffInv] (vraie pour [ctxs_img]). *)
Theorem ecall_exec_mid_img_di : forall cs curp ctxs qs R m0 mc0 h0, Dyn imgP curp ctxs qs R m0 mc0 h0 -> PmpAny h0 -> UHi (RiscvMachine.getMem m0) ->
  RiscvMachine.getNextPc m0 = Zmod.add (RiscvMachine.getPc m0) (bits.of_Z 32 4) ->
  USt3 (RiscvMachine.getPc m0) (getReg (RiscvMachine.getRegs m0) 1) (getReg (RiscvMachine.getRegs m0) 8) ->
  CtxAll (pr_npn imgP) ctxs -> PmpPc (RiscvMachine.getPc m0) h0 -> AbsRun imgP cs (cs_of curp ctxs qs) -> DiffInv ctxs -> (W2N curp < 2)%nat ->
  runsToNonDet.runsTo XS (G0 m0 mc0 h0)
    (fun s1 => exists curp1 ctxs1 qs1 R1 m1 mc1 h21,
       s1 = mkMPrivMachine (mkMetricRiscvMachine m1 mc1) (of_hw h21) User /\
       Dyn imgP curp1 ctxs1 qs1 R1 m1 mc1 h21 /\ PmpAny h21 /\ UHi (RiscvMachine.getMem m1) /\
       RiscvMachine.getNextPc m1 = Zmod.add (RiscvMachine.getPc m1) (bits.of_Z 32 4) /\
       USt3 (RiscvMachine.getPc m1) (getReg (RiscvMachine.getRegs m1) 1) (getReg (RiscvMachine.getRegs m1) 8) /\
       CtxAll (pr_npn imgP) ctxs1 /\ PmpPc (RiscvMachine.getPc m1) h21 /\ AbsRun imgP cs (cs_of curp1 ctxs1 qs1) /\
       W2N curp1 = ((W2N curp + 1) mod pr_npn imgP)%nat /\
       RiscvMachine.getPc m1 = ZToReg (Z.land (Zmod.unsigned (nth (36 * W2N curp1 + 32) ctxs (bits.of_Z 32 0))) (-4)) /\
         h_pmpcfg0 h21 = cfg_of_snip (Zmod.unsigned (nth (36 * W2N curp1) ctxs (bits.of_Z 32 0))) /\
         (DiffInv ctxs -> DiffInv ctxs1)).
Proof.
  intros cs curp ctxs qs R m0 mc0 h0 HD H0 H1 H2 H3 H4 H5 H6 HDI Hc.
  refine (ecall_exec_mid_img cs curp ctxs qs R m0 mc0 h0 HD H0 H1 H2 H3 H4 H5 H6 _).
  exact (diff_inv_hdiff _ curp ctxs eq_refl Hc HDI).
Qed.

(** B1' : depuis l'état de départ de l'image, le premier [ecall] du producteur fait passer le noyau au premier état
    utilisateur du consommateur : processus 1, [pc = 0x3000] (l'entrée sauvegardée de [ctxs_img] à l'indice 36 + 32),
    avec son [Dyn imgP (Wd 1) …]. *)
Theorem kernel_switch_first_user (mb : RiscvMachine.RiscvMachine) (h : HW) :
  @hw_okM 32 h -> DynBoot imgP (Wd 0) ctxs_img qs_img KImageHex.R_img mb -> UHi (RiscvMachine.getMem mb) ->
  forall s0, StRet (boot_regs (RiscvMachine.getRegs mb) h) (RiscvMachine.getMem mb)
               (RiscvMachine.getXAddrs mb) (RiscvMachine.getLog mb) (hboot h) s0 ->
  exists m mc h2, s0 = G0 m mc h2 /\ Dyn imgP (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 /\
    runsToNonDet.runsTo XS s0
      (fun s1 => exists curp1 ctxs1 qs1 R1 m1 mc1 h21,
         s1 = mkMPrivMachine (mkMetricRiscvMachine m1 mc1) (of_hw h21) User /\
         Dyn imgP curp1 ctxs1 qs1 R1 m1 mc1 h21 /\ PmpAny h21 /\ UHi (RiscvMachine.getMem m1) /\
         RiscvMachine.getNextPc m1 = Zmod.add (RiscvMachine.getPc m1) (bits.of_Z 32 4) /\
         USt3 (RiscvMachine.getPc m1) (getReg (RiscvMachine.getRegs m1) 1) (getReg (RiscvMachine.getRegs m1) 8) /\
         CtxAll (pr_npn imgP) ctxs1 /\ PmpPc (RiscvMachine.getPc m1) h21 /\
         AbsRun imgP (cs_of (Wd 0) ctxs_img qs_img) (cs_of curp1 ctxs1 qs1) /\
         W2N curp1 = 1%nat /\ RiscvMachine.getPc m1 = ZToReg 0x3000 /\ h_pmpcfg0 h21 = cfgP1 /\ DiffInv ctxs1).
Proof.
  intros Hok DB Hhi s0 Hs0.
  assert (Hc : ZToReg 0x840 = ctx_of (pr_cbase imgP) (W2N (Wd 0))) by (vm_compute; reflexivity).
  destruct (KOut.boot_good2_w imgP mb h (Wd 0) ctxs_img qs_img KImageHex.R_img eq_refl eq_refl Hc Hok DB Hhi ctxs_img_all ctxs_img_cfg0 s0 Hs0)
    as (m & mc & h2 & Hs & HD & Hpa & Hhi2 & Hnpc & Hu & Hca & Hpp & _ & _).
  exists m, mc, h2. refine (conj Hs (conj HD _)).
  rewrite Hs.
  eapply runsToNonDet.runsTo_weaken;
    [ exact (ecall_exec_mid_img_di (cs_of (Wd 0) ctxs_img qs_img) (Wd 0) ctxs_img qs_img KImageHex.R_img m mc h2 HD Hpa Hhi2 Hnpc Hu Hca Hpp
               ltac:(exists []; apply CRnil) diff_inv_img ltac:(vm_compute; lia)) | ].
  intros s1 (curp1 & ctxs1 & qs1 & R1 & m1 & mc1 & h21 & Es1 & HD1 & Hpa1 & Huh1 & Hnn1 & Hus1 & Hca1 & Hpp1 & Hab1 & Hne & Hpc1 & Hcfg1 & HDI1).
  pose proof (dyn_len imgP curp1 ctxs1 qs1 R1 m1 mc1 h21 HD1) as (_ & Hlt).
  assert (E1 : W2N curp1 = 1%nat) by (rewrite Hne; vm_compute; reflexivity).
  exists curp1, ctxs1, qs1, R1, m1, mc1, h21.
  refine (conj Es1 (conj HD1 (conj Hpa1 (conj Huh1 (conj Hnn1 (conj Hus1 (conj Hca1 (conj Hpp1 (conj Hab1 (conj E1 (conj _ (conj _ (HDI1 diff_inv_img))))))))))))).
  - rewrite Hpc1, E1. vm_compute. reflexivity.
  - rewrite Hcfg1, E1. vm_compute. reflexivity.
Qed.

Print Assumptions ecall_exec_mid_img_di.
Print Assumptions kernel_switch_first_user.
