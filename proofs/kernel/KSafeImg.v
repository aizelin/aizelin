(** * B3 : `KSafe imgP` — la sûreté du cycle du noyau pour l'image réelle.

    Borne de domaine de [Fk imgP] dans [S_img] (la mémoire du noyau est faite de deux blocs séparés par le trou
    [0x1820, 0x2000)), puis [KSafe imgP] à partir de [KRTEmbed.leaf_safe]. *)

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
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

Definition InImg (a : word) (n : Z) : Prop :=
  Zmod.unsigned a + n <= 0x1820 \/ (0x1C00 <= Zmod.unsigned a /\ Zmod.unsigned a + n <= 0x1E00) \/
  (0x2000 <= Zmod.unsigned a /\ Zmod.unsigned a + n <= 0x2800) \/
  (0x3000 <= Zmod.unsigned a /\ Zmod.unsigned a + n <= 0x3100).

Lemma dom_img_of_Rg a n P : Dom (Rg a n) P -> 0 <= n -> InImg a n -> Dom S_img P.
Proof.
  intros D Hn Hi. eapply Dom_mono; [|exact D]. intros x Hx.
  pose proof (Zmod.unsigned_range a) as Hr.
  assert (HM : 2 ^ 32 = 4294967296) by reflexivity.
  pose proof (Rg_Ur a n x Hn ltac:(unfold InImg in Hi; lia) Hx) as H. unfold Ur in H.
  unfold S_img, InImg in *. lia.
Qed.

Lemma Rg_img a n x : 0 <= n -> InImg a n -> Rg a n x -> S_img x.
Proof.
  intros Hn Hi Hx.
  pose proof (Zmod.unsigned_range a) as Hr.
  assert (HM : 2 ^ 32 = 4294967296) by reflexivity.
  pose proof (Rg_Ur a n x Hn ltac:(unfold InImg in Hi; lia) Hx) as H. unfold Ur in H.
  unfold S_img, InImg in *. lia.
Qed.

Lemma Dom_sep_same S P Q : Dom S P -> Dom S Q -> Dom S (sep P Q).
Proof.
  intros H1 H2. eapply Dom_mono; [|exact (Dom_sep _ _ _ _ H1 H2)]. intros x [H|H]; exact H.
Qed.

Lemma len_args_img : length args_img = 8%nat. Proof. reflexivity. Qed.
Lemma len_msg : length msg_bytes = 21%nat. Proof. reflexivity. Qed.
Lemma len_qs : length qs_img = 2%nat. Proof. reflexivity. Qed.
Lemma Hcur4 : Zmod.add (Wd 0x800) (bits.of_Z 32 4) = Wd 0x804. Proof. vm_compute. reflexivity. Qed.
Lemma Havail : Zmod.unsigned (Zmod.sub (Wd 0x1800) (Wd 0x1000)) = 2048. Proof. vm_compute. reflexivity. Qed.

Ltac inimg :=
  unfold InImg; repeat rewrite unsigned_Wd' by lia;
  repeat first [ rewrite len_k | rewrite len_entry | rewrite len_tramp | rewrite len_exit | rewrite len_prod | rewrite len_cons
               | rewrite len_snip0 | rewrite len_snip1 | rewrite len_snip2 | rewrite len_idle
               | rewrite len_args_img | rewrite len_msg | rewrite len_qs ];
  first [ (left; lia) | (right; left; split; lia) | (right; right; left; split; lia) | (right; right; right; split; lia) ].

Ltac dprog := eapply dom_img_of_Rg; [apply Dom_program|lia|inimg].

Lemma Fk_dom_img (curp : word) (ctxs' : list word) (qs : list (list word * list word)) :
  length ctxs' = 108%nat -> length qs = 2%nat -> (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = 4)%nat) ->
  Dom S_img (Fk (Wd 0x280) (Wd 0x1000) (Wd 0x1800) args_img (Wd 0x100) 172 860 imgR00
               (Wd 0x800) (Wd 0x840) (Wd 0xA00) (Wd 0xA40) (Wd 0xA50) (Wd 0xA60) curp ctxs' qs
               [Wd 0; Wd 1; Wd 2] [Wd 0; Wd 1] [Wd 1; Wd 0] 3%nat 4%nat).
Proof.
  intros Hl Hlq Hq.
  unfold Fk, Aker, Bker, RdataK, RexE, RexecKx, RexecK, RuserCode, RsnipK.
  rewrite Ht, Hr, Hu1, Hu2, Hu3, Hs0, Hs1, Hs2.
  apply Dom_sep_same.
  - apply Dom_sep_same.
    + apply Dom_sep_same.
      * apply Dom_sep_same.
        -- eapply dom_img_of_Rg; [apply Dom_program|lia|inimg].
        -- eapply dom_img_of_Rg; [apply Dom_mem_available| pose proof (Zmod.unsigned_range (Zmod.sub (Wd 0x1800) (Wd 0x1000))); lia
                                 | unfold InImg; rewrite unsigned_Wd' by lia; rewrite Havail; left; lia].
      * apply Dom_sep_same.
        -- eapply dom_img_of_Rg; [apply Dom_scalars|lia|inimg].
        -- eapply dom_img_of_Rg; [apply Dom_ptsto_bytes|lia|inimg].
    + apply Dom_sep_same.
      * apply Dom_sep_same.
        -- eapply dom_img_of_Rg; [apply Dom_program|lia|inimg].
        -- apply Dom_sep_same; [dprog | apply Dom_sep_same; [dprog | apply Dom_sep_same; [dprog | dprog] ] ].
      * apply Dom_sep_same.
        -- eapply dom_img_of_Rg; [apply Dom_program|lia|inimg].
        -- apply Dom_sep_same.
           ++ eapply dom_img_of_Rg; [apply Dom_program|lia|inimg].
           ++ apply Dom_sep_same; [dprog | dprog].
  - apply Dom_sep_same.
    + apply Dom_sep_same.
      * eapply dom_img_of_Rg; [apply Dom_scalar32|lia|inimg].
      * rewrite Hcur4. eapply dom_img_of_Rg; [apply Dom_scalar32|lia|inimg].
    +       eapply Dom_mono; [|exact (Dom_KArrs (Wd 0x840) (Wd 0xA00) (Wd 0xA40) (Wd 0xA50) (Wd 0xA60) 4 ctxs' qs
                                [Wd 0; Wd 1; Wd 2] [Wd 0; Wd 1] [Wd 1; Wd 0] Hq ltac:(vm_compute; reflexivity))].
      intros x Hx. destruct Hx as [ H | [ H | [ H | [ H | H ] ] ] ]; refine (Rg_img _ _ x _ _ H).
      all: first [ (rewrite ?Hlq; cbn [length]; lia) | (rewrite ?Hl; rewrite ?Hlq; cbn [length]; inimg) ].
Qed.

Section KSafe.
  Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.

  Lemma ksafe_of_dom (P : Params) : Stat P ->
    (forall curp ctxs qs, length ctxs = (36 * pr_npn P)%nat -> length qs = pr_nen P ->
       (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = pr_capn P)%nat) ->
       Dom S_img (Fk (pr_pf P) (pr_slo P) (pr_shi P)
                    (args8 (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P) (pr_tdst P) (pr_ne P) (pr_cap P))
                    (pr_entry P) (pr_ie P) (pr_it P) (pr_R00 P) (pr_cur P) (pr_cbase P) (pr_qbase P) (pr_tdom P) (pr_tsrc P)
                    (pr_tdst P) curp ctxs qs (pr_doms P) (pr_srcs P) (pr_dsts P) (pr_npn P) (pr_capn P))) ->
    KSafe P.
  Proof.
    intros HS Hdomf curp ctxs qs R m0 mc0 h0 sl lg t HD Hpmp HPC HTS HTA.
    destruct P as [pf shi slo cur cbase qbase tdom tsrc tdst ne cap doms srcs dsts npn nen capn R00 entry ie it lo].
    cbv [Stat] in HS. cbv [Dyn] in HD. cbn [pr_npn pr_nen pr_capn pr_pf pr_slo pr_shi pr_cur pr_cbase pr_qbase pr_tdom pr_tsrc
      pr_tdst pr_ne pr_cap pr_doms pr_srcs pr_dsts pr_R00 pr_entry pr_ie pr_it] in Hdomf.
    destruct HS as (Hne & Hcap & Hnp & Hl3 & Hl4 & Hl5 & Hbig & Hstk1 & Hstk2 & Hea & Her & Hdisj & Hrem_t & Hal_t & Hjal
                    & Halr & Halu & Hra4 & Hca4 & Hcr4 & Hcodefar & Hca & Hcb & Hklt).
    destruct HD as (Hl1 & Hl2 & Hcur & Hinv & Hok0 & Hent & Hmscr & Hksp & HF0 & Hsub0 & Hregs0 & Hvalid0 & Hwr & HPD).
    cbv [Kset_of] in HPC.
    exact (leaf_safe pf shi cur cbase qbase tdom tsrc tdst ne cap curp ctxs qs doms srcs dsts npn nen capn
             R slo R00 m0 mc0 h0 entry ie it sl t Hne Hcap Hnp Hl1 Hl2 Hl3 Hl4 Hl5 Hcur Hinv Hbig Hstk1 Hstk2 (proj1 HPD)
             Hok0 Hent Hmscr (Hksp _ Hcur) Hea Her (Hdisj _ Hcur) Hrem_t Hal_t Hjal Halr Halu Hra4 Hca4 Hcr4
             (Hcodefar _ Hcur) Hca Hcb HF0 Hsub0 Hregs0 Hvalid0 HPC (TrapState_G _ _ _ HTS) Hpmp
             (fun ctxs' Hl' m Hm k Hk => Hdomf curp ctxs' qs (eq_trans Hl' Hl1) Hl2 Hinv m Hm k Hk)).
  Qed.
End KSafe.

Theorem ksafe_img : KSafe imgP.
Proof.
  refine (ksafe_of_dom imgP (proj1 (stat2_img E_pcode_ex)) _).
  intros curp ctxs qs Hl Hlq Hq.
  exact (Fk_dom_img curp ctxs qs Hl Hlq Hq).
Qed.
