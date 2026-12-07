(** * Interruptions, phase 2, lot L4 (b1) : domaine exact de la mémoire du noyau au-dessus de 0x1C00.

    [KSafeImg.Fk_dom_img] borne le domaine de [Fk imgP] par [S_img], qui contient des plages entières
    ([0x1C00, 0x1E00), [0x2000, 0x2800), [0x3000, 0x3100)) alors que le noyau n'y possède que les octets des
    programmes (idle 20 octets en 0x1C00, producteur 156 octets en 0x2000, message 21 octets en 0x20A0, consommateur
    124 octets en 0x3000).  [S_fine] est le domaine exact ; [Fk_dom_fine] reprend la preuve de [Fk_dom_img] avec ces
    plages, [KFoot_img_fine] l'énonce pour l'empreinte [KFoot] du noyau de l'image.  Conséquence : un octet de
    [[0x1C00, 0x4000)] qui n'est pas un octet de programme n'est pas dans l'empreinte du noyau, donc le cadre mémoire
    de [CycPostI] s'y applique. *)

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
Require Import KImageLayout KImageStat KImageBoot KImageEx KRTEmbed KSafeImg KSafeGI.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

(** Le domaine exact : le bas de la mémoire (noyau, piles, tableaux), puis les seuls octets des programmes. *)
Definition S_fine (k : word) : Prop :=
  Zmod.unsigned k < 0x1820 \/ (0x1C00 <= Zmod.unsigned k < 0x1C28) \/ (0x2000 <= Zmod.unsigned k < 0x209C) \/
  (0x20A0 <= Zmod.unsigned k < 0x20B5) \/ (0x3000 <= Zmod.unsigned k < 0x307C).

Definition InFine (a : word) (n : Z) : Prop :=
  Zmod.unsigned a + n <= 0x1820 \/ (0x1C00 <= Zmod.unsigned a /\ Zmod.unsigned a + n <= 0x1C28) \/
  (0x2000 <= Zmod.unsigned a /\ Zmod.unsigned a + n <= 0x209C) \/
  (0x20A0 <= Zmod.unsigned a /\ Zmod.unsigned a + n <= 0x20B5) \/
  (0x3000 <= Zmod.unsigned a /\ Zmod.unsigned a + n <= 0x307C).

Lemma dom_fine_of_Rg a n P : Dom (Rg a n) P -> 0 <= n -> InFine a n -> Dom S_fine P.
Proof.
  intros D Hn Hi. eapply Dom_mono; [|exact D]. intros x Hx.
  pose proof (Zmod.unsigned_range a) as Hr.
  assert (HM : 2 ^ 32 = 4294967296) by reflexivity.
  pose proof (Rg_Ur a n x Hn ltac:(unfold InFine in Hi; lia) Hx) as H. unfold Ur in H.
  unfold S_fine, InFine in *. lia.
Qed.

Lemma Rg_fine a n x : 0 <= n -> InFine a n -> Rg a n x -> S_fine x.
Proof.
  intros Hn Hi Hx.
  pose proof (Zmod.unsigned_range a) as Hr.
  assert (HM : 2 ^ 32 = 4294967296) by reflexivity.
  pose proof (Rg_Ur a n x Hn ltac:(unfold InFine in Hi; lia) Hx) as H. unfold Ur in H.
  unfold S_fine, InFine in *. lia.
Qed.

Lemma Dom_sep_fine S P Q : Dom S P -> Dom S Q -> Dom S (sep P Q).
Proof.
  intros H1 H2. eapply Dom_mono; [|exact (Dom_sep _ _ _ _ H1 H2)]. intros x [H|H]; exact H.
Qed.

Ltac infine :=
  unfold InFine; repeat rewrite unsigned_Wd' by lia;
  repeat first [ rewrite len_k | rewrite len_entry | rewrite len_tramp | rewrite len_exit | rewrite len_prod | rewrite len_cons
               | rewrite len_snip0 | rewrite len_snip1 | rewrite len_snip2 | rewrite len_idle
               | rewrite len_args_img | rewrite len_msg | rewrite len_qs ];
  first [ (left; lia) | (right; left; split; lia) | (right; right; left; split; lia)
        | (right; right; right; left; split; lia) | (right; right; right; right; split; lia) ].

Ltac dprogf := eapply dom_fine_of_Rg; [apply Dom_program|lia|infine].

Lemma Fk_dom_fine (curp : word) (ctxs' : list word) (qs : list (list word * list word)) :
  length ctxs' = 108%nat -> length qs = 2%nat -> (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = 4)%nat) ->
  Dom S_fine (Fk (Wd 0x280) (Wd 0x1000) (Wd 0x1800) args_img (Wd 0x100) 172 860 imgR00
               (Wd 0x800) (Wd 0x840) (Wd 0xA00) (Wd 0xA40) (Wd 0xA50) (Wd 0xA60) curp ctxs' qs
               [Wd 0; Wd 1; Wd 2] [Wd 0; Wd 2] [Wd 2; Wd 1] 3%nat 4%nat).
Proof.
  intros Hl Hlq Hq.
  unfold Fk, Aker, Bker, RdataK, RexE, RexecKx, RexecK, RuserCode, RsnipK.
  rewrite Ht, Hr, Hu1, Hu2, Hu3, Hs0, Hs1, Hs2.
  apply Dom_sep_fine.
  - apply Dom_sep_fine.
    + apply Dom_sep_fine.
      * apply Dom_sep_fine.
        -- eapply dom_fine_of_Rg; [apply Dom_program|lia|infine].
        -- eapply dom_fine_of_Rg; [apply Dom_mem_available| pose proof (Zmod.unsigned_range (Zmod.sub (Wd 0x1800) (Wd 0x1000))); lia
                                 | unfold InFine; rewrite unsigned_Wd' by lia; rewrite Havail; left; lia].
      * apply Dom_sep_fine.
        -- eapply dom_fine_of_Rg; [apply Dom_scalars|lia|infine].
        -- eapply dom_fine_of_Rg; [apply Dom_ptsto_bytes|lia|infine].
    + apply Dom_sep_fine.
      * apply Dom_sep_fine.
        -- eapply dom_fine_of_Rg; [apply Dom_program|lia|infine].
        -- apply Dom_sep_fine; [dprogf | apply Dom_sep_fine; [dprogf | apply Dom_sep_fine; [dprogf | dprogf] ] ].
      * apply Dom_sep_fine.
        -- eapply dom_fine_of_Rg; [apply Dom_program|lia|infine].
        -- apply Dom_sep_fine.
           ++ eapply dom_fine_of_Rg; [apply Dom_program|lia|infine].
           ++ apply Dom_sep_fine; [dprogf | dprogf].
  - apply Dom_sep_fine.
    + apply Dom_sep_fine.
      * eapply dom_fine_of_Rg; [apply Dom_scalar32|lia|infine].
      * rewrite Hcur4. eapply dom_fine_of_Rg; [apply Dom_scalar32|lia|infine].
    +       eapply Dom_mono; [|exact (Dom_KArrs (Wd 0x840) (Wd 0xA00) (Wd 0xA40) (Wd 0xA50) (Wd 0xA60) 4 ctxs' qs
                                [Wd 0; Wd 1; Wd 2] [Wd 0; Wd 2] [Wd 2; Wd 1] Hq ltac:(vm_compute; reflexivity))].
      intros x Hx. destruct Hx as [ H | [ H | [ H | [ H | H ] ] ] ]; refine (Rg_fine _ _ x _ _ H).
      all: first [ (rewrite ?Hlq; cbn [length]; lia) | (rewrite ?Hl; rewrite ?Hlq; cbn [length]; infine) ].
Qed.

(** L'empreinte du noyau de l'image est dans [S_fine] : au-dessus de 0x1C00, seulement des octets de programme. *)
Lemma KFoot_img_fine curp ctxs qs (x : word) :
  length ctxs = 108%nat -> length qs = 2%nat -> (forall uf, In uf qs -> (length (fst uf) + length (snd uf) = 4)%nat) ->
  KFoot imgP curp ctxs qs x -> S_fine x.
Proof.
  intros Hl Hlq Hq HK.
  destruct HK as (m1 & v & HF & Hv).
  refine (Fk_dom_fine curp ctxs qs Hl Hlq Hq m1 HF x _).
  rewrite Hv. discriminate.
Qed.

Print Assumptions Fk_dom_fine.
Print Assumptions KFoot_img_fine.
