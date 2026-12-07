(** * J8 / A2 (fin) : depuis l'état de reset.

    [KFinal.system_runs_hex] part de l'état atteint à la fin de [boot.s] ([StRet]).  Ici on part de l'état de
    reset lui-même : pc 0, mode M, CSR quelconques mais valides ([hw_ok]), registres définis, RAM = l'image
    ([img_mem]), adresses d'amorçage et de code exécutables ([xs_img2]).  [KernelBootRT.boot_RT] (forme
    introduction de [boot.s]) et [KLink.program_CodeAt]/[program_XAt] (le code d'amorçage est dans l'image,
    séparé du reste) donnent [system_from_reset] : [RT] depuis le reset vers des états dont le système vit
    indéfiniment. *)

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
Require compiler.SeparationLogic compiler.regs_initialized compiler.GoFlatToRiscv.
Require Import riscv.Platform.FE310ExtSpec.
Require Import riscv.Platform.Run riscv.Utility.FreeMonad riscv.Platform.MinimalMMIO riscv.Spec.Primitives.
Require Import riscv.Platform.MetricMaterializeRiscvProgram riscv.Platform.MaterializeRiscvProgram.
Require Import coqutil.Map.OfListWord coqutil.Word.LittleEndianList coqutil.Lift1Prop coqutil.Datatypes.PropSet.
Require Import KImageLayout KImageStat KChain8 KImageBoot KLayout KExist KImageMem KImageEx.
Require Import KImageWords KImageHex KImageHex2 KSafeImg KFinal.
Require Import processor.KernelMT processor.KernelBootRT.

Open Scope Z_scope.
Local Open Scope list_scope.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).
Local Notation at_ l a := (sepclause_of_map (map.of_list_word_at a l)).

(** Comme dans [KImageHex2] : sans cela, un [exact] qui compare des termes de l'image déplie la carte de 32 768
    entrées et ne termine pas (les calculs [vm_compute] ci-dessous n'en sont pas affectés). *)
Local Opaque img_mem instrs_kernel finfo_kernel req_stack_size_kernel.

(** ** Le code d'amorçage est dans l'image *)

Lemma boot_valid : forall i, In i boot_prog -> verify i RV32IM.
Proof. valid_list. Qed.

Lemma no_inv_boot : forall i, In i boot_prog -> GoFlatToRiscv.not_InvalidInstruction i.
Proof.
  intros i Hi. unfold boot_prog, boot_head in Hi. cbn [In app] in Hi.
  repeat (destruct Hi as [<-|Hi]; [exact I|]). contradiction Hi.
Qed.

(** Les 88 premiers octets de l'image sont [boot_prog] encodé (calcul) ; les routines PMP suivent à 0x60 (C4c) ; le bloc final [boot_stub] est à 0xD8. *)
Lemma slice_boot : slice 0 0x60 = prog_bytes boot_prog ++ slice 0x58 0x60.
Proof. apply bytes_eqb_eq. vm_compute. reflexivity. Qed.

Lemma boot_piece : iff1 (at_ (slice 0 0x60) (Wd 0))
  (sep (compiler.SeparationLogic.program RV32IM (Wd 0) boot_prog) (at_ (slice 0x58 0x60) (Wd 0x58))).
Proof.
  rewrite slice_boot.
  etransitivity; [apply (split_at (Wd 0) _ _ 88); [vm_compute; reflexivity | vm_compute; discriminate]|].
  rewrite Wd_add. change (Wd (0 + 88)) with (Wd 0x58).
  apply Proper_sep_iff1; [|reflexivity].
  apply program_of_bytes; [vm_compute; reflexivity | exact boot_valid | vm_compute; reflexivity].
Qed.

(** Sortir le programme d'amorçage de [R_img] (dont il est le premier morceau). *)
Lemma sep_boot_out (A Rest : mem32 -> Prop) :
  iff1 (sep A (sep (at_ (slice 0 0x60) (Wd 0)) Rest))
       (sep (compiler.SeparationLogic.program RV32IM (Wd 0) boot_prog) (sep A (sep (at_ (slice 0x58 0x60) (Wd 0x58)) Rest))).
Proof. rewrite boot_piece. cancel. Qed.

Lemma img_CodeAt : CodeAt img_mem (Wd 0) boot_prog.
Proof.
  pose proof img_mem_boot as H. unfold R_img in H.
  apply (proj1 (sep_boot_out Fk_img _ img_mem)) in H.
  eapply (program_CodeAt (Hw := eq_refl)); [exact no_inv_boot | exact H].
Qed.

(** Le bloc final de l'amorce ([boot_stub], 4 instructions à 0xD8, après les routines PMP). *)
Lemma boot_stub_valid : forall i, In i boot_stub -> verify i RV32IM.
Proof. valid_list. Qed.

Lemma no_inv_stub : forall i, In i boot_stub -> GoFlatToRiscv.not_InvalidInstruction i.
Proof.
  intros i Hi. unfold boot_stub, boot_stub1, boot_stub2 in Hi. cbn [In app] in Hi.
  repeat (destruct Hi as [<-|Hi]; [exact I|]). contradiction Hi.
Qed.

Lemma slice_stub : slice 0xD8 0x100 = prog_bytes boot_stub ++ slice 0xE8 0x100.
Proof. apply bytes_eqb_eq. vm_compute. reflexivity. Qed.

Lemma stub_piece : iff1 (at_ (slice 0xD8 0x100) (Wd 0xD8))
  (sep (compiler.SeparationLogic.program RV32IM (Wd 0xD8) boot_stub) (at_ (slice 0xE8 0x100) (Wd 0xE8))).
Proof.
  rewrite slice_stub.
  etransitivity; [apply (split_at (Wd 0xD8) _ _ 16); [vm_compute; reflexivity | vm_compute; discriminate]|].
  rewrite Wd_add. change (Wd (0xD8 + 16)) with (Wd 0xE8).
  apply Proper_sep_iff1; [|reflexivity].
  apply program_of_bytes; [vm_compute; reflexivity | exact boot_stub_valid | vm_compute; reflexivity].
Qed.

Lemma sep_stub_out (A B Rest : mem32 -> Prop) :
  iff1 (sep A (sep B (sep (at_ (slice 0xD8 0x100) (Wd 0xD8)) Rest)))
       (sep (compiler.SeparationLogic.program RV32IM (Wd 0xD8) boot_stub) (sep A (sep B (sep (at_ (slice 0xE8 0x100) (Wd 0xE8)) Rest)))).
Proof. rewrite stub_piece. cancel. Qed.

Lemma img_CodeAt_stub : CodeAt img_mem (Wd 0xD8) boot_stub.
Proof.
  pose proof img_mem_boot as H. unfold R_img in H.
  apply (proj1 (sep_stub_out Fk_img _ _ img_mem)) in H.
  eapply (program_CodeAt (Hw := eq_refl)); [exact no_inv_stub | exact H].
Qed.

(** ** Les adresses exécutables, code d'amorçage compris *)

Definition xs_img2 : list word := rangeW 0 88 ++ xs_img.

Lemma xs_img2_lt x : In x xs_img2 -> Zmod.unsigned x < 65536.
Proof.
  unfold xs_img2. rewrite in_app_iff. intros [H|H].
  - pose proof (In_rangeW_rev 0 88 x ltac:(lia) ltac:(lia) ltac:(lia) H). lia.
  - exact (xs_img_lt x H).
Qed.

Lemma E_boot : Ex (Ur 0 88) (compiler.SeparationLogic.program RV32IM (Wd 0) boot_prog).
Proof.
  pose proof (ex_prog_at 0 boot_prog boot_valid ltac:(reflexivity) ltac:(lia) ltac:(vm_compute; reflexivity)) as E.
  eapply Ex_mono; [|exact E]. intros x Hx. unfold Ur in *. change (length boot_prog) with 22%nat in Hx. lia.
Qed.

Lemma img_XAt : XAt xs_img2 (Wd 0) 22.
Proof.
  change 22%nat with (length boot_prog).
  apply program_XAt. intros x Hx.
  destruct E_boot as (Hd & m & Hm). destruct (Hx m Hm) as (v & Hv).
  unfold xs_img2. apply in_app_iff. left. apply In_rangeW.
  apply (Hd m Hm x). rewrite Hv. discriminate.
Qed.

Lemma E_boot_stub : Ex (Ur 216 232) (compiler.SeparationLogic.program RV32IM (Wd 0xD8) boot_stub).
Proof.
  pose proof (ex_prog_at 216 boot_stub boot_stub_valid ltac:(reflexivity) ltac:(lia) ltac:(vm_compute; reflexivity)) as E.
  eapply Ex_mono; [|exact E]. intros x Hx. unfold Ur in *. change (length boot_stub) with 4%nat in Hx. lia.
Qed.

Lemma img_XAt_stub : XAt xs_img2 (Wd 0xD8) 4.
Proof.
  change 4%nat with (length boot_stub).
  apply program_XAt. intros x Hx.
  destruct E_boot_stub as (Hd & m & Hm). destruct (Hx m Hm) as (v & Hv).
  unfold xs_img2. apply in_app_iff. right. unfold xs_img. apply in_app_iff. left. apply In_rangeW.
  pose proof (Hd m Hm x ltac:(rewrite Hv; discriminate)) as Hx'. unfold Ur in *. lia.
Qed.

(** La machine de reset, avec [xs_img2]. *)
Definition mach_img2 (regs : @Interface.map.rep Z word KCompile.localsL32) : RiscvMachine.RiscvMachine :=
  RiscvMachine.mkRiscvMachine regs (Wd 0) (Wd 4) img_mem xs_img2 [] (Some []).

Theorem dynboot_hex2 (regs : @Interface.map.rep Z word KCompile.localsL32) :
  compiler.regs_initialized.regs_initialized regs ->
  DynBoot imgP (Wd 0) ctxs_img qs_img R_img (mach_img2 regs) /\ UHi (RiscvMachine.getMem (mach_img2 regs)).
Proof.
  intros Hregs. split.
  - cbv beta iota zeta delta [DynBoot imgP].
    refine (conj ctxs_img_length (conj eq_refl (conj _ (conj _ (conj _ (conj _ (conj _ (conj Hregs _)))))))).
    + vm_compute. lia.
    + intros uf Hu. destruct Hu as [ E | [ E | [] ] ]; rewrite <- E; reflexivity.
    + exact ctxs_img_shi.
    + exact img_mem_boot.
    + intros x Hx.
      destruct E_pcode as (Hd2 & mp & Hp).
      destruct (Hx mp Hp) as (v & Hv).
      unfold PropSet.of_list, xs_img2. apply in_app_iff. right.
      apply Scode2_In. apply (Hd2 mp Hp x). rewrite Hv. discriminate.
    + unfold mach_img2. cbn [RiscvMachine.getMem RiscvMachine.getXAddrs]. split.
      * intros k Hk. transitivity (@None byte).
        -- apply get_none_of_not. intros Hn. exact (notMMIO k (img_dom k Hn) Hk).
        -- symmetry. apply map.get_empty.
      * intros k. destruct (Z_lt_dec (Zmod.unsigned k) 65536) as [Hlt|Hge].
        -- right. exact (notMMIO k Hlt).
        -- left. intro Hk. exact (Hge (xs_img2_lt k Hk)).
  - exact img_UHi.
Qed.

Theorem system_runs_hex2 (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  forall s0, StRet (boot_regs regs h) img_mem xs_img2 nil (hboot h) s0 ->
  forall n, Live imgP n s0.
Proof.
  intros Hok Hregs s0 Hs0 n. destruct (dynboot_hex2 regs Hregs) as (DB & Hhi).
  exact (system_runs (mach_img2 regs) h (Wd 0) ctxs_img qs_img R_img eq_refl eq_refl Hok DB Hhi s0 Hs0 n).
Qed.

(** ** Depuis l'état de reset

    [St (Wd 0) regs img_mem xs_img2 nil h] : pc 0, mode M, CSR [h] valides, registres [regs], RAM = l'image, journal vide.
    [RT s P] : toute exécution depuis [s] atteint un état qui satisfait [P] ; ici [P] = « le système exécute
    autant de phases complètes qu'on veut ». *)
Theorem system_from_reset (h : HW) (regs : @Interface.map.rep Z word KCompile.localsL32) :
  @hw_okM 32 h -> compiler.regs_initialized.regs_initialized regs ->
  RTs (St (Wd 0) regs img_mem xs_img2 nil h) (fun s0 => forall n, Live imgP n s0).
Proof.
  intros Hok Hregs.
  apply (boot_RT (Hw := eq_refl) (Wd 0) (Wd 0xD8) regs img_mem xs_img2 nil h _ img_CodeAt img_XAt img_CodeAt_stub img_XAt_stub ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  intros s0 Hs0. apply RT_done. exact (system_runs_hex2 h regs Hok Hregs s0 Hs0).
Qed.
