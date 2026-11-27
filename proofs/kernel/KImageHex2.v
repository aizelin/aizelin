(** * J8 / A2 (fin), suite de [KImageHex] : assemblage de [Fk_img * R_img] sur l'image réelle, état d'amorçage.

    [img_mem_boot] : la mémoire réelle [img_mem] satisfait [Fk_img * R_img] ; [dynboot_hex] : la machine de reset
    [mach_img regs] satisfait [DynBoot imgP …] et [UHi] ; [Hled_img] : le port de sortie est un périphérique de la
    plateforme (ancienne hypothèse [Hled] de [KFinal.system_runs]). *)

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
Require Import coqutil.Map.OfListWord coqutil.Word.LittleEndianList coqutil.Lift1Prop.
Require Import KImageLayout KImageStat KChain8 KImageBoot KLayout KExist KImageMem KImageEx.
Require Import KImageWords KImageHex.
Require Import processor.KernelPmpProc processor.KernelPmpSnip.

Open Scope Z_scope.
Local Open Scope list_scope.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).
Local Notation bytes_at l a := (map.of_list_word_at a l).
Local Notation at_ l a := (sepclause_of_map (map.of_list_word_at a l)).

(** Sans cela, l'unification déplie [instrs_kernel] (le compilateur) et [slice] (toute l'image) pour comparer des
    segments distincts. *)
Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.
Local Opaque slice prog_bytes words_bytes img_bytes entry_prog exit_prog_a0 tramp_prog prod_prog cons_prog idle_prog msg_bytes snip_prog
  ctxs_img args_img.

(** ** Chaque morceau de [Fk_img'] est son segment *)

(** Conditions de [program_of_bytes], choisies par la forme syntaxique du but : un [exact instrs_kernel_valid]
    tenté sur le mauvais but ferait unifier [instrs_kernel] avec un autre programme, donc déplier le compilateur. *)
Ltac prog_side2 :=
  lazymatch goal with
  | |- forall i, In i instrs_kernel -> _ => exact instrs_kernel_valid
  | |- forall i, In i (entry_prog _) -> _ => exact entry_valid
  | |- forall i, In i (tramp_prog _) -> _ => exact tramp_valid
  | |- forall i, In i exit_prog_a0 -> _ => exact exit_valid
  | |- forall i, In i prod_prog -> _ => exact prod_valid
  | |- forall i, In i cons_prog -> _ => exact cons_valid
  | |- forall i, In i (snip_prog cfgP0) -> _ => exact snip_valid0
  | |- forall i, In i (snip_prog cfgP1) -> _ => exact snip_valid1
  | |- forall i, In i (snip_prog cfgP2) -> _ => exact snip_valid2
  | |- forall i, In i idle_prog -> _ => exact idle_valid
  | |- _ = _ => vm_compute; reflexivity
  | |- _ < _ => vm_compute; reflexivity
  | |- _ <= _ => vm_compute; discriminate
  end.

Lemma pc_snip0 : iff1 (at_ (prog_bytes (snip_prog cfgP0)) (Wd 0x60))
  (compiler.SeparationLogic.program RV32IM (Wd 0x60) (snip_prog cfgP0)).
Proof. apply program_of_bytes; prog_side2. Qed.
Lemma pc_snip1 : iff1 (at_ (prog_bytes (snip_prog cfgP1)) (Wd 0x9C))
  (compiler.SeparationLogic.program RV32IM (Wd 0x9C) (snip_prog cfgP1)).
Proof. apply program_of_bytes; prog_side2. Qed.
Lemma pc_snip2 : iff1 (at_ (prog_bytes (snip_prog cfgP2)) (Wd 0x7C0))
  (compiler.SeparationLogic.program RV32IM (Wd 0x7C0) (snip_prog cfgP2)).
Proof. apply program_of_bytes; prog_side2. Qed.
Lemma pc_idle : iff1 (at_ (prog_bytes idle_prog) (Wd 0x1C00))
  (compiler.SeparationLogic.program RV32IM (Wd 0x1C00) idle_prog).
Proof. apply program_of_bytes; prog_side2. Qed.
Lemma pc_entry : iff1 (at_ (prog_bytes (entry_prog 172)) (Wd 0x100))
  (compiler.SeparationLogic.program RV32IM (Wd 0x100) (entry_prog 172)).
Proof. apply program_of_bytes; prog_side2. Qed.
Lemma pc_exit : iff1 (at_ (prog_bytes exit_prog_a0) (Wd 0x1A8))
  (compiler.SeparationLogic.program RV32IM (Wd 0x1A8) exit_prog_a0).
Proof. apply program_of_bytes; prog_side2. Qed.
Lemma pc_tramp : iff1 (at_ (prog_bytes (tramp_prog 860)) (Wd 0x250))
  (compiler.SeparationLogic.program RV32IM (Wd 0x250) (tramp_prog 860)).
Proof. apply program_of_bytes; prog_side2. Qed.
Lemma pc_kernel : iff1 (at_ (prog_bytes instrs_kernel) (Wd 0x280))
  (compiler.SeparationLogic.program RV32IM (Wd 0x280) instrs_kernel).
Proof. apply program_of_bytes; prog_side2. Qed.
Lemma pc_prod : iff1 (at_ (prog_bytes prod_prog) (Wd 0x2000))
  (compiler.SeparationLogic.program RV32IM (Wd 0x2000) prod_prog).
Proof. apply program_of_bytes; prog_side2. Qed.
Lemma pc_cons : iff1 (at_ (prog_bytes cons_prog) (Wd 0x3000))
  (compiler.SeparationLogic.program RV32IM (Wd 0x3000) cons_prog).
Proof. apply program_of_bytes; prog_side2. Qed.
Lemma pc_ctxs : iff1 (at_ (words_bytes ctxs_img) (Wd 0x840)) (array Scalars.scalar32 (bits.of_Z 32 4) (Wd 0x840) ctxs_img).
Proof. apply scalars_of_words. vm_compute. reflexivity. Qed.
Lemma pc_doms : iff1 (at_ (words_bytes [Wd 0; Wd 1; Wd 2]) (Wd 0xA40)) (array Scalars.scalar32 (bits.of_Z 32 4) (Wd 0xA40) [Wd 0; Wd 1; Wd 2]).
Proof. apply scalars_of_words. vm_compute. reflexivity. Qed.
Lemma pc_srcs : iff1 (at_ (words_bytes [Wd 0; Wd 1]) (Wd 0xA50)) (array Scalars.scalar32 (bits.of_Z 32 4) (Wd 0xA50) [Wd 0; Wd 1]).
Proof. apply scalars_of_words. vm_compute. reflexivity. Qed.
Lemma pc_dsts : iff1 (at_ (words_bytes [Wd 1; Wd 0]) (Wd 0xA60)) (array Scalars.scalar32 (bits.of_Z 32 4) (Wd 0xA60) [Wd 1; Wd 0]).
Proof. apply scalars_of_words. vm_compute. reflexivity. Qed.
Lemma pc_args : iff1 (at_ (words_bytes args_img) (Wd 0x1800)) (array Scalars.scalar32 (bits.of_Z 32 4) (Wd 0x1800) args_img).
Proof. apply scalars_of_words. vm_compute. reflexivity. Qed.
Lemma pc_msg : iff1 (at_ msg_bytes (Wd 0x20A0)) (compiler.LowerPipeline.ptsto_bytes (Wd 0x20A0) msg_bytes).
Proof. apply bytes_iff. vm_compute. discriminate. Qed.

Lemma pieces_ok : Forall2 (fun seg p => iff1 (bytes_at (snd seg) (Wd (fst seg))) p) img_segs pieces.
Proof.
  unfold img_segs, pieces.
  constructor; [reflexivity|].
  constructor; [exact pc_snip0|].
  constructor; [exact pc_snip1|].
  constructor; [reflexivity|].
  constructor; [exact pc_entry|].
  constructor; [exact pc_exit|].
  constructor; [reflexivity|].
  constructor; [exact pc_tramp|].
  constructor; [reflexivity|].
  constructor; [exact pc_kernel|].
  constructor; [reflexivity|].
  constructor; [exact pc_snip2|].
  constructor; [reflexivity|].
  constructor; [exact cur_of_bytes|].
  constructor; [reflexivity|].
  constructor; [exact pc_ctxs|].
  constructor; [reflexivity|].
  constructor; [exact qs_img_of_bytes|].
  constructor; [reflexivity|].
  constructor; [exact pc_doms|].
  constructor; [reflexivity|].
  constructor; [exact pc_srcs|].
  constructor; [reflexivity|].
  constructor; [exact pc_dsts|].
  constructor; [reflexivity|].
  constructor; [reflexivity|].
  constructor; [exact pc_args|].
  constructor; [reflexivity|].
  constructor; [exact pc_idle|].
  constructor; [reflexivity|].
  constructor; [exact pc_prod|].
  constructor; [reflexivity|].
  constructor; [exact pc_msg|].
  constructor; [reflexivity|].
  constructor; [exact pc_cons|].
  constructor; [reflexivity|].
  constructor.
Qed.

Lemma segs_iff : iff1 (segs_sep img_segs) (sep Fk_img' R_img).
Proof.
  etransitivity; [exact (segs_sep_as _ _ pieces_ok)|].
  cbv [plist pieces].
  unfold Fk_img', Aker_img', R_img, Bker, KArrs, RdataK, RexE, RexecKx, RexecK, RuserCode, RsnipK, imgR00.
  rewrite Ht, Hr, Hu1, Hu2, Hu3, Hs0, Hs1, Hs2.
  cancel.
Qed.

Theorem img_mem_boot : (sep Fk_img R_img) img_mem.
Proof.
  apply (Proper_sep_impl1 _ _ Fk_img'_Fk_img _ _ (impl1_refl (P := R_img))).
  apply (proj1 (segs_iff img_mem)).
  apply (proj1 (segs_split img_segs 0 ltac:(vm_compute; reflexivity) ltac:(lia) ltac:(vm_compute; discriminate) img_mem)).
  unfold img_mem. rewrite <- img_bytes_segs. reflexivity.
Qed.

(** ** La machine d'amorçage réelle *)

Lemma sub_Wd0 (x : word) : Zmod.sub x (Wd 0) = x.
Proof.
  apply Zmod.unsigned_inj. rewrite Zmod.unsigned_sub. unfold Wd.
  rewrite bits.unsigned_of_Z_small by (split; [lia | reflexivity]).
  rewrite Z.sub_0_r. apply Z.mod_small. apply bits.unsigned_range. lia.
Qed.

Lemma W32 : 0 < 32. Proof. lia. Qed.

Lemma img_dom : forall k, map.get img_mem k <> None -> Zmod.unsigned k < 32768.
Proof.
  intros k Hk. unfold img_mem in Hk.
  pose proof (proj1 (@map.get_of_list_word_at_domain 32 W32 _ _ KCompile.mem32_ok (Wd 0) img_bytes k) Hk) as H.
  rewrite img_bytes_length, sub_Wd0 in H. lia.
Qed.

Lemma img_RamMapped : RamMapped img_mem.
Proof.
  intros x Hx. unfold img_mem.
  apply (proj2 (@map.get_of_list_word_at_domain 32 W32 _ _ KCompile.mem32_ok (Wd 0) img_bytes x)).
  rewrite img_bytes_length, sub_Wd0. lia.
Qed.

Lemma img_UHi : UHi img_mem.
Proof.
  split; [exact img_RamMapped|].
  destruct (map.get img_mem (pcZ 0x1001200c)) eqn:E; [|reflexivity].
  exfalso. pose proof (img_dom (pcZ 0x1001200c) ltac:(rewrite E; discriminate)) as C.
  unfold pcZ in C. rewrite unsigned_ZToReg32 in C by lia. lia.
Qed.

(** Désormais [img_mem] ne doit plus être dépliée : une unification [map.empty =?= img_mem] (par exemple en
    cherchant où réécrire [map.get_empty]) calculerait la carte de 32 768 entrées et ne terminerait pas. *)
Local Opaque img_mem.

(** (sur une carte abstraite, pour ne jamais faire de [destruct] sur un terme de l'image) *)
Lemma get_none_of_not (m : mem32) (k : word) : (map.get m k <> None -> False) -> map.get m k = None.
Proof. intros H. destruct (map.get m k); [exfalso; apply H; discriminate | reflexivity]. Qed.

(** La machine de reset : registres quelconques (mais définis), pc 0, la RAM = l'image, les adresses de code exécutables. *)
Definition mach_img (regs : @Interface.map.rep Z word KCompile.localsL32) : RiscvMachine.RiscvMachine :=
  RiscvMachine.mkRiscvMachine regs (Wd 0) (Wd 4) img_mem xs_img [] (Some []).

Theorem dynboot_hex (regs : @Interface.map.rep Z word KCompile.localsL32) :
  compiler.regs_initialized.regs_initialized regs ->
  DynBoot imgP (Wd 0) ctxs_img qs_img R_img (mach_img regs) /\ UHi (RiscvMachine.getMem (mach_img regs)).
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
      apply Scode2_In. apply (Hd2 mp Hp x). rewrite Hv. discriminate.
    + unfold mach_img. cbn [RiscvMachine.getMem RiscvMachine.getXAddrs]. split.
      * (* ni [rewrite map.get_empty] ni [destruct (map.get img_mem k)] ici : l'un unifierait [map.empty =?= img_mem],
           l'autre abstrait un terme de l'image ; les deux déplient la carte de 32 768 entrées et ne terminent pas *)
        intros k Hk. transitivity (@None byte).
        -- apply get_none_of_not. intros Hn. exact (notMMIO k (img_dom k Hn) Hk).
        -- symmetry. apply map.get_empty.
      * intros k. destruct (Z_lt_dec (Zmod.unsigned k) 32768) as [Hlt|Hge].
        -- right. exact (notMMIO k Hlt).
        -- left. intro Hk. exact (Hge (xs_img_lt k Hk)).
  - exact img_UHi.
Qed.

(** ** Le port de sortie est un périphérique de la plateforme (ex-hypothèse [Hled]) *)
Lemma Hled_img : isMMIOAddr (pcZ 0x1001200c) /\ isMMIOAligned 4 (pcZ 0x1001200c).
Proof.
  split.
  - cbv [isMMIOAddr]. cbn [FE310CSemantics.isMMIOAddr]. unfold isOTP, isPRCI, isGPIO0, isUART0, isSPI1.
    right; right; left. vm_compute. repeat split; first [reflexivity | discriminate].
  - cbv [isMMIOAligned]. cbn [FE310CSemantics.isMMIOAligned]. vm_compute. repeat split; first [reflexivity | discriminate].
Qed.
