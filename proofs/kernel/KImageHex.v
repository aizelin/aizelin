(** * J8 / A2 (fin) : l'image réelle satisfait les hypothèses d'amorçage.

    [KImageEx.dynboot_img] ne montrait que la non-vacuité : il existe une mémoire qui satisfait [DynBoot]/[UHi].
    Ici on prend la mémoire réelle : [img_mem] est la RAM remplie avec les 8192 mots de [KImageWords.img_words],
    transcription des fichiers [program0..3.hex] produits par [scripts/mk-image.py] (contrôle : [scripts/hex-to-coq.py]).
    [KImageHex2] en déduit [DynBoot imgP (Wd 0) ctxs_img qs_img R_img (mach_img regs)] et [UHi img_mem].

    Méthode : l'image est découpée en segments contigus ([img_segs]) ; l'égalité [img_bytes = concat des segments]
    est un calcul ([vm_compute]) ; [segs_split] éclate le prédicat « la mémoire est ces octets » en une conjonction
    séparante, un segment par morceau ; chaque segment est ensuite converti en le prédicat attendu par [Fk]
    (programme encodé, tableau de mots, octets, file) ; le reste ([R_img] : amorce, trous, RAM utilisateur) est
    laissé sous forme d'octets. *)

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
Require Import KImageWords.
Require Import processor.KernelPmpProc processor.KernelPmpSnip.

Open Scope Z_scope.
(* [++] doit être la concaténation de listes, pas celle des chaînes (string_scope est ouvert par les imports) *)
Local Open Scope list_scope.
Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).
(** [bytes_at l a] : la mémoire est exactement les octets [l] à partir de [a] (notation [l $@ a] de bedrock2). *)
Local Notation bytes_at l a := (map.of_list_word_at a l).

(** ** Les octets de l'image et la mémoire réelle *)

Definition img_bytes : list byte := List.concat (List.map (fun w => le_split 4 w) img_words).

(** (énoncé dans Z : un littéral [nat] de cette taille fait déborder la pile du vérificateur) *)
Lemma img_bytes_length : Z.of_nat (length img_bytes) = 65536.
Proof. vm_compute. reflexivity. Qed.

(** La RAM remplie avec l'image, à partir de l'adresse 0. *)
Definition img_mem : mem32 := bytes_at img_bytes (Wd 0).

(** ** Segments *)

Definition prog_bytes (prog : list Instruction) : list byte :=
  List.concat (List.map (fun i => le_split 4 (encode i)) prog).
Definition words_bytes (ws : list word) : list byte :=
  List.concat (List.map (fun w => le_split 4 (Zmod.unsigned w)) ws).
(** Les octets [a, b) de l'image elle-même (pour les parties qui ne sont pas décrites par [Fk]). *)
Definition slice (a b : Z) : list byte := List.firstn (Z.to_nat (b - a)) (List.skipn (Z.to_nat a) img_bytes).

(** Le découpage, dans l'ordre des adresses, de 0 à 0x10000 : les morceaux de [Fk_img] et les trous. *)
Definition img_segs : list (Z * list byte) := [
  (0x000, slice 0 0x60);
  (0x60, prog_bytes (snip_prog cfgP0));
  (0x9C, prog_bytes (snip_prog cfgP1));
  (0xD8, slice 0xD8 0x100);
  (0x100, prog_bytes (entry_prog 172));
  (0x1A8, prog_bytes exit_prog_a0);
  (0x244, slice 0x244 0x250);
  (0x250, prog_bytes (tramp_prog 860));
  (0x278, slice 0x278 0x280);
  (0x280, prog_bytes instrs_kernel);
  (0x73C, slice 0x73C 0x7C0);
  (0x7C0, prog_bytes (snip_prog cfgP2));
  (0x7FC, slice 0x7FC 0x800);
  (0x800, words_bytes [Wd 0; N2W 3]);
  (0x808, slice 0x808 0x840);
  (0x840, words_bytes ctxs_img);
  (0x9F0, slice 0x9F0 0xA00);
  (0xA00, words_bytes (List.repeat (Wd 0) 10));
  (0xA28, slice 0xA28 0xA40);
  (0xA40, words_bytes [Wd 0; Wd 1; Wd 2]);
  (0xA4C, slice 0xA4C 0xA50);
  (0xA50, words_bytes [Wd 0; Wd 2]);
  (0xA58, slice 0xA58 0xA60);
  (0xA60, words_bytes [Wd 2; Wd 1]);
  (0xA68, slice 0xA68 0x1000);
  (0x1000, slice 0x1000 0x1800);
  (0x1800, words_bytes args_img);
  (0x1820, slice 0x1820 0x1C00);
  (0x1C00, prog_bytes idle_prog);
  (0x1C28, slice 0x1C28 0x2000);
  (0x2000, prog_bytes prod_prog);
  (0x209C, slice 0x209C 0x20A0);
  (0x20A0, msg_bytes);
  (0x20B5, slice 0x20B5 0x3000);
  (0x3000, prog_bytes cons_prog);
  (0x307C, slice 0x307C 0x10000) ].

(** Égalité booléenne de deux listes d'octets, récursive terminale : [vm_compute] ne produit alors qu'un
    booléen (une liste normalisée de 32 768 octets ferait déborder la pile à la lecture du résultat). *)
Fixpoint bytes_eqb (l1 l2 : list byte) : bool :=
  match l1, l2 with
  | [], [] => true
  | b1 :: t1, b2 :: t2 => if Z.eqb (byte.unsigned b1) (byte.unsigned b2) then bytes_eqb t1 t2 else false
  | _, _ => false
  end.

Lemma bytes_eqb_eq : forall l1 l2, bytes_eqb l1 l2 = true -> l1 = l2.
Proof.
  induction l1 as [|b1 t1 IH]; intros [|b2 t2] H; cbn [bytes_eqb] in H; try discriminate; [reflexivity|].
  destruct (Z.eqb (byte.unsigned b1) (byte.unsigned b2)) eqn:E; [|discriminate].
  apply Z.eqb_eq in E. apply byte.unsigned_inj in E. subst b2. f_equal. exact (IH _ H).
Qed.

(** Le fait central, par calcul : l'image est exactement la concaténation de ces segments. *)
Lemma img_bytes_segs : img_bytes = List.concat (List.map snd img_segs).
Proof. apply bytes_eqb_eq. vm_compute. reflexivity. Qed.

(** ** Éclatement d'un bloc d'octets en segments séparés *)

Fixpoint segs_sep (l : list (Z * list byte)) : mem32 -> Prop :=
  match l with
  | [] => emp True
  | (a, s) :: l' => sep (bytes_at s (Wd a)) (segs_sep l')
  end.

Fixpoint segs_ok (a : Z) (l : list (Z * list byte)) : bool :=
  match l with
  | [] => true
  | (b, s) :: l' => Z.eqb a b && segs_ok (a + Z.of_nat (length s)) l'
  end.

Fixpoint segs_len (l : list (Z * list byte)) : Z :=
  match l with
  | [] => 0
  | (_, s) :: l' => Z.of_nat (length s) + segs_len l'
  end.

Lemma concat_len l : Z.of_nat (length (List.concat (List.map snd l))) = segs_len l.
Proof.
  induction l as [| [b s] l IH]; cbn [List.map List.concat snd segs_len]; [reflexivity|].
  rewrite length_app, Nat2Z.inj_add, IH. reflexivity.
Qed.

Lemma Wd_add a n : Zmod.add (Wd a) (bits.of_Z 32 n) = Wd (a + n).
Proof. unfold Wd. symmetry. apply Zmod.of_Z_add. Qed.

Lemma nil_at (a : word) : iff1 (bytes_at (@nil byte) a) (emp True).
Proof. rewrite map.of_list_word_nil. cbv [emp iff1 sepclause_of_map]. intuition auto. Qed.

(** Un bloc d'octets [xs ++ ys] à l'adresse [a] = [xs] à [a] et [ys] à [a + |xs|]. *)
Lemma split_at (a : word) (xs ys : list byte) n :
  Z.of_nat (length xs) = n -> Z.of_nat (length xs) + Z.of_nat (length ys) <= 4294967296 ->
  iff1 (bytes_at (xs ++ ys) a) (sep (bytes_at xs a) (bytes_at ys (Zmod.add a (bits.of_Z 32 n)))).
Proof.
  intros Hn Ht. apply (sep_eq_of_list_word_at_app a xs ys n Hn). change (2 ^ 32) with 4294967296. exact Ht.
Qed.

Lemma segs_split : forall l a, segs_ok a l = true -> 0 <= a -> a + segs_len l <= 4294967296 ->
  iff1 (bytes_at (List.concat (List.map snd l)) (Wd a)) (segs_sep l).
Proof.
  induction l as [| [b s] l IH]; intros a Hok Ha Hlen; cbn [List.map List.concat snd segs_sep segs_ok segs_len] in *.
  - apply nil_at.
  - apply andb_prop in Hok. destruct Hok as (Hab & Hok). apply Z.eqb_eq in Hab. subst b.
    pose proof (concat_len l) as Hc.
    etransitivity.
    { apply (split_at (Wd a) s _ (Z.of_nat (length s)) eq_refl). rewrite Hc. lia. }
    rewrite Wd_add. apply Proper_sep_iff1; [reflexivity|].
    apply IH; [exact Hok | lia | lia].
Qed.

(** ** Chaque segment est le prédicat attendu *)

Lemma words_bytes_cons w ws : words_bytes (w :: ws) = le_split 4 (Zmod.unsigned w) ++ words_bytes ws.
Proof. reflexivity. Qed.

Lemma words_bytes_app l1 l2 : words_bytes (l1 ++ l2) = words_bytes l1 ++ words_bytes l2.
Proof. unfold words_bytes. rewrite map_app, concat_app. reflexivity. Qed.

Lemma words_bytes_length ws : Z.of_nat (length (words_bytes ws)) = 4 * Z.of_nat (length ws).
Proof.
  induction ws as [|w ws IH]; [reflexivity|].
  rewrite words_bytes_cons, length_app, length_le_split. cbn [length]. lia.
Qed.

Lemma prog_bytes_cons i prog : prog_bytes (i :: prog) = le_split 4 (encode i) ++ prog_bytes prog.
Proof. reflexivity. Qed.

Lemma prog_bytes_length prog : Z.of_nat (length (prog_bytes prog)) = 4 * Z.of_nat (length prog).
Proof.
  induction prog as [|i prog IH]; [reflexivity|].
  rewrite prog_bytes_cons, length_app, length_le_split. cbn [length]. lia.
Qed.

(** Un mot de 32 bits. *)
Lemma scalar32_bytes (a w : word) : iff1 (bytes_at (le_split 4 (Zmod.unsigned w)) a) (Scalars.scalar32 a w).
Proof. reflexivity. Qed.

(** [0 <= unsigned a < 2^32], dont [lia] a besoin.  (Énoncé par [assert] : un [change (2 ^ 32)] changerait aussi
    le module implicite de [Zmod.unsigned], et [lia] ne reconnaîtrait plus le même atome.) *)
Ltac urange a :=
  let Hr := fresh "Hr" in
  assert (Hr : 0 <= Zmod.unsigned a < 4294967296) by exact (bits.unsigned_range a ltac:(lia)).

(** Un tableau de mots. *)
Lemma scalars_of_words : forall ws (a : word), Zmod.unsigned a + 4 * Z.of_nat (length ws) < 4294967296 ->
  iff1 (bytes_at (words_bytes ws) a) (array Scalars.scalar32 (bits.of_Z 32 4) a ws).
Proof.
  induction ws as [|w ws IH]; intros a Hb; urange a.
  - cbn [array]. apply nil_at.
  - rewrite words_bytes_cons. cbn [array]. cbn [length] in Hb. rewrite Nat2Z.inj_succ in Hb.
    pose proof (words_bytes_length ws) as Hl.
    etransitivity.
    { apply (split_at a (le_split 4 (Zmod.unsigned w)) (words_bytes ws) 4).
      - rewrite length_le_split. reflexivity.
      - rewrite length_le_split. lia. }
    apply Proper_sep_iff1; [exact (scalar32_bytes a w)|].
    apply IH. rewrite (unsigned_add_small a 4) by lia. lia.
Qed.

(** Un programme encodé. *)
Lemma program_of_bytes : forall prog (a : word), Zmod.unsigned a mod 4 = 0 ->
  (forall i, In i prog -> verify i RV32IM) -> Zmod.unsigned a + 4 * Z.of_nat (length prog) < 4294967296 ->
  iff1 (bytes_at (prog_bytes prog) a) (compiler.SeparationLogic.program RV32IM a prog).
Proof.
  induction prog as [|i prog IH]; intros a Hal Hv Hb; urange a.
  - cbn [compiler.SeparationLogic.program array]. apply nil_at.
  - rewrite prog_bytes_cons. unfold compiler.SeparationLogic.program. cbn [array].
    cbn [length] in Hb. rewrite Nat2Z.inj_succ in Hb.
    pose proof (prog_bytes_length prog) as Hl.
    etransitivity.
    { apply (split_at a _ _ 4); [rewrite length_le_split; reflexivity | rewrite length_le_split; lia]. }
    apply Proper_sep_iff1.
    + unfold compiler.SeparationLogic.ptsto_instr. intros m. split.
      * intros H. apply (proj2 (sep_emp_r _ _ _)). split; [|exact Hal].
        apply (proj2 (sep_emp_r _ _ _)). split; [exact H | left; exact (Hv i (or_introl eq_refl))].
      * intros H. apply (proj1 (sep_emp_r _ _ _)) in H. destruct H as (H & _).
        apply (proj1 (sep_emp_r _ _ _)) in H. exact (proj1 H).
    + apply IH.
      * rewrite (unsigned_add_small a 4) by lia. replace (Zmod.unsigned a + 4) with (Zmod.unsigned a + 1 * 4) by lia.
        rewrite Z_mod_plus_full. exact Hal.
      * intros j Hj. exact (Hv j (or_intror Hj)).
      * rewrite (unsigned_add_small a 4) by lia. lia.
Qed.

(** Des octets quelconques. *)
Lemma bytes_iff (a : word) (l : list byte) : Z.of_nat (length l) <= 4294967296 ->
  iff1 (bytes_at l a) (compiler.LowerPipeline.ptsto_bytes a l).
Proof.
  intros H. unfold compiler.LowerPipeline.ptsto_bytes. symmetry.
  refine (array1_iff_eq_of_list_word_at a l _). change (2 ^ 32) with 4294967296. exact H.
Qed.

(** La pile du noyau : n'importe quels octets de la bonne longueur. *)
Lemma mem_available_of_bytes (lo hi : word) (l : list byte) :
  Z.of_nat (length l) = Zmod.unsigned (Zmod.sub hi lo) -> Z.of_nat (length l) <= 4294967296 ->
  impl1 (bytes_at l lo) (compiler.LowerPipeline.mem_available lo hi).
Proof.
  intros Hl Hb m Hm. unfold compiler.LowerPipeline.mem_available. exists l.
  apply (proj2 (sep_emp_l _ _ _)). split; [exact Hl|]. apply (bytes_iff lo l Hb). exact Hm.
Qed.

(** Une file vide de capacité 4 : cinq mots nuls. *)
Lemma queue_img_of_bytes (a : word) : Zmod.unsigned a + 20 < 4294967296 ->
  iff1 (bytes_at (words_bytes (List.repeat (Wd 0) 5)) a) (q_el a ([], List.repeat (Wd 0) 4)).
Proof.
  intros Hb. urange a. unfold q_el, queue. cbn [fst snd length].
  change (List.repeat (Wd 0) 5) with (Wd 0 :: List.repeat (Wd 0) 4). rewrite words_bytes_cons.
  etransitivity.
  { apply (split_at a _ _ 4);
      [rewrite length_le_split; reflexivity | rewrite length_le_split, words_bytes_length, repeat_length; lia]. }
  apply Proper_sep_iff1; [exact (scalar32_bytes a (Wd 0))|].
  cbn [array]. etransitivity; [| symmetry; apply sep_emp_True_l].
  change (4 + 4 * Z.of_nat 0) with 4.
  apply scalars_of_words. rewrite (unsigned_add_small a 4) by lia. rewrite repeat_length. lia.
Qed.

Lemma qs_img_of_bytes : iff1 (bytes_at (words_bytes (List.repeat (Wd 0) 10)) (Wd 0xA00))
  (array q_el (bits.of_Z 32 (4 * (Z.of_nat 4 + 1))) (Wd 0xA00) qs_img).
Proof.
  unfold qs_img. cbn [array].
  change (List.repeat (Wd 0) 10) with (List.repeat (Wd 0) 5 ++ List.repeat (Wd 0) 5).
  rewrite words_bytes_app.
  etransitivity.
  { apply (split_at (Wd 0xA00) _ _ 20);
      [rewrite words_bytes_length; reflexivity | rewrite !words_bytes_length, !repeat_length; lia]. }
  apply Proper_sep_iff1; [apply queue_img_of_bytes; vm_compute; reflexivity|].
  etransitivity; [| symmetry; apply sep_emp_True_r].
  change (4 * (Z.of_nat 4 + 1)) with 20.
  apply queue_img_of_bytes. vm_compute. reflexivity.
Qed.

(** Le processus courant et le nombre de processus. *)
Lemma cur_of_bytes : iff1 (bytes_at (words_bytes [Wd 0; N2W 3]) (Wd 0x800))
  (sep (Scalars.scalar32 (Wd 0x800) (Wd 0)) (Scalars.scalar32 (Zmod.add (Wd 0x800) (bits.of_Z 32 4)) (N2W 3))).
Proof.
  etransitivity; [apply scalars_of_words; vm_compute; reflexivity|].
  cbn [array]. apply Proper_sep_iff1; [reflexivity|]. apply sep_emp_True_r.
Qed.

(** ** Assemblage *)

(** Ce que [Fk_img] ne décrit pas : l'amorce et les trous sous 0x4000, la RAM utilisateur au-dessus. *)
Definition R_img : mem32 -> Prop :=
  sep (bytes_at (slice 0 0x60) (Wd 0))
  (sep (bytes_at (slice 0xD8 0x100) (Wd 0xD8))
  (sep (bytes_at (slice 0x244 0x250) (Wd 0x244))
  (sep (bytes_at (slice 0x278 0x280) (Wd 0x278))
  (sep (bytes_at (slice 0x73C 0x7C0) (Wd 0x73C))
  (sep (bytes_at (slice 0x7FC 0x800) (Wd 0x7FC))
  (sep (bytes_at (slice 0x808 0x840) (Wd 0x808))
  (sep (bytes_at (slice 0x9F0 0xA00) (Wd 0x9F0))
  (sep (bytes_at (slice 0xA28 0xA40) (Wd 0xA28))
  (sep (bytes_at (slice 0xA4C 0xA50) (Wd 0xA4C))
  (sep (bytes_at (slice 0xA58 0xA60) (Wd 0xA58))
  (sep (bytes_at (slice 0xA68 0x1000) (Wd 0xA68))
  (sep (bytes_at (slice 0x1820 0x1C00) (Wd 0x1820))
  (sep (bytes_at (slice 0x1C28 0x2000) (Wd 0x1C28))
  (sep (bytes_at (slice 0x209C 0x20A0) (Wd 0x209C))
  (sep (bytes_at (slice 0x20B5 0x3000) (Wd 0x20B5))
       (bytes_at (slice 0x307C 0x10000) (Wd 0x307C))))))))))))))))).

(** [Fk_img] où la pile du noyau est donnée par ses octets (au lieu de « n'importe quels octets »). *)
Definition Aker_img' : mem32 -> Prop :=
  (compiler.SeparationLogic.program RV32IM (Wd 0x280) instrs_kernel *
   bytes_at (slice 0x1000 0x1800) (Wd 0x1000) *
   RdataK (Wd 0x1800) args_img imgR00 *
   RexE (Wd 0x100) 172 860)%sep.
Definition Fk_img' : mem32 -> Prop :=
  sep Aker_img' (Bker (Wd 0x800) (Wd 0x840) (Wd 0xA00) (Wd 0xA40) (Wd 0xA50) (Wd 0xA60) (Wd 0) ctxs_img qs_img
                      [Wd 0; Wd 1; Wd 2] [Wd 0; Wd 2] [Wd 2; Wd 1] 3%nat 4%nat).

Lemma Fk_img'_Fk_img : impl1 Fk_img' Fk_img.
Proof.
  unfold Fk_img', Fk_img, Fk, Aker_img', Aker.
  apply Proper_sep_impl1; [|reflexivity].
  apply Proper_sep_impl1; [|reflexivity].
  apply Proper_sep_impl1; [|reflexivity].
  apply Proper_sep_impl1; [reflexivity|].
  apply mem_available_of_bytes; [vm_compute; reflexivity | vm_compute; discriminate].
Qed.

Ltac prog_side := first [ exact instrs_kernel_valid | exact entry_valid | exact tramp_valid | exact exit_valid
                        | exact snip_valid0 | exact snip_valid1 | exact snip_valid2 | exact idle_valid
                        | exact prod_valid | exact cons_valid
                        | vm_compute; reflexivity | vm_compute; discriminate ].

(** Sans cela, la recherche du motif à réécrire déplie [instrs_kernel] (le compilateur) et [slice] (toute l'image)
    pour comparer des segments distincts : la réécriture ne termine pas. *)
Local Opaque instrs_kernel finfo_kernel req_stack_size_kernel.
Local Opaque slice prog_bytes words_bytes img_bytes entry_prog exit_prog_a0 tramp_prog prod_prog cons_prog idle_prog msg_bytes snip_prog
  ctxs_img args_img.

(** Les segments, convertis en les prédicats de [Fk_img'] (même ordre que [img_segs]).  On évite la réécriture
    setoïde dans 29 [sep] imbriqués (recherche d'instances [Proper] prohibitive) : la correspondance segment par
    segment est un [Forall2], et [segs_sep_as] la transporte structurellement. *)
(** (dans une liste, la coercion [sepclause_of_map] n'est pas insérée d'elle-même : on l'écrit) *)
Local Notation at_ l a := (sepclause_of_map (map.of_list_word_at a l)).
Definition pieces : list (mem32 -> Prop) := [
  at_ (slice 0 0x60) (Wd 0);
  compiler.SeparationLogic.program RV32IM (Wd 0x60) (snip_prog cfgP0);
  compiler.SeparationLogic.program RV32IM (Wd 0x9C) (snip_prog cfgP1);
  at_ (slice 0xD8 0x100) (Wd 0xD8);
  compiler.SeparationLogic.program RV32IM (Wd 0x100) (entry_prog 172);
  compiler.SeparationLogic.program RV32IM (Wd 0x1A8) exit_prog_a0;
  at_ (slice 0x244 0x250) (Wd 0x244);
  compiler.SeparationLogic.program RV32IM (Wd 0x250) (tramp_prog 860);
  at_ (slice 0x278 0x280) (Wd 0x278);
  compiler.SeparationLogic.program RV32IM (Wd 0x280) instrs_kernel;
  at_ (slice 0x73C 0x7C0) (Wd 0x73C);
  compiler.SeparationLogic.program RV32IM (Wd 0x7C0) (snip_prog cfgP2);
  at_ (slice 0x7FC 0x800) (Wd 0x7FC);
  sep (Scalars.scalar32 (Wd 0x800) (Wd 0)) (Scalars.scalar32 (Zmod.add (Wd 0x800) (bits.of_Z 32 4)) (N2W 3));
  at_ (slice 0x808 0x840) (Wd 0x808);
  array Scalars.scalar32 (bits.of_Z 32 4) (Wd 0x840) ctxs_img;
  at_ (slice 0x9F0 0xA00) (Wd 0x9F0);
  array q_el (bits.of_Z 32 (4 * (Z.of_nat 4 + 1))) (Wd 0xA00) qs_img;
  at_ (slice 0xA28 0xA40) (Wd 0xA28);
  array Scalars.scalar32 (bits.of_Z 32 4) (Wd 0xA40) [Wd 0; Wd 1; Wd 2];
  at_ (slice 0xA4C 0xA50) (Wd 0xA4C);
  array Scalars.scalar32 (bits.of_Z 32 4) (Wd 0xA50) [Wd 0; Wd 2];
  at_ (slice 0xA58 0xA60) (Wd 0xA58);
  array Scalars.scalar32 (bits.of_Z 32 4) (Wd 0xA60) [Wd 2; Wd 1];
  at_ (slice 0xA68 0x1000) (Wd 0xA68);
  at_ (slice 0x1000 0x1800) (Wd 0x1000);
  array Scalars.scalar32 (bits.of_Z 32 4) (Wd 0x1800) args_img;
  at_ (slice 0x1820 0x1C00) (Wd 0x1820);
  compiler.SeparationLogic.program RV32IM (Wd 0x1C00) idle_prog;
  at_ (slice 0x1C28 0x2000) (Wd 0x1C28);
  compiler.SeparationLogic.program RV32IM (Wd 0x2000) prod_prog;
  at_ (slice 0x209C 0x20A0) (Wd 0x209C);
  compiler.LowerPipeline.ptsto_bytes (Wd 0x20A0) msg_bytes;
  at_ (slice 0x20B5 0x3000) (Wd 0x20B5);
  compiler.SeparationLogic.program RV32IM (Wd 0x3000) cons_prog;
  at_ (slice 0x307C 0x10000) (Wd 0x307C) ].

Fixpoint plist (ps : list (mem32 -> Prop)) : mem32 -> Prop :=
  match ps with
  | [] => emp True
  | [p] => p
  | p :: ps' => sep p (plist ps')
  end.

Lemma segs_sep_as : forall l ps,
  Forall2 (fun seg p => iff1 (bytes_at (snd seg) (Wd (fst seg))) p) l ps -> iff1 (segs_sep l) (plist ps).
Proof.
  induction l as [| [a s] l IH]; intros ps H; inversion H as [| x y l' ps' Hxy Hl' Ex Ey]; subst; cbn [segs_sep].
  - reflexivity.
  - cbn [fst snd] in Hxy. destruct ps' as [|p2 ps''].
    + inversion Hl'; subst. cbn [plist segs_sep]. etransitivity; [apply sep_emp_True_r | exact Hxy].
    + change (plist (y :: p2 :: ps'')) with (sep y (plist (p2 :: ps''))).
      apply Proper_sep_iff1; [exact Hxy | apply IH; exact Hl'].
Qed.

