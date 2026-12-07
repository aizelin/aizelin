(** * A5 (iii) : la mémoire initiale du processeur Kami est l'image réelle.

    Le processeur Kami est paramétré par le contenu initial de sa mémoire, un [Vec] (arbre binaire indexé par les bits
    de l'adresse, bit de poids faible d'abord).  [vec_of_fun n f] range [f i] à l'adresse [i] ; [evalVec_vec_of_fun] :
    l'évaluation de Kami restitue bien [f (adresse)].  [img_vec] : les 32 768 octets de [img_bytes] (transcription
    des fichiers [program0..3.hex]) ; [riscvMemInit_img] : la mémoire riscv-coq que [KamiRiscv] associe à ce
    contenu ([riscvMemInit], celle de la machine de reset [KamiPrivEnd.s_reset]) est exactement [img_mem], la RAM
    de [KFinalC.system_from_reset_C].  Aucun calcul sur la liste des octets n'est fait (seulement sa longueur). *)

Require Import Coq.ZArith.ZArith Coq.micromega.Lia Coq.Lists.List.
Import ListNotations.
Require Import coqutil.Map.Interface coqutil.Map.Properties coqutil.Map.OfListWord.
Require Import coqutil.Datatypes.HList coqutil.Byte.
Require Import riscv.Utility.Utility.
Require Import Kami.Syntax Kami.Semantics.
Require Kami.Lib.Word.
Require Import processor.KamiRiscv.
Require Import KCompile KImageStat KImageHex KImageHex2.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.

Local Notation word := (bits 32).

(** ** Un [Vec] de Kami à partir d'une fonction *)
Fixpoint vec_of_fun {A : Type} (n : nat) (f : nat -> A) : Vec A n :=
  match n with
  | O => Vec0 (f O)
  | S n' => VecNext (vec_of_fun n' (fun i => f (2 * i)%nat)) (vec_of_fun n' (fun i => f (2 * i + 1)%nat))
  end.

Lemma mapVec_vec_of_fun {A B : Type} (g : A -> B) : forall n (f : nat -> A),
  mapVec g (vec_of_fun n f) = vec_of_fun n (fun i => g (f i)).
Proof.
  induction n as [|n IH]; intros f; cbn [vec_of_fun mapVec]; [reflexivity|].
  rewrite !IH. reflexivity.
Qed.

Lemma evalVec_vec_of_fun {A : Type} : forall n (f : nat -> A) (w : Kami.Lib.Word.word n),
  evalVec (vec_of_fun n f) w = f (Z.to_nat (Zmod.unsigned w)).
Proof.
  induction n as [|n IH]; intros f w.
  - cbn [vec_of_fun evalVec]. f_equal.
    pose proof (bits.unsigned_range w ltac:(lia)) as R.
    assert (Hb : Zmod.unsigned w < 1) by (eapply Z.lt_le_trans; [apply R | cbn; lia]). lia.
  - cbn [vec_of_fun evalVec].
    pose proof (bits.unsigned_range w ltac:(lia)) as R.
    rewrite Kami.Lib.Word.whd_eqn.
    destruct (Z.odd (Zmod.unsigned w)) eqn:Ho; rewrite IH, Kami.Lib.Word.unsigned_wtl; f_equal;
      rewrite Zodd_mod in Ho; apply Z.eqb_eq in Ho || apply Z.eqb_neq in Ho;
      Z.div_mod_to_equations; lia.
Qed.

(** ** Le contenu initial de la mémoire de Kami : les octets de l'image *)
Definition img_byte (i : nat) : byte := nth i img_bytes Byte.x00.

Definition img_vec : Vec (ConstT (Bit MemTypes.BitsPerByte)) 15 :=
  vec_of_fun 15 (fun i => ConstBit (Zmod.of_Z _ (byte.unsigned (img_byte i)))).

Lemma eval_img_vec (w : Kami.Lib.Word.word 15) :
  evalConstT (kamiMemInit 15 img_vec) w = Zmod.of_Z _ (byte.unsigned (img_byte (Z.to_nat (Zmod.unsigned w)))).
Proof.
  cbv [kamiMemInit img_vec]. cbn [evalConstT].
  rewrite mapVec_vec_of_fun, evalVec_vec_of_fun. reflexivity.
Qed.

Lemma img_byte_nth (i : nat) : Z.of_nat i < 32768 -> nth_error img_bytes i = Some (img_byte i).
Proof.
  intros Hi. unfold img_byte. apply nth_error_nth'.
  pose proof img_bytes_length. lia.
Qed.

Lemma img_byte_none (i : nat) : 32768 <= Z.of_nat i -> nth_error img_bytes i = None.
Proof. intros Hi. apply nth_error_None. pose proof img_bytes_length. lia. Qed.

(** La RAM de l'image, adresse par adresse. *)
Lemma get_img_mem (k : word) :
  map.get img_mem k = if Zmod.unsigned k <? 32768 then Some (img_byte (Z.to_nat (Zmod.unsigned k))) else None.
Proof.
  unfold img_mem. rewrite (@map.get_of_list_word_at 32 W32 _ _ KCompile.mem32_ok (Wd 0) img_bytes k), sub_Wd0.
  pose proof (bits.unsigned_range k ltac:(lia)) as R.
  destruct (Zmod.unsigned k <? 32768) eqn:E.
  - apply Z.ltb_lt in E. apply img_byte_nth. lia.
  - apply Z.ltb_ge in E. apply img_byte_none. lia.
Qed.

Lemma NoDup_map_on {A B : Type} (f : A -> B) (l : list A) :
  (forall x y, In x l -> In y l -> f x = f y -> x = y) -> NoDup l -> NoDup (map f l).
Proof.
  intros Hi Hn. induction Hn as [|x l Hx Hn IH]; cbn [map]; constructor.
  - intros Hin. apply in_map_iff in Hin as (y & Hy & Hyl).
    assert (x = y) by (apply Hi; [left; reflexivity | right; exact Hyl | symmetry; exact Hy]). subst. contradiction.
  - apply IH. intros a b Ha Hb. apply Hi; right; assumption.
Qed.

Lemma byte_roundtrip (b : byte) :
  byte.of_Z (Zmod.unsigned (Zmod.of_Z (2 ^ Z.of_nat MemTypes.BitsPerByte) (byte.unsigned b))) = b.
Proof.
  pose proof (byte.unsigned_range b) as R.
  rewrite Zmod.unsigned_of_Z, Z.mod_small by (cbn; lia). apply byte.of_Z_unsigned.
Qed.

Lemma unsigned_natToWord15 (z : Z) :
  0 <= z < 32768 -> Zmod.unsigned (Kami.Lib.Word.natToWord (Z.to_nat 15) (Z.to_nat z)) = z.
Proof.
  intros Hz. cbv [Kami.Lib.Word.natToWord]. rewrite Zmod.unsigned_of_Z, Z2Nat.id by lia.
  apply Z.mod_small. change (2 ^ Z.of_nat (Z.to_nat 15)) with 32768. lia.
Qed.

(** La mémoire riscv-coq associée à [img_vec], adresse par adresse. *)
Lemma get_riscvMemInit_img (k : word) :
  map.get (riscvMemInit 15 img_vec) k =
    if Zmod.unsigned k <? 32768 then Some (img_byte (Z.to_nat (Zmod.unsigned k))) else None.
Proof.
  pose proof (bits.unsigned_range k ltac:(lia)) as R.
  destruct (Zmod.unsigned k <? 32768) eqn:E.
  2: { refine (riscvMemInit_get_None 14 16 ltac:(lia) ltac:(lia) ltac:(cbv; discriminate) img_vec KCompile.mem32_ok k _). exact E. }
  apply Z.ltb_lt in E.
  assert (HN : Z.of_nat (2 ^ Z.to_nat 15) = 32768) by (vm_compute; reflexivity).
  cbv [riscvMemInit].
  erewrite map.get_of_list_In_NoDup; [reflexivity | | ].
  - rewrite map_map. cbn [fst].
    apply NoDup_map_on; [| apply seq_NoDup].
    intros x y Hx Hy Hxy. apply in_seq in Hx, Hy.
    assert (Hx2 : Z.of_nat x < 32768) by (rewrite <- HN; apply Nat2Z.inj_lt; lia).
    assert (Hy2 : Z.of_nat y < 32768) by (rewrite <- HN; apply Nat2Z.inj_lt; lia).
    assert (H232 : 2 ^ Z.of_nat (Z.to_nat width) = 4294967296) by reflexivity.
    apply (f_equal Zmod.unsigned) in Hxy. rewrite !Zmod.unsigned_of_Z in Hxy.
    rewrite !Z.mod_small in Hxy by (rewrite H232; lia). lia.
  - apply in_map_iff. exists (Z.to_nat (Zmod.unsigned k)). split.
    + f_equal.
      * apply Zmod.unsigned_inj. rewrite Zmod.unsigned_of_Z. rewrite Z2Nat.id by lia.
        rewrite Z.mod_small by (change (2 ^ Z.of_nat (Z.to_nat width)) with 4294967296; lia). reflexivity.
      * rewrite eval_img_vec. f_equal.

        refine (eq_trans (byte_roundtrip _) _).
        apply (f_equal (fun u => img_byte (Z.to_nat u))).
        exact (unsigned_natToWord15 (Zmod.unsigned k) ltac:(lia)).
    + apply in_seq. split; [lia|]. apply Nat2Z.inj_lt. rewrite Nat2Z.inj_add, HN, Z2Nat.id by lia. lia.
Qed.

Theorem riscvMemInit_img : riscvMemInit 15 img_vec = img_mem.
Proof.
  apply map.map_ext. intros k. rewrite get_riscvMemInit_img, get_img_mem. reflexivity.
Qed.
