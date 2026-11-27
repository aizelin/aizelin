(** * J8, N = 3 : les hypothèses de disposition [Stat] pour l'image réelle de [scripts/mk-image.py], par calcul.

    Adresses : entrée 0x100, sortie 0x1A8, tremplin 0x240, noyau compilé 0x280, routines PMP 0x60, 0x9C et 0x7C0 (processus
    0, 1 et 2), bloc {cur, np = 3} 0x800, contextes 0x840 (3 × 144 octets), files 0xA00, tables 0xA40/0xA50/0xA60, pile du
    noyau 0x1000–0x1800 (arguments à 0x1800), code du processus 2 à 0x1C00 (boucle [yield], sans pile), code des programmes
    0x2000 et 0x3000, rodata du producteur 0x20a0, [lo] = 0x4000. *)

Require Import Coq.Lists.List.
Import ListNotations.
From Coq Require Import ZArith Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Utility.Encode.
Require Import bedrock2.Lift1Prop bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require compiler.SeparationLogic compiler.LowerPipeline.
Require Import KSend KArr Kernel KTrapIrq KCompile KLayout KEnd KChain KChain2 KChain4 KChain6 KChain7 KChain8 KImageLayout.
Require Import processor.KernelProgs processor.KernelEntry processor.KernelExit processor.KernelTramp processor.KernelUProd.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

Definition Wd (n : Z) : word := bits.of_Z 32 n.

Definition msg_bytes : list byte :=
  List.map byte.of_Z [72; 101; 108; 108; 111; 32; 102; 114; 111; 109; 32; 67; 111; 109; 112; 67; 101; 114; 116; 10; 0].

Definition imgR00 : mem32 -> Prop := compiler.LowerPipeline.ptsto_bytes (Wd 0x20a0) msg_bytes.

Definition imgP : Params :=
  mkParams (Wd 0x280) (Wd 0x1800) (Wd 0x1000) (Wd 0x800) (Wd 0x840) (Wd 0xA00) (Wd 0xA40) (Wd 0xA50) (Wd 0xA60)
    (N2W 2) (N2W 4) [Wd 0; Wd 1; Wd 2] [Wd 0; Wd 1] [Wd 1; Wd 0] 3%nat 2%nat 4%nat imgR00 (Wd 0x100) 172 860 0x4000.

Lemma unsigned_Wd n : 0 <= n < 2 ^ 32 -> Zmod.unsigned (Wd n) = n.
Proof. intros H. exact (Zmod.unsigned_of_Z_small n H). Qed.

Ltac numle := apply Z.leb_le; vm_compute; reflexivity.
Ltac numlt := apply Z.ltb_lt; vm_compute; reflexivity.

Lemma req_stack_ok : req_stack_size_kernel <= Zmod.unsigned (Wd 6144 - Wd 4096) / SeparationLogic.bytes_per_word.
Proof. numle. Qed.

Lemma disj_ok : forall p : nat, (p < 3)%nat ->
  Zmod.unsigned (ctx_of (Wd 2112) p) + 144 <= Zmod.unsigned (Wd 256) \/
  Zmod.unsigned (Wd 256) + 168 <= Zmod.unsigned (ctx_of (Wd 2112) p).
Proof.
  intros p Hp. destruct p as [|[|[|p]]]; [| | |lia].
  - right. numle.
  - right. numle.
  - right. numle.
Qed.

Lemma pcode_avoid_img : Avoid 2112 2544 (Pcode (Wd 640) (Wd 256) 172 860).
Proof.
  apply Pcode_avoid; try numle.
  - left. numle.
  - left. numle.
  - left. numle.
  - left. numle.
  - left. numle.
  - right. numle.
  - right. numle.
  - right. numle.
Qed.

Lemma pcode_below_img : Below 16384 (Pcode (Wd 640) (Wd 256) 172 860).
Proof. apply Pcode_below; try numle. Qed.

Lemma below_R00_img : Below 16384 imgR00.
Proof.
  unfold imgR00. eapply Below_of_Rg'; [apply Dom_ptsto_bytes| |  | ].
  - lia.
  - numle.
  - numle.
Qed.

Lemma stat_img (Hw : exists m, Pcode (Wd 640) (Wd 256) 172 860 m) : Stat imgP.
Proof.
  cbv [Stat imgP].
  repeat split.
  - lia.
  - exact req_stack_ok.
  - exact disj_ok.
  - numle.
  - (* Hcodefar *)
    intros p Hp b Hb o Ho i Hi Heq.
    destruct Hw as [m0 Hm0].
    destruct (Hb m0 Hm0) as [v Hv].
    pose proof (pcode_avoid_img m0 Hm0 b ltac:(rewrite Hv; discriminate)) as Hav.
    destruct Ho as [Ho1 Ho2].
    assert (Hcu : Zmod.unsigned (ctx_of (Wd 2112) p) = 2112 + 144 * Z.of_nat p).
    { destruct p as [|[|[|p]]]; [| | |lia]; vm_compute; reflexivity. }
    assert (Hp2 : (Z.of_nat p <= 2)%Z) by lia.
    assert (Hu : Zmod.unsigned b = 2112 + 144 * Z.of_nat p + o + Z.of_nat i).
    { pose proof (f_equal Zmod.unsigned Heq) as E.
      rewrite Zmod.unsigned_add, Zmod.unsigned_of_Z in E.
      rewrite (KernelEntry.unsigned_slot (Hw := eq_refl) _ o) in E.
      - rewrite Hcu in E.
        rewrite (Z.mod_small (Z.of_nat i)) in E by (change (2 ^ 32) with 4294967296; lia).
        rewrite (Z.mod_small (2112 + 144 * Z.of_nat p + o + Z.of_nat i)) in E by (change (2 ^ 32) with 4294967296; lia).
        exact E.
      - lia.
      - rewrite Hcu. change (2 ^ 32) with 4294967296. lia. }
    assert (Ho3 : o <= 140) by (Z.div_mod_to_equations; lia).
    destruct Hav as [Hav|Hav]; lia.
  - numle.
  - (* Hklt *)
    intros curp ctxs qs Hl1 Hl2 Hinv x Hx.
    eapply Kset_below; [| exact pcode_below_img | exact Hw | exact Hx].
    eapply Fk_below; [numle|reflexivity|exact below_R00_img|exact Hinv|numlt|..].
    all: first [numle | (rewrite ?Hl1, ?Hl2; numle)].
Qed.

(** Les octets d'un tableau d'octets sont lisibles à leurs adresses. *)
Lemma get_ptsto_bytes : forall (l : list byte) (a : word) (m : mem32),
  compiler.LowerPipeline.ptsto_bytes a l m ->
  forall k, (0 <= k < Z.of_nat (length l)) ->
    map.get m (Zmod.add a (Zmod.of_Z (2 ^ 32) k)) = Some (nth (Z.to_nat k) l (byte.of_Z 0)).
Proof.
  unfold compiler.LowerPipeline.ptsto_bytes.
  induction l as [|b l IH]; intros a m Hm k Hk; cbn [length] in Hk; [lia|].
  cbn [array] in Hm. destruct Hm as (m1 & m2 & (Hmm & Hd) & H1 & H2).
  rewrite Hmm, map.get_putmany_dec.
  destruct (Z.eq_dec k 0) as [->|Hk0].
  - assert (E: map.get m2 (Zmod.add a (Zmod.of_Z (2 ^ 32) 0)) = None).
    { destruct (map.get m2 (Zmod.add a (Zmod.of_Z (2 ^ 32) 0))) as [v|] eqn:E2; [|reflexivity].
      exfalso. unfold ptsto in H1. subst m1.
      assert (Ea : Zmod.add a (Zmod.of_Z (2 ^ 32) 0) = a) by ring.
      rewrite Ea in E2. refine (Hd a b v _ E2). apply map.get_put_same. }
    rewrite E. unfold ptsto in H1. subst m1.
    assert (Ea : Zmod.add a (Zmod.of_Z (2 ^ 32) 0) = a) by ring.
    rewrite Ea. rewrite map.get_put_same. reflexivity.
  - pose proof (IH (Zmod.add a (bits.of_Z 32 1)) m2 H2 (k - 1) ltac:(lia)) as H.
    assert (Ea : Zmod.add (Zmod.add a (bits.of_Z 32 1)) (Zmod.of_Z (2 ^ 32) (k - 1)) = Zmod.add a (Zmod.of_Z (2 ^ 32) k)).
    { replace k with (1 + (k - 1)) at 2 by lia. rewrite Zmod.of_Z_add. ring. }
    rewrite Ea in H. rewrite H.
    replace (Z.to_nat k) with (S (Z.to_nat (k - 1))) by lia. reflexivity.
Qed.

Lemma msgR00_img : forall m, imgR00 m -> MsgR00 m.
Proof.
  intros m Hm. unfold MsgR00.
  assert (Ha : forall k, 0 <= k <= 20 -> map.get m (pcZ (0x20a0 + k)) = Some (nth (Z.to_nat k) msg_bytes (byte.of_Z 0))).
  { intros k Hk. unfold pcZ.
    assert (E : (ZToReg (0x20a0 + k) : word) = Zmod.add (Wd 0x20a0) (Zmod.of_Z (2 ^ 32) k)).
    { exact (Zmod.of_Z_add 0x20a0 k). }
    rewrite E. apply (get_ptsto_bytes msg_bytes (Wd 0x20a0) m Hm k). cbv [msg_bytes]. cbn [length map]. lia. }
  intros k Hk. refine (eq_trans (Ha k Hk) _). f_equal.
  assert (E : k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7 \/ k = 8 \/ k = 9 \/ k = 10 \/
             k = 11 \/ k = 12 \/ k = 13 \/ k = 14 \/ k = 15 \/ k = 16 \/ k = 17 \/ k = 18 \/ k = 19 \/ k = 20) by lia.
  repeat (destruct E as [-> | E]; [vm_compute; reflexivity|]). subst k. vm_compute. reflexivity.
Qed.

Lemma stat2_img (Hw : exists m, Pcode (Wd 640) (Wd 256) 172 860 m) : Stat2 imgP.
Proof.
  refine (conj (stat_img Hw) (conj _ msgR00_img)). cbn. lia.
Qed.


Lemma img_npn : pr_npn imgP = 3%nat. Proof. reflexivity. Qed.

(** Séparation numérique des régions (intervalles [a, b[) : mémoire du noyau et du système, code, piles. *)
Definition disjb (r s : Z * Z) : bool := (snd r <=? fst s) || (snd s <=? fst r).

Fixpoint all_disjb (l : list (Z * Z)) : bool :=
  match l with
  | [] => true
  | r :: l' => forallb (disjb r) l' && all_disjb l'
  end.

(** Mémoire du noyau et données : noyau et routines 0 et 1 ; routine 2 ; bloc cur/np ; contextes ; files ; tables ; pile et
    arguments du noyau ; puis le code du processus 2, les codes des processus 0 et 1, les piles des processus 0 et 1. *)
Definition layout3 : list (Z * Z) :=
  [ (0, 0x7C0); (0x7C0, 0x800); (0x800, 0x808); (0x840, 0x9F0); (0xA00, 0xA28); (0xA40, 0xA4C); (0xA50, 0xA58);
    (0xA60, 0xA68); (0x1000, 0x1820); (0x1C00, 0x1E00); (0x2000, 0x3000); (0x3000, 0x4000);
    (0x4000, 0x6000); (0x6000, 0x8000) ].

Lemma layout3_disjoint : all_disjb layout3 = true.
Proof. vm_compute. reflexivity. Qed.

(** Le noyau compilé tient sous 0x7C0 (routine du processus 2). *)
Lemma kernel_below_snip2 : 0x280 + 4 * Z.of_nat (length instrs_kernel) <= 0x7C0.
Proof. numle. Qed.

(** Régions PMP des trois processus : les régions inscriptibles (producteur, consommateur ; le processus 2 n'en a pas) sont
    au-dessus de [lo] = 0x4000, disjointes entre elles et des codes R-X de tous les processus. *)
Definition pmp3_rx : list (Z * Z) := [ (0x2000, 0x3000); (0x3000, 0x4000); (0x1C00, 0x1E00) ].
Definition pmp3_rw : list (Z * Z) := [ (0x4000, 0x6000); (0x6000, 0x10013000) ].

Lemma pmp3_ok :
  all_disjb pmp3_rx = true /\ all_disjb pmp3_rw = true /\ forallb (fun w => forallb (disjb w) pmp3_rx) pmp3_rw = true /\
  forallb (fun w => 0x4000 <=? fst w) pmp3_rw = true.
Proof. vm_compute. repeat split. Qed.
