(** * N = 3 (étape 1 du projet 7) : les hypothèses de disposition [Stat] pour une image à trois processus, par calcul.

    Fichier à part : il réutilise [KImageStat] sans le modifier.  Disposition (voir [docs/n-processus-cadrage.md] §5) :
    noyau et routines PMP des processus 0 et 1 sous 0xD8 (inchangés), routine PMP du processus 2 à 0x7C0, bloc
    {cur, np = 3} 0x800, contextes 0x840 (3 × 144 octets, jusqu'à 0x9F0), files 0xA00, tables 0xA40/0xA50/0xA60,
    pile du noyau 0x1000–0x1800 (arguments à 0x1800), code du processus 2 à 0x1C00, code des processus 0 et 1 à 0x2000
    et 0x3000, piles 0x4000–0x6000 (processus 0), 0x6000–0x7000 (processus 2), 0x7000–0x8000 (processus 1), [lo] = 0x4000.

    Ce que ce fichier établit : [Stat imgP3] (donc [Stat2 imgP3]) avec [np = 3] et la disposition ci-dessus, et la
    séparation numérique des régions (mémoire du noyau, code, piles, régions PMP des trois processus).
    Ce qu'il ne couvre pas : [Pcode] / [RuserCode] / [RsnipK] ne décrivent encore que deux programmes et deux
    routines : le code du processus 2 (0x1C00) et sa routine (0x7C0) ne sont pas encore dans [Rexec]. *)

Require Import Coq.Lists.List.
Import ListNotations.
From Coq Require Import ZArith Lia.
Require Import coqutil.Map.Interface coqutil.Map.Properties.
Require Import coqutil.Word.Bitwidth coqutil.Word.Properties.
Require Import coqutil.Byte.
Require Import riscv.Utility.Utility riscv.Spec.Decode riscv.Utility.Encode.
Require Import bedrock2.Lift1Prop bedrock2.Map.Separation bedrock2.Map.SeparationLogic bedrock2.Array bedrock2.Scalars.
Require compiler.SeparationLogic compiler.LowerPipeline.
Require Import KSend KArr Kernel KCompile KLayout KEnd KChain KChain2 KChain4 KChain6 KChain7 KChain8 KImageLayout.
Require Import processor.KernelProgs processor.KernelEntry processor.KernelExit processor.KernelTramp processor.KernelUProd.

Open Scope Z_scope.

Existing Instance KCompile.mem32. Existing Instance KCompile.mem32_ok.
Existing Instance KCompile.localsL32. Existing Instance KCompile.localsL32_ok.
Existing Instance KCompile.RV32I_bitwidth.

Local Notation word := (bits 32).
Local Notation mem32 := (@Interface.map.rep word Init.Byte.byte KCompile.mem32).

Require Import KImageStat.

Open Scope Z_scope.

Definition imgP3 : Params :=
  mkParams (Wd 0x280) (Wd 0x1800) (Wd 0x1000) (Wd 0x800) (Wd 0x840) (Wd 0xA00) (Wd 0xA40) (Wd 0xA50) (Wd 0xA60)
    (N2W 2) (N2W 4) [Wd 0; Wd 1; Wd 2] [Wd 0; Wd 1] [Wd 1; Wd 0] 3%nat 2%nat 4%nat imgR00 (Wd 0x100) 172 864 0x4000.

Lemma disj_ok3 : forall p : nat, (p < 3)%nat ->
  Zmod.unsigned (ctx_of (Wd 2112) p) + 144 <= Zmod.unsigned (Wd 256) \/
  Zmod.unsigned (Wd 256) + 168 <= Zmod.unsigned (ctx_of (Wd 2112) p).
Proof.
  intros p Hp. destruct p as [|[|[|p]]]; [| | |lia]; right; numle.
Qed.

(** Les contextes des trois processus [0x840, 0x9F0) évitent l'empreinte du noyau, du code et des routines. *)
Lemma pcode_avoid_img3 : Avoid 2112 2544 (Pcode (Wd 640) (Wd 256) 172 864).
Proof.
  apply Pcode_avoid; try numle.
  - left. numle.
  - left. numle.
  - left. numle.
  - left. numle.
  - left. numle.
  - right. numle.
  - right. numle.
Qed.

Lemma stat_img3 (Hw : exists m, Pcode (Wd 640) (Wd 256) 172 864 m) : Stat imgP3.
Proof.
  cbv [Stat imgP3].
  repeat split.
  - lia.
  - exact req_stack_ok.
  - exact disj_ok3.
  - numle.
  - (* Hcodefar *)
    intros p Hp b Hb o Ho i Hi Heq.
    destruct Hw as [m0 Hm0].
    destruct (Hb m0 Hm0) as [v Hv].
    pose proof (pcode_avoid_img3 m0 Hm0 b ltac:(rewrite Hv; discriminate)) as Hav.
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

Lemma stat2_img3 (Hw : exists m, Pcode (Wd 640) (Wd 256) 172 864 m) : Stat2 imgP3.
Proof.
  refine (conj (stat_img3 Hw) (conj _ msgR00_img)). cbn. lia.
Qed.

Lemma img3_npn : pr_npn imgP3 = 3%nat. Proof. reflexivity. Qed.

(** Séparation numérique des régions (intervalles [a, b[) : mémoire du noyau et du système, code, piles. *)
Definition disjb (r s : Z * Z) : bool := (snd r <=? fst s) || (snd s <=? fst r).

Fixpoint all_disjb (l : list (Z * Z)) : bool :=
  match l with
  | [] => true
  | r :: l' => forallb (disjb r) l' && all_disjb l'
  end.

(** Mémoire du noyau et données : noyau et routines 0, 1 ; routine 2 ; bloc cur/np ; contextes ; files ; tables ;
    pile et arguments du noyau ; puis le code du processus 2, les codes des processus 0 et 1, les trois piles. *)
Definition layout3 : list (Z * Z) :=
  [ (0, 0x7C0); (0x7C0, 0x800); (0x800, 0x808); (0x840, 0x9F0); (0xA00, 0xA28); (0xA40, 0xA4C); (0xA50, 0xA58);
    (0xA60, 0xA68); (0x1000, 0x1820); (0x1C00, 0x1E00); (0x2000, 0x3000); (0x3000, 0x4000);
    (0x4000, 0x6000); (0x6000, 0x7000); (0x7000, 0x8000) ].

Lemma layout3_disjoint : all_disjb layout3 = true.
Proof. vm_compute. reflexivity. Qed.

(** Le noyau compilé tient sous 0x7C0 (routine du processus 2). *)
Lemma kernel_below_snip2 : 0x280 + 4 * Z.of_nat (length instrs_kernel) <= 0x7C0.
Proof. numle. Qed.

(** Régions PMP des trois processus (R-X, RW) : les régions inscriptibles sont au-dessus de [lo] = 0x4000,
    deux à deux disjointes, et disjointes des codes R-X de tous les processus. *)
Definition pmp3_rx : list (Z * Z) := [ (0x2000, 0x3000); (0x3000, 0x4000); (0x1C00, 0x1E00) ].
Definition pmp3_rw : list (Z * Z) := [ (0x4000, 0x6000); (0x7000, 0x10013000); (0x6000, 0x7000) ].

Lemma pmp3_ok :
  all_disjb pmp3_rx = true /\ all_disjb pmp3_rw = true /\ forallb (fun w => forallb (disjb w) pmp3_rx) pmp3_rw = true /\ forallb (fun w => 0x4000 <=? fst w) pmp3_rw = true.
Proof. vm_compute. repeat split. Qed.

(** Les trois piles sont à l'intérieur des régions RW de leur processus (sommets 0x6000, 0x7000, 0x8000). *)
Lemma stacks3_in_rw :
  (0x4000 <= 0x6000 /\ 0x6000 <= 0x6000) /\ (0x6000 <= 0x7000 /\ 0x7000 <= 0x7000) /\ (0x7000 <= 0x8000 /\ 0x8000 <= 0x10013000).
Proof. repeat split; lia. Qed.
