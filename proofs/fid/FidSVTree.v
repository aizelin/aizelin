(** T3, étape 3 (§5.10), palier 2 : arbre SV du fragment scalaire, sa sémantique de vecteurs de bits (FidSV.v) et la
    traduction depuis [SExp] ; préservation de [den].  [Mul]/[Div]/[Rem] ne sont pas traduits (l'imprimeur en fait des
    entrées libres). *)

From Coq Require Import String List ZArith Arith Lia.
Require Import Kami.Lib.Word Kami.Syntax Kami.Semantics.
Require Import Kami.Lib.Struct Kami.Lib.VectorFacts Kami.Lib.ilist.
Require Import fid.FidSym fid.FidSound fid.FidSV fid.FidSVK fid.FidSVV fid.FidSVU fid.FidSVUp fid.FidSVA.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.

Inductive sv : Type :=
| VVar (x: string) (w: nat)
| VLit (w: nat) (z: Z)
| VNotB (a: sv) | VAndB (a b: sv) | VOrB (a b: sv)
| VInv (w: nat) (a: sv) | VNeg (w: nat) (a: sv)
| VAdd (w: nat) (a b: sv) | VSub (w: nat) (a b: sv)
| VAnd (a b: sv) | VOr (a b: sv) | VXor (a b: sv)
| VSll (w: nat) (a b: sv) | VSrl (a b: sv) | VSra (w: nat) (a b: sv)
| VConcat (w2: nat) (a b: sv) | VSlice (w lo: nat) (a: sv)
| VZext (w: nat) (a: sv) | VSext (w1 w2: nat) (a: sv)
| VIndex (w: nat) (a x: sv)
| VUpdV (w: nat) (y z x: sv)
| VIndexC (w sz: nat) (y z: sv)
| VUpdC (w sz: nat) (y z x: sv)
| VMux (c a b: sv) | VEq (a b: sv) | VLt (a b: sv) | VSlt (w: nat) (a b: sv)
| VMul (w: nat) (a b: sv) | VUdiv (w: nat) (a b: sv) | VUmod (a b: sv)
| VSquot (w: nat) (a b: sv) | VSrem (w: nat) (a b: sv).

Fixpoint evs (env: string -> Z) (e: sv) : Z :=
  match e with
  | VVar x _ => env x
  | VLit _ z => z
  | VNotB a => sv_notb (evs env a)
  | VAndB a b => sv_andb (evs env a) (evs env b)
  | VOrB a b => sv_orb (evs env a) (evs env b)
  | VInv w a => sv_inv w (evs env a)
  | VNeg w a => sv_neg w (evs env a)
  | VAdd w a b => sv_add w (evs env a) (evs env b)
  | VSub w a b => sv_sub w (evs env a) (evs env b)
  | VAnd a b => sv_and (evs env a) (evs env b)
  | VOr a b => sv_or (evs env a) (evs env b)
  | VXor a b => sv_xor (evs env a) (evs env b)
  | VSll w a b => sv_sll w (evs env a) (evs env b)
  | VSrl a b => sv_srl (evs env a) (evs env b)
  | VSra w a b => sv_sra w (evs env a) (evs env b)
  | VConcat w2 a b => sv_concat w2 (evs env a) (evs env b)
  | VSlice w lo a => sv_slice w lo (evs env a)
  | VZext w a => sv_zext w (evs env a)
  | VSext w1 w2 a => sv_sext w1 w2 (evs env a)
  | VIndex w a x => sv_index w (evs env a) (evs env x)
  | VUpdV w y z x => sv_updv w (evs env y) (evs env z) (evs env x)
  | VIndexC w sz y z => sv_index w (evs env y) (Z.min (evs env z) (Z.of_nat sz))
  | VUpdC w sz y z x => sv_updv w (evs env y) (Z.min (evs env z) (Z.of_nat sz)) (evs env x)
  | VMux c a b => if Z.eqb (evs env c) 0 then evs env b else evs env a
  | VEq a b => Z.b2z (Z.eqb (evs env a) (evs env b))
  | VLt a b => Z.b2z (sv_lt (evs env a) (evs env b))
  | VSlt w a b => Z.b2z (sv_slt w (evs env a) (evs env b))
  | VMul w a b => sv_mul w (evs env a) (evs env b)
  | VUdiv w a b => sv_udiv w (evs env a) (evs env b)
  | VUmod a b => sv_umod (evs env a) (evs env b)
  | VSquot w a b => sv_squot w (evs env a) (evs env b)
  | VSrem w a b => sv_srem w (evs env a) (evs env b)
  end.

Fixpoint sv_pack (w: nat) (l: list sv) : sv :=
  match l with
  | nil => VLit 0 0
  | x :: r => VConcat w (sv_pack w r) x
  end.

Lemma evs_pack env w l :
  evs env (sv_pack w l) = packN w (length l) (fun j => evs env (nth j l (VLit 0 0))).
Proof.
  induction l as [|x r IH]; cbn [sv_pack evs length packN].
  - reflexivity.
  - rewrite IH. unfold sv_concat, pw2. cbn [nth]. ring.
Qed.

Fixpoint tosv_g (mf: bool) (kd: option (string -> option Kind)) {k} (e: SExp k) {struct e} : option sv :=
  match e with
  | SVar k0 x =>
    match kd with
    | None => Some (VVar x (kw k0))
    | Some f => match f x with
                | Some k1 => match decKind k0 k1 with left _ => Some (VVar x (kw k0)) | right _ => None end
                | None => None end
    end
  | @SConst k0 c => Some (VLit (kw k0) (encK k0 (evalConstT c)))
  | SUniBool _ a => option_map VNotB (tosv_g mf kd a)
  | SBinBool o a b =>
    match tosv_g mf kd a, tosv_g mf kd b with
    | Some x, Some y => Some (match o with AndB => VAndB x y | OrB => VOrB x y end)
    | _, _ => None end
  | SUniBit o a =>
    match tosv_g mf kd a with
    | None => None
    | Some x => Some (match o with
                      | Inv n => VInv n x
                      | Neg n => VNeg n x
                      | ConstExtract m1 m2 m3 => VSlice m2 m1 x
                      | Trunc m1 m2 => VSlice m1 0 x
                      | TruncLsb m1 m2 => VSlice m2 m1 x
                      | ZeroExtendTrunc m1 m2 => VZext m2 x
                      | SignExtendTrunc m1 m2 => if Nat.leb m2 m1 then VSlice m2 0 x else VSext m1 m2 x
                      end) end
  | SBinBit o a b =>
    match tosv_g mf kd a, tosv_g mf kd b with
    | Some x, Some y =>
      match o with
      | Add n => Some (VAdd n x y)
      | Sub n => Some (VSub n x y)
      | Mul n _ => if mf then Some (VMul n x y) else None
      | Div n sg => if mf then Some (if sg then VSquot n x y else VUdiv n x y) else None
      | Rem n sg => if mf then Some (if sg then VSrem n x y else VUmod x y) else None
      | Band _ => Some (VAnd x y)
      | Bor _ => Some (VOr x y)
      | Bxor _ => Some (VXor x y)
      | Sll n _ => Some (VSll n x y)
      | Srl _ _ => Some (VSrl x y)
      | Sra n _ => Some (VSra n x y)
      | Concat _ m2 => Some (VConcat m2 x y)
      end
    | _, _ => None end
  | SBinBitBool o a b =>
    match tosv_g mf kd a, tosv_g mf kd b with
    | Some x, Some y => Some (match o with Lt _ => VLt x y | Slt n => VSlt n x y end)
    | _, _ => None end
  | SITE c a b =>
    match tosv_g mf kd c, tosv_g mf kd a, tosv_g mf kd b with
    | Some z, Some x, Some y => Some (VMux z x y)
    | _, _, _ => None end
  | @SEq k0 a b =>
    match k0 with
    | Bool | Bit _ =>
      match tosv_g mf kd a, tosv_g mf kd b with
      | Some x, Some y => Some (VEq x y)
      | _, _ => None end
    | _ => None end
  | @SReadIndex i k0 idx vec =>
    match tosv_g mf kd idx, tosv_g mf kd vec with
    | Some x, Some y => Some (VIndex (kw k0) y x)
    | _, _ => None end
  | @SUpdateVector i k0 fn idx x0 =>
    match tosv_g mf kd fn, tosv_g mf kd idx, tosv_g mf kd x0 with
    | Some y, Some z, Some x => Some (VUpdV (kw k0) y z x)
    | _, _, _ => None end
  | @SReadArrayIndex i k0 sz idx arr =>
    match tosv_g mf kd idx, tosv_g mf kd arr with
    | Some z, Some y => Some (VIndexC (kw k0) sz y z)
    | _, _ => None end
  | @SUpdateArray k0 sz i arr idx x0 =>
    match tosv_g mf kd arr, tosv_g mf kd idx, tosv_g mf kd x0 with
    | Some y, Some z, Some x => Some (VUpdC (kw k0) sz y z x)
    | _, _, _ => None end
  | @SReadField n ls i s0 => option_map (VSlice (kw (FieldKind ls i)) (field_off ls i)) (tosv_g mf kd s0)
  | @SBuildVector n k0 v =>
    option_map (sv_pack (kw n))
      ((fix tv m (v: Vec (SExp n) m) {struct v} : option (list sv) :=
          match v with
          | Vec0 c => option_map (fun x => x :: nil) (tosv_g mf kd c)
          | VecNext v1 v2 =>
            match tv _ v1, tv _ v2 with
            | Some l1, Some l2 => Some (interleave l1 l2)
            | _, _ => None end
          end) k0 v)
  | @SBuildArray n k0 t =>
    option_map (sv_pack (kw n))
      ((fix ta m (t: Vector.t (SExp n) m) {struct t} : option (list sv) :=
          match t with
          | Vector.nil _ => Some nil
          | Vector.cons _ c _ t' =>
            match tosv_g mf kd c, ta _ t' with
            | Some x, Some l => Some (x :: l)
            | _, _ => None end
          end) k0 t)
  | @SBuildStruct n attrs il =>
    (fix ti m (ats: Vector.t (Attribute Kind) m) (il: ilist (fun a => SExp (attrType a)) ats) {struct il} : option sv :=
       match il with
       | @inil _ _ => Some (VLit 0 0)
       | @icons _ _ a m' ats' x il' =>
         match tosv_g mf kd x, ti _ _ il' with
         | Some y, Some r => Some (VConcat (fields_w ats') y r)
         | _, _ => None end
       end) n attrs il
  end.

Lemma vec_concl rho env n k0 (v: Vec (SExp n) k0) (l: list sv) :
  (length l = Nat.pow 2 k0 /\ forall j, (j < Nat.pow 2 k0)%nat ->
     evs env (nth j l (VLit 0 0)) = encK n (evalVec (denvec rho n k0 v) (natToWord k0 j))) ->
  evs env (sv_pack (kw n) l) = encK (Vector n k0) (den rho (SBuildVector v)).
Proof.
  intros [Hl Hn]. rewrite evs_pack, Hl.
  change (den rho (SBuildVector v)) with (evalVec (denvec rho n k0 v)).
  cbn [encK]. apply packN_ext. intros j Hj. rewrite (Hn j Hj). reflexivity.
Qed.

Lemma arr_concl rho env n k0 (t: Vector.t (SExp n) k0) (l: list sv) :
  (length l = k0 /\ forall j (H: (j < k0)%nat),
     evs env (nth j l (VLit 0 0)) = encK n (evalArray (Vector.map (den rho) t) (Fin.of_nat_lt H))) ->
  evs env (sv_pack (kw n) l) = encK (Array n k0) (den rho (SBuildArray t)).
Proof.
  intros [Hl Hn]. rewrite evs_pack, Hl.
  change (den rho (SBuildArray t)) with (evalArray (Vector.map (den rho) t)).
  cbn [encK]. apply packN_ext. intros j Hj.
  destruct (Compare_dec.lt_dec j k0) as [H|H]; [|lia]. apply Hn.
Qed.

Lemma ifm_some {A} (mf: bool) (x v: A) : (if mf then Some x else None) = Some v -> x = v.
Proof. destruct mf; [intro H; injection H as <-; reflexivity|discriminate]. Qed.

Section Sound.
  Variable mf : bool.
  Variable kdf : string -> option Kind.
  Variable rho : forall k, string -> type k.
  Variable env : string -> Z.
  (** Cohérence aux noms que [kdf] connaît (palier 11) : une hypothèse « pour tout genre » forcerait [env] à 0, le genre [Bit 0] n'ayant qu'une valeur. *)
  Hypothesis Henv : forall x k0, kdf x = Some k0 -> env x = encK k0 (rho k0 x).

  Ltac fin lem :=
    cbn [evs den encK];
    repeat match goal with H: evs _ _ = _ |- _ => rewrite H; clear H end; symmetry; apply lem.

  Fixpoint tosv_sound (k: Kind) (e: SExp k) {struct e} : forall vv, tosv_g mf (Some kdf) e = Some vv -> evs env vv = encK k (den rho e).
  Proof.
    destruct e as [k x | k c | u a | o a b | n1 n2 u a | n1 n2 n3 o a b | n1 n2 o a b
                   | k c a b | k a b | i k idx vec | n ls i s | n k v | n attrs il
                   | i k fn idx x | i k sz idx vec | n k t | k sz i arr idx x];
      intros vv Hv; pose proof Hv as Hv0; cbn [tosv_g] in Hv.
    - (* SVar *)
      destruct (kdf x) as [k1|] eqn:Ek; [|discriminate]. destruct (decKind k k1) as [E|]; [|discriminate].
      subst k1. injection Hv as <-. cbn [evs den]. apply Henv. exact Ek.
    - (* SConst *)
      injection Hv as <-. reflexivity.
    - (* SUniBool *)
      destruct (tosv_g mf (Some kdf) a) as [x|] eqn:Ea; cbn in Hv; [|discriminate]. injection Hv as <-.
      pose proof (tosv_sound _ a x Ea) as Hx. cbn [encK] in Hx. destruct u. fin sv_notb_ok.
    - (* SBinBool *)
      destruct (tosv_g mf (Some kdf) a) as [x|] eqn:Ea; [|discriminate]. destruct (tosv_g mf (Some kdf) b) as [y|] eqn:Eb; [|discriminate].
      pose proof (tosv_sound _ a x Ea) as Hx. pose proof (tosv_sound _ b y Eb) as Hy. cbn [encK] in Hx, Hy.
      destruct o; injection Hv as <-; [fin sv_andb_ok|fin sv_orb_ok].
    - (* SUniBit *)
      destruct (tosv_g mf (Some kdf) a) as [x|] eqn:Ea; cbn in Hv; [|discriminate].
      pose proof (tosv_sound _ a x Ea) as Hx. cbn [encK] in Hx.
      destruct u; injection Hv as <-.
      + fin sv_inv_ok.
      + fin sv_neg_ok.
      + fin sv_slice_extract_ok.
      + fin sv_trunc_ok.
      + fin sv_zext_ok.
      + destruct (Nat.leb n2 n1) eqn:Hl; cbn [evs den encK]; rewrite Hx; symmetry;
          rewrite sv_sext_ok; rewrite Hl; reflexivity.
      + fin sv_trunclsb_ok.
    - (* SBinBit *)
      destruct (tosv_g mf (Some kdf) a) as [x|] eqn:Ea; [|discriminate]. destruct (tosv_g mf (Some kdf) b) as [y|] eqn:Eb; [|discriminate].
      pose proof (tosv_sound _ a x Ea) as Hx. pose proof (tosv_sound _ b y Eb) as Hy. cbn [encK] in Hx, Hy.
      destruct o as [n0|n0|n0 sg1|n0 sg2|n0 sg3|n0|n0|n0|n0 m0|n0 m0|n0 m0|n0 m0].
      + injection Hv as <-. fin sv_add_ok.
      + injection Hv as <-. fin sv_sub_ok.
      + apply ifm_some in Hv. subst vv. fin sv_mul_ok.
      + apply ifm_some in Hv. destruct sg2; subst vv; [fin sv_squot_ok|fin sv_udiv_ok].
      + apply ifm_some in Hv. destruct sg3; subst vv; [fin sv_srem_ok|fin sv_umod_ok].
      + injection Hv as <-. fin sv_and_ok.
      + injection Hv as <-. fin sv_or_ok.
      + injection Hv as <-. fin sv_xor_ok.
      + injection Hv as <-. fin sv_sll_ok.
      + injection Hv as <-. fin sv_srl_ok.
      + injection Hv as <-. fin sv_sra_ok.
      + injection Hv as <-. fin sv_concat_ok.
    - (* SBinBitBool *)
      destruct (tosv_g mf (Some kdf) a) as [x|] eqn:Ea; [|discriminate]. destruct (tosv_g mf (Some kdf) b) as [y|] eqn:Eb; [|discriminate].
      pose proof (tosv_sound _ a x Ea) as Hx. pose proof (tosv_sound _ b y Eb) as Hy. cbn [encK] in Hx, Hy.
      destruct o; injection Hv as <-; cbn [evs den encK]; rewrite Hx, Hy.
      + rewrite sv_lt_ok. reflexivity.
      + rewrite sv_slt_ok. reflexivity.
    - (* SITE *)
      destruct (tosv_g mf (Some kdf) c) as [z|] eqn:Ec; [|discriminate]. destruct (tosv_g mf (Some kdf) a) as [x|] eqn:Ea; [|discriminate].
      destruct (tosv_g mf (Some kdf) b) as [y|] eqn:Eb; [|discriminate].
      pose proof (tosv_sound _ c z Ec) as Hz. pose proof (tosv_sound _ a x Ea) as Hx. pose proof (tosv_sound _ b y Eb) as Hy.
      injection Hv as <-. cbn [encK] in Hz. cbn [evs den]. rewrite Hz.
      destruct (den rho c); cbn; [exact Hx|exact Hy].
    - (* SEq *)
      destruct k as [|n| | |]; try discriminate.
      + destruct (tosv_g mf (Some kdf) a) as [x|] eqn:Ea; [|discriminate]. destruct (tosv_g mf (Some kdf) b) as [y|] eqn:Eb; [|discriminate].
        pose proof (tosv_sound _ a x Ea) as Hx. pose proof (tosv_sound _ b y Eb) as Hy. injection Hv as <-.
        cbn [evs den encK] in *. rewrite Hx, Hy. symmetry. apply sv_eq_bool_ok.
      + destruct (tosv_g mf (Some kdf) a) as [x|] eqn:Ea; [|discriminate]. destruct (tosv_g mf (Some kdf) b) as [y|] eqn:Eb; [|discriminate].
        pose proof (tosv_sound _ a x Ea) as Hx. pose proof (tosv_sound _ b y Eb) as Hy. injection Hv as <-.
        cbn [evs den encK] in *. rewrite Hx, Hy. symmetry. apply sv_eq_bit_ok.
    - (* SReadIndex *)
      destruct (tosv_g mf (Some kdf) idx) as [x|] eqn:Ei; [|discriminate]. destruct (tosv_g mf (Some kdf) vec) as [y|] eqn:Ev; [|discriminate].
      injection Hv as <-. pose proof (tosv_sound _ idx x Ei) as Hx. pose proof (tosv_sound _ vec y Ev) as Hy. cbn [encK] in Hx.
      cbn [evs den]. rewrite Hx, Hy. unfold sv_index, tz, pw2. rewrite Z.shiftr_div_pow2.
      * symmetry. apply vec_index_ok.
      * pose proof (Word.unsigned_range (den rho idx)). lia.
    - (* SReadField *)
      destruct (tosv_g mf (Some kdf) s) as [x|] eqn:Es; cbn in Hv; [|discriminate]. injection Hv as <-.
      pose proof (tosv_sound _ s x Es) as Hx. cbn [evs den]. rewrite Hx. unfold sv_slice, tz, pw2.
      rewrite Z.shiftr_div_pow2 by lia. symmetry. apply field_ok.
    - (* SBuildVector *)
      clear Hv0.
      match type of Hv with option_map _ (?F _ _) = _ => set (TVF := F) in Hv end.
      destruct (TVF k v) as [l|] eqn:Etv; [|discriminate]. cbn in Hv. injection Hv as <-.
      refine (vec_concl rho env n k v l _).
      revert l Etv.
      refine ((fix go m (v0: Vec (SExp n) m) {struct v0} : forall l, TVF m v0 = Some l ->
                 length l = Nat.pow 2 m /\ forall j, (j < Nat.pow 2 m)%nat ->
                   evs env (nth j l (VLit 0 0)) = encK n (evalVec (denvec rho n m v0) (natToWord m j)) := _) k v).
      intros l Etv. destruct v0 as [c|m' v1 v2].
      + unfold TVF in Etv. cbn in Etv. destruct (tosv_g mf (Some kdf) c) as [x|] eqn:Ec; cbn in Etv; [|discriminate]. injection Etv as <-.
        split; [reflexivity|]. intros j Hj. cbn [Nat.pow] in Hj. assert (Hj0: j = 0%nat) by lia. subst j.
        cbn [nth evalVec denvec]. exact (tosv_sound _ c x Ec).
      + unfold TVF in Etv. cbn in Etv. fold TVF in Etv.
        destruct (TVF _ v1) as [l1|] eqn:E1; [|discriminate].
        destruct (TVF _ v2) as [l2|] eqn:E2; [|discriminate]. injection Etv as <-.
        destruct (go _ v1 l1 E1) as [L1 P1]. destruct (go _ v2 l2 E2) as [L2 P2].
        split.
        * rewrite interleave_len, L1, L2. cbn [Nat.pow]. lia.
        * intros j Hj.
          assert (Hm: forall (l0: list sv) j0, evs env (nth j0 l0 (VLit 0 0)) = nth j0 (map (evs env) l0) 0).
          { intros l0 j0. change 0 with (evs env (VLit 0 0)). rewrite map_nth. reflexivity. }
          rewrite Hm, interleave_map.
          rewrite (interleave_word _ (map (evs env) l1) (map (evs env) l2)
                     (fun w => encK n (evalVec (denvec rho n _ v1) w)) (fun w => encK n (evalVec (denvec rho n _ v2) w)) 0).
          -- cbn [denvec evalVec]. destruct (whd (natToWord (S _) j)); reflexivity.
          -- rewrite map_length. exact L1.
          -- rewrite map_length. exact L2.
          -- intros j0 Hj0. rewrite <- Hm. apply P1. exact Hj0.
          -- intros j0 Hj0. rewrite <- Hm. apply P2. exact Hj0.
          -- exact Hj.
    - (* SBuildStruct *)
      clear Hv0. revert vv Hv.
      refine ((fix go m (ats: Vector.t (Attribute Kind) m) (il: ilist (fun a => SExp (attrType a)) ats) {struct il} :
                 forall vv, tosv_g mf (Some kdf) (@SBuildStruct m ats il) = Some vv ->
                   evs env vv = encK (Struct ats) (den rho (@SBuildStruct m ats il)) := _) n attrs il).
      intros vv Hv. destruct il as [|a m' ats' x il'].
      + cbn [tosv_g] in Hv. injection Hv as <-. cbn [evs encK]. reflexivity.
      + cbn [tosv_g] in Hv.
        assert (Hv': match tosv_g mf (Some kdf) x, tosv_g mf (Some kdf) (@SBuildStruct m' ats' il') with
                     | Some y, Some r => Some (VConcat (fields_w ats') y r)
                     | _, _ => None end = Some vv) by exact Hv.
        destruct (tosv_g mf (Some kdf) x) as [y|] eqn:Ey; [|discriminate].
        destruct (tosv_g mf (Some kdf) (@SBuildStruct m' ats' il')) as [r|] eqn:Er; [|discriminate].
        injection Hv' as <-.
        pose proof (tosv_sound _ x y Ey) as Hx. pose proof (go m' ats' il' r Er) as Hr.
        cbn [evs]. rewrite Hx, Hr. unfold sv_concat, pw2.
        change (encK (Struct (Vector.cons _ a m' ats')) (den rho (SBuildStruct (icons a x il'))) =
                encK (attrType a) (den rho x) * 2 ^ Z.of_nat (fields_w ats') + encK (Struct ats') (den rho (SBuildStruct il'))).
        reflexivity.
    - (* SUpdateVector *)
      clear Hv0.
      destruct (tosv_g mf (Some kdf) fn) as [y|] eqn:Ef; [|discriminate]. destruct (tosv_g mf (Some kdf) idx) as [z|] eqn:Ei; [|discriminate].
      destruct (tosv_g mf (Some kdf) x) as [u|] eqn:Ex; [|discriminate]. injection Hv as <-.
      pose proof (tosv_sound _ fn y Ef) as Hy. pose proof (tosv_sound _ idx z Ei) as Hz.
      pose proof (tosv_sound _ x u Ex) as Hu. cbn [encK] in Hz.
      cbn [evs den]. rewrite Hy, Hz, Hu. symmetry. apply vec_update_ok.
    - (* SReadArrayIndex *)
      clear Hv0.
      destruct (tosv_g mf (Some kdf) idx) as [z|] eqn:Ei; [|discriminate]. destruct (tosv_g mf (Some kdf) vec) as [y|] eqn:Ev; [|discriminate].
      injection Hv as <-.
      pose proof (tosv_sound _ idx z Ei) as Hz. pose proof (tosv_sound _ vec y Ev) as Hy. cbn [encK] in Hz.
      cbn [evs den]. rewrite Hz, Hy. rewrite (natToFin_min sz (wordToNat (den rho idx))).
      assert (Hj: Z.min (@Zmod.unsigned (2 ^ Z.of_nat i) (den rho idx)) (Z.of_nat sz) = Z.of_nat (Nat.min (wordToNat (den rho idx)) sz))
        by (rewrite Nat2Z.inj_min, Z_of_nat_wordToNat; reflexivity).
      rewrite Hj. unfold sv_index, tz, pw2. rewrite Z.shiftr_div_pow2 by (apply Z.mul_nonneg_nonneg; lia).
      symmetry. apply arr_index_ok. lia.
    - (* SBuildArray *)
      clear Hv0.
      match type of Hv with option_map _ (?F _ _) = _ => set (TAF := F) in Hv end.
      destruct (TAF k t) as [l|] eqn:Etv; [|discriminate]. cbn in Hv. injection Hv as <-.
      refine (arr_concl rho env n k t l _).
      revert l Etv.
      refine ((fix go m (t0: Vector.t (SExp n) m) {struct t0} : forall l, TAF m t0 = Some l ->
                 length l = m /\ forall j (H: (j < m)%nat),
                   evs env (nth j l (VLit 0 0)) = encK n (evalArray (Vector.map (den rho) t0) (Fin.of_nat_lt H)) := _) k t).
      intros l Etv. destruct t0 as [|c m' t'].
      + unfold TAF in Etv. cbn in Etv. injection Etv as <-. split; [reflexivity|]. intros j H. lia.
      + unfold TAF in Etv. cbn in Etv. fold TAF in Etv.
        destruct (tosv_g mf (Some kdf) c) as [x|] eqn:Ec; [|discriminate]. destruct (TAF _ t') as [l'|] eqn:El; [|discriminate].
        injection Etv as <-. destruct (go _ t' l' El) as [L1 P1].
        split; [cbn [length]; rewrite L1; reflexivity|].
        intros j H. destruct j as [|j'].
        * cbn [nth]. cbn [Vector.map evalArray Fin.of_nat_lt]. exact (tosv_sound _ c x Ec).
        * cbn [nth]. cbn [Vector.map evalArray Fin.of_nat_lt]. apply P1.
    - (* SUpdateArray *)
      clear Hv0.
      destruct (tosv_g mf (Some kdf) arr) as [y|] eqn:Ea; [|discriminate]. destruct (tosv_g mf (Some kdf) idx) as [z|] eqn:Ei; [|discriminate].
      destruct (tosv_g mf (Some kdf) x) as [u|] eqn:Ex; [|discriminate]. injection Hv as <-.
      pose proof (tosv_sound _ arr y Ea) as Hy. pose proof (tosv_sound _ idx z Ei) as Hz.
      pose proof (tosv_sound _ x u Ex) as Hu. cbn [encK] in Hz.
      cbn [evs den]. rewrite Hy, Hz, Hu. rewrite (natToFin_min sz (wordToNat (den rho idx))).
      assert (Hj: Z.min (@Zmod.unsigned (2 ^ Z.of_nat i) (den rho idx)) (Z.of_nat sz) = Z.of_nat (Nat.min (wordToNat (den rho idx)) sz))
        by (rewrite Nat2Z.inj_min, Z_of_nat_wordToNat; reflexivity).
      rewrite Hj. symmetry. apply arr_update_ok. lia.
  Qed.
End Sound.

(** Traduction sans les opérateurs M (le chemin de l'afficheur : [Mul]/[Div]/[Rem] sont coupés en entrées libres). *)
Definition tosv {k} (e: SExp k) : option sv := tosv_g false None e.

(** * Palier 11 : pourquoi l'hypothèse de cohérence est indexée par une table de genres

    Avant le palier 11, les théorèmes de cohérence ([tosv_sound], [mk_mod_sound], [asm_rule_sound]…) supposaient
    [forall k0 x, env x = encK k0 (rho k0 x)] : l'environnement SystemVerilog coïncide avec la valuation de Kami à
    TOUS les genres.  Or [encK (Bit 0)] ne prend que la valeur 0 : l'hypothèse forçait [env] à 0 partout, et les
    théorèmes ne disaient quelque chose que pour la valuation nulle ([henv_forces_zero]).  Elle est remplacée par la
    cohérence aux seuls noms de la table [kd] (satisfaisable pour toute valuation : [henv_kd_sat]), et [tosv_g]
    refuse (résultat [None]) une variable dont le genre ne concorde pas avec la table. *)

Theorem henv_forces_zero (rho: forall k, string -> type k) (env: string -> Z)
  (Henv: forall k0 x, env x = encK k0 (rho k0 x)) x : env x = 0.
Proof.
  rewrite (Henv (Bit 0) x). cbn [encK].
  pose proof (@Zmod.unsigned_pos_bound (2 ^ Z.of_nat 0) (rho (Bit 0) x)) as H.
  cbn in H |- *. specialize (H ltac:(lia)). lia.
Qed.

Theorem henv_kd_sat (rho: forall k, string -> type k) (kd: string -> option Kind) :
  exists env : string -> Z, forall x k0, kd x = Some k0 -> env x = encK k0 (rho k0 x).
Proof.
  exists (fun x => match kd x with Some k => encK k (rho k x) | None => 0 end).
  intros x k0 H. rewrite H. reflexivity.
Qed.

Example kd_refuse_mauvais_genre :
  tosv_g false (Some (fun _ => Some Bool)) (SVar (Bit 3) "x"%string) = None.
Proof. reflexivity. Qed.

Example kd_accepte_bon_genre :
  tosv_g false (Some (fun _ => Some (Bit 3))) (SVar (Bit 3) "x"%string) = Some (VVar "x"%string 3).
Proof. reflexivity. Qed.

Print Assumptions henv_forces_zero.
Print Assumptions tosv_sound.
