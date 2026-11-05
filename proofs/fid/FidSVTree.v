(** T3, étape 3 (§5.10), palier 2 : arbre SV du fragment scalaire, sa sémantique de vecteurs de bits (FidSV.v) et la
    traduction depuis [SExp] ; préservation de [den].  [Mul]/[Div]/[Rem] ne sont pas traduits (l'imprimeur en fait des
    entrées libres). *)

From Coq Require Import String List ZArith Arith Lia.
Require Import Kami.Lib.Word Kami.Syntax Kami.Semantics.
Require Import Kami.Lib.Struct Kami.Lib.VectorFacts Kami.Lib.ilist.
Require Import fid.FidSym fid.FidSound fid.FidSV fid.FidSVK.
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
| VMux (c a b: sv) | VEq (a b: sv) | VLt (a b: sv) | VSlt (w: nat) (a b: sv).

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
  | VMux c a b => if Z.eqb (evs env c) 0 then evs env b else evs env a
  | VEq a b => Z.b2z (Z.eqb (evs env a) (evs env b))
  | VLt a b => Z.b2z (sv_lt (evs env a) (evs env b))
  | VSlt w a b => Z.b2z (sv_slt w (evs env a) (evs env b))
  end.

Fixpoint tosv {k} (e: SExp k) {struct e} : option sv :=
  match e with
  | SVar k0 x => Some (VVar x (kw k0))
  | @SConst k0 c => match c with
                    | ConstBool b => Some (VLit 1 (Z.b2z b))
                    | @ConstBit n w => Some (VLit n (Zmod.unsigned w))
                    | _ => None end
  | SUniBool _ a => option_map VNotB (tosv a)
  | SBinBool o a b =>
    match tosv a, tosv b with
    | Some x, Some y => Some (match o with AndB => VAndB x y | OrB => VOrB x y end)
    | _, _ => None end
  | SUniBit o a =>
    match tosv a with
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
    match tosv a, tosv b with
    | Some x, Some y =>
      match o with
      | Add n => Some (VAdd n x y)
      | Sub n => Some (VSub n x y)
      | Mul _ _ => None
      | Div _ _ => None
      | Rem _ _ => None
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
    match tosv a, tosv b with
    | Some x, Some y => Some (match o with Lt _ => VLt x y | Slt n => VSlt n x y end)
    | _, _ => None end
  | SITE c a b =>
    match tosv c, tosv a, tosv b with
    | Some z, Some x, Some y => Some (VMux z x y)
    | _, _, _ => None end
  | @SEq k0 a b =>
    match k0 with
    | Bool | Bit _ =>
      match tosv a, tosv b with
      | Some x, Some y => Some (VEq x y)
      | _, _ => None end
    | _ => None end
  | @SReadIndex i k0 idx vec =>
    match tosv idx, tosv vec with
    | Some x, Some y => Some (VIndex (kw k0) y x)
    | _, _ => None end
  | @SReadField n ls i s0 => option_map (VSlice (kw (FieldKind ls i)) (field_off ls i)) (tosv s0)
  | @SBuildStruct n attrs il =>
    (fix ti m (ats: Vector.t (Attribute Kind) m) (il: ilist (fun a => SExp (attrType a)) ats) {struct il} : option sv :=
       match il with
       | @inil _ _ => Some (VLit 0 0)
       | @icons _ _ a m' ats' x il' =>
         match tosv x, ti _ _ il' with
         | Some y, Some r => Some (VConcat (fields_w ats') y r)
         | _, _ => None end
       end) n attrs il
  | _ => None
  end.

Section Sound.
  Variable rho : forall k, string -> type k.
  Variable env : string -> Z.
  Hypothesis Henv : forall k0 x, env x = encK k0 (rho k0 x).

  Ltac fin lem :=
    cbn [evs den encK];
    repeat match goal with H: evs _ _ = _ |- _ => rewrite H; clear H end; symmetry; apply lem.

  Fixpoint tosv_sound (k: Kind) (e: SExp k) {struct e} : forall vv, tosv e = Some vv -> evs env vv = encK k (den rho e).
  Proof.
    destruct e as [k x | k c | u a | o a b | n1 n2 u a | n1 n2 n3 o a b | n1 n2 o a b
                   | k c a b | k a b | i k idx vec | n ls i s | n k v | n attrs il
                   | i k fn idx x | i k sz idx vec | n k t | k sz i arr idx x];
      intros vv Hv; cbn [tosv] in Hv.
    - (* SVar *)
      injection Hv as <-. apply Henv.
    - (* SConst *)
      destruct c; try discriminate; injection Hv as <-; reflexivity.
    - (* SUniBool *)
      destruct (tosv a) as [x|] eqn:Ea; cbn in Hv; [|discriminate]. injection Hv as <-.
      pose proof (tosv_sound _ a x Ea) as Hx. cbn [encK] in Hx. destruct u. fin sv_notb_ok.
    - (* SBinBool *)
      destruct (tosv a) as [x|] eqn:Ea; [|discriminate]. destruct (tosv b) as [y|] eqn:Eb; [|discriminate].
      pose proof (tosv_sound _ a x Ea) as Hx. pose proof (tosv_sound _ b y Eb) as Hy. cbn [encK] in Hx, Hy.
      destruct o; injection Hv as <-; [fin sv_andb_ok|fin sv_orb_ok].
    - (* SUniBit *)
      destruct (tosv a) as [x|] eqn:Ea; cbn in Hv; [|discriminate].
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
      destruct (tosv a) as [x|] eqn:Ea; [|discriminate]. destruct (tosv b) as [y|] eqn:Eb; [|discriminate].
      pose proof (tosv_sound _ a x Ea) as Hx. pose proof (tosv_sound _ b y Eb) as Hy. cbn [encK] in Hx, Hy.
      destruct o; try discriminate; injection Hv as <-.
      + fin sv_add_ok.
      + fin sv_sub_ok.
      + fin sv_and_ok.
      + fin sv_or_ok.
      + fin sv_xor_ok.
      + fin sv_sll_ok.
      + fin sv_srl_ok.
      + fin sv_sra_ok.
      + fin sv_concat_ok.
    - (* SBinBitBool *)
      destruct (tosv a) as [x|] eqn:Ea; [|discriminate]. destruct (tosv b) as [y|] eqn:Eb; [|discriminate].
      pose proof (tosv_sound _ a x Ea) as Hx. pose proof (tosv_sound _ b y Eb) as Hy. cbn [encK] in Hx, Hy.
      destruct o; injection Hv as <-; cbn [evs den encK]; rewrite Hx, Hy.
      + rewrite sv_lt_ok. reflexivity.
      + rewrite sv_slt_ok. reflexivity.
    - (* SITE *)
      destruct (tosv c) as [z|] eqn:Ec; [|discriminate]. destruct (tosv a) as [x|] eqn:Ea; [|discriminate].
      destruct (tosv b) as [y|] eqn:Eb; [|discriminate].
      pose proof (tosv_sound _ c z Ec) as Hz. pose proof (tosv_sound _ a x Ea) as Hx. pose proof (tosv_sound _ b y Eb) as Hy.
      injection Hv as <-. cbn [encK] in Hz. cbn [evs den]. rewrite Hz.
      destruct (den rho c); cbn; [exact Hx|exact Hy].
    - (* SEq *)
      destruct k as [|n| | |]; try discriminate.
      + destruct (tosv a) as [x|] eqn:Ea; [|discriminate]. destruct (tosv b) as [y|] eqn:Eb; [|discriminate].
        pose proof (tosv_sound _ a x Ea) as Hx. pose proof (tosv_sound _ b y Eb) as Hy. injection Hv as <-.
        cbn [evs den encK] in *. rewrite Hx, Hy. symmetry. apply sv_eq_bool_ok.
      + destruct (tosv a) as [x|] eqn:Ea; [|discriminate]. destruct (tosv b) as [y|] eqn:Eb; [|discriminate].
        pose proof (tosv_sound _ a x Ea) as Hx. pose proof (tosv_sound _ b y Eb) as Hy. injection Hv as <-.
        cbn [evs den encK] in *. rewrite Hx, Hy. symmetry. apply sv_eq_bit_ok.
    - (* SReadIndex *)
      destruct (tosv idx) as [x|] eqn:Ei; [|discriminate]. destruct (tosv vec) as [y|] eqn:Ev; [|discriminate].
      injection Hv as <-. pose proof (tosv_sound _ idx x Ei) as Hx. pose proof (tosv_sound _ vec y Ev) as Hy. cbn [encK] in Hx.
      cbn [evs den]. rewrite Hx, Hy. unfold sv_index, tz, pw2. rewrite Z.shiftr_div_pow2.
      * symmetry. apply vec_index_ok.
      * pose proof (Word.unsigned_range (den rho idx)). lia.
    - (* SReadField *)
      destruct (tosv s) as [x|] eqn:Es; cbn in Hv; [|discriminate]. injection Hv as <-.
      pose proof (tosv_sound _ s x Es) as Hx. cbn [evs den]. rewrite Hx. unfold sv_slice, tz, pw2.
      rewrite Z.shiftr_div_pow2 by lia. symmetry. apply field_ok.
    - discriminate Hv.
    - (* SBuildStruct *)
      revert vv Hv.
      refine ((fix go m (ats: Vector.t (Attribute Kind) m) (il: ilist (fun a => SExp (attrType a)) ats) {struct il} :
                 forall vv, tosv (@SBuildStruct m ats il) = Some vv ->
                   evs env vv = encK (Struct ats) (den rho (@SBuildStruct m ats il)) := _) n attrs il).
      intros vv Hv. destruct il as [|a m' ats' x il'].
      + cbn [tosv] in Hv. injection Hv as <-. cbn [evs encK]. reflexivity.
      + cbn [tosv] in Hv.
        assert (Hv': match tosv x, tosv (@SBuildStruct m' ats' il') with
                     | Some y, Some r => Some (VConcat (fields_w ats') y r)
                     | _, _ => None end = Some vv) by exact Hv.
        destruct (tosv x) as [y|] eqn:Ey; [|discriminate].
        destruct (tosv (@SBuildStruct m' ats' il')) as [r|] eqn:Er; [|discriminate].
        injection Hv' as <-.
        pose proof (tosv_sound _ x y Ey) as Hx. pose proof (go m' ats' il' r Er) as Hr.
        cbn [evs]. rewrite Hx, Hr. unfold sv_concat, pw2.
        change (encK (Struct (Vector.cons _ a m' ats')) (den rho (SBuildStruct (icons a x il'))) =
                encK (attrType a) (den rho x) * 2 ^ Z.of_nat (fields_w ats') + encK (Struct ats') (den rho (SBuildStruct il'))).
        reflexivity.
    - discriminate Hv.
    - discriminate Hv.
    - discriminate Hv.
    - discriminate Hv.
  Qed.
End Sound.
