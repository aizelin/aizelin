(** T3, étape 3 (§5.10), palier 2 : arbre SV du fragment scalaire, sa sémantique de vecteurs de bits (FidSV.v) et la
    traduction depuis [SExp] ; préservation de [den].  [Mul]/[Div]/[Rem] ne sont pas traduits (l'imprimeur en fait des
    entrées libres). *)

From Coq Require Import String List ZArith Arith Lia.
Require Import Kami.Lib.Word Kami.Syntax Kami.Semantics.
Require Import fid.FidSym fid.FidSound fid.FidSV.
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
  | VMux c a b => if Z.eqb (evs env c) 0 then evs env b else evs env a
  | VEq a b => Z.b2z (Z.eqb (evs env a) (evs env b))
  | VLt a b => Z.b2z (sv_lt (evs env a) (evs env b))
  | VSlt w a b => Z.b2z (sv_slt w (evs env a) (evs env b))
  end.

Definition enc (k: Kind) : type k -> Z :=
  match k return type k -> Z with
  | Bool => Z.b2z
  | Bit n => @Zmod.unsigned (2 ^ Z.of_nat n)
  | _ => fun _ => 0
  end.

Definition scalar (k: Kind) : Prop := match k with Bool => True | Bit _ => True | _ => False end.

Fixpoint tosv {k} (e: SExp k) {struct e} : option sv :=
  match e with
  | SVar k0 x => match k0 with Bool => Some (VVar x 1) | Bit n => Some (VVar x n) | _ => None end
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
  | SEq a b =>
    match tosv a, tosv b with
    | Some x, Some y => Some (VEq x y)
    | _, _ => None end
  | _ => None
  end.

Section Sound.
  Variable rho : forall k, string -> type k.
  Variable env : string -> Z.
  Hypothesis Henv : forall k0 x, scalar k0 -> env x = enc k0 (rho k0 x).

  Ltac fin lem :=
    split; [exact I|]; cbn [evs den enc];
    repeat match goal with H: evs _ _ = _ |- _ => rewrite H; clear H end; symmetry; apply lem.

  Theorem tosv_sound k (e: SExp k) : forall vv, tosv e = Some vv -> scalar k /\ evs env vv = enc k (den rho e).
  Proof.
    induction e as [k x | k c | u a IHa | o a IHa b IHb | n1 n2 u a IHa | n1 n2 n3 o a IHa b IHb | n1 n2 o a IHa b IHb
                   | k c IHc a IHa b IHb | k a IHa b IHb | i k idx IHi vec IHv | n ls i s IHs | n k v | n attrs il
                   | i k fn IHfn idx IHi x IHx | i k sz idx IHi vec IHv | n k t | k sz i arr IHarr idx IHi x IHx];
      intros vv Hv; cbn [tosv] in Hv.
    - (* SVar *)
      destruct k as [|n| | |]; try discriminate; injection Hv as <-; (split; [exact I| apply Henv; exact I]).
    - (* SConst *)
      destruct c; try discriminate; injection Hv as <-; (split; [exact I|reflexivity]).
    - (* SUniBool *)
      destruct (tosv a) as [x|] eqn:Ea; cbn in Hv; [|discriminate]. injection Hv as <-.
      destruct (IHa x eq_refl) as [_ Hx]. cbn [enc] in Hx. destruct u. fin sv_notb_ok.
    - (* SBinBool *)
      destruct (tosv a) as [x|] eqn:Ea; [|discriminate]. destruct (tosv b) as [y|] eqn:Eb; [|discriminate].
      destruct (IHa x eq_refl) as [_ Hx]. destruct (IHb y eq_refl) as [_ Hy]. cbn [enc] in Hx, Hy.
      destruct o; injection Hv as <-; [fin sv_andb_ok|fin sv_orb_ok].
    - (* SUniBit *)
      destruct (tosv a) as [x|] eqn:Ea; cbn in Hv; [|discriminate].
      destruct (IHa x eq_refl) as [_ Hx]. cbn [enc] in Hx.
      destruct u; injection Hv as <-.
      + fin sv_inv_ok.
      + fin sv_neg_ok.
      + fin sv_slice_extract_ok.
      + fin sv_trunc_ok.
      + fin sv_zext_ok.
      + split; [exact I|]. destruct (Nat.leb n2 n1) eqn:Hl; cbn [evs den enc]; rewrite Hx; symmetry;
          rewrite sv_sext_ok; rewrite Hl; reflexivity.
      + fin sv_trunclsb_ok.
    - (* SBinBit *)
      destruct (tosv a) as [x|] eqn:Ea; [|discriminate]. destruct (tosv b) as [y|] eqn:Eb; [|discriminate].
      destruct (IHa x eq_refl) as [_ Hx]. destruct (IHb y eq_refl) as [_ Hy]. cbn [enc] in Hx, Hy.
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
      destruct (IHa x eq_refl) as [_ Hx]. destruct (IHb y eq_refl) as [_ Hy]. cbn [enc] in Hx, Hy.
      destruct o; injection Hv as <-; (split; [exact I|]); cbn [evs den enc]; rewrite Hx, Hy.
      + rewrite sv_lt_ok. reflexivity.
      + rewrite sv_slt_ok. reflexivity.
    - (* SITE *)
      destruct (tosv c) as [z|] eqn:Ec; [|discriminate]. destruct (tosv a) as [x|] eqn:Ea; [|discriminate].
      destruct (tosv b) as [y|] eqn:Eb; [|discriminate].
      destruct (IHc z eq_refl) as [_ Hz]. destruct (IHa x eq_refl) as [Hs Hx]. destruct (IHb y eq_refl) as [_ Hy].
      injection Hv as <-. cbn [enc] in Hz. split; [exact Hs|]. cbn [evs den]. rewrite Hz.
      destruct (den rho c); cbn; [exact Hx|exact Hy].
    - (* SEq *)
      destruct (tosv a) as [x|] eqn:Ea; [|discriminate]. destruct (tosv b) as [y|] eqn:Eb; [|discriminate].
      destruct (IHa x eq_refl) as [Hs Hx]. destruct (IHb y eq_refl) as [_ Hy]. injection Hv as <-.
      split; [exact I|]. cbn [evs den enc]. destruct k as [|n| | |]; try (exfalso; exact Hs).
      + cbn [enc] in Hx, Hy. rewrite Hx, Hy. symmetry. apply sv_eq_bool_ok.
      + cbn [enc] in Hx, Hy. rewrite Hx, Hy. symmetry. apply sv_eq_bit_ok.
    - discriminate Hv.
    - discriminate Hv.
    - discriminate Hv.
    - discriminate Hv.
    - discriminate Hv.
    - discriminate Hv.
    - discriminate Hv.
    - discriminate Hv.
  Qed.
End Sound.
