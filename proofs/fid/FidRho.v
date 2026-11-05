(** T3, étape 3 : existence d'une valuation [rho] accordée à une trace (hypothèse [Hc] de FidConv.v) et aux valeurs
    d'avant des registres (hypothèse [Hold] d'ar_exists/ar_conv).  La valuation lit les noms des variables
    symboliques : [r_<registre>] dans l'ancien état, [c<n>_<méthode>] dans les appels de la trace. *)

From Coq Require Import String Ascii List Arith PeanoNat Lia.
Require Import Kami.Lib.Word Kami.Lib.FMap Kami.Syntax Kami.Semantics.
Require Import fid.FidSym fid.FidSound fid.FidKind fid.FidConv.
Import ListNotations.
Local Open Scope string_scope.

Definition castK {k1 k2: Kind} (v: type k1) : option (type k2) :=
  match kdec k1 k2 with left E => Some (eq_rect k1 type v k2 E) | right _ => None end.

Lemma castK_refl k (v: type k) : castK (k2 := k) v = Some v.
Proof.
  unfold castK. destruct (kdec k k) as [E|N].
  - f_equal. symmetry. apply Eqdep.Eq_rect_eq.eq_rect_eq.
  - exfalso. apply N. reflexivity.
Qed.

Lemma castK_refl_some k (v: type k) : match castK (k2 := k) v with Some x => x | None => getDefaultConstNative k end = v.
Proof. rewrite castK_refl. reflexivity. Qed.

Definition isDigit (c: ascii) : bool := andb (Nat.leb 48 (nat_of_ascii c)) (Nat.leb (nat_of_ascii c) 57).

Fixpoint skipdig (n: string) : string :=
  match n with
  | EmptyString => EmptyString
  | String c r => if isDigit c then skipdig r else n
  end.

Definition meth_of (n: string) : string :=
  match n with
  | String c r => if Ascii.ascii_dec c "c"%char then
                    match skipdig r with
                    | String u t => if Ascii.ascii_dec u "_"%char then t else ""
                    | EmptyString => ""
                    end
                  else ""
  | EmptyString => ""
  end.

Fixpoint alldig (s: string) : Prop :=
  match s with EmptyString => True | String c r => isDigit c = true /\ alldig r end.

Lemma skipdig_dig s rest : alldig s -> skipdig (s ++ rest) = skipdig rest.
Proof.
  induction s as [|c r IH]; cbn; [auto|]. intros [Hd Hr]. rewrite Hd. apply IH. exact Hr.
Qed.

Lemma alldig_app s t : alldig s -> alldig t -> alldig (s ++ t).
Proof. induction s as [|c r IH]; cbn; [auto|]. intros [Hd Hr] Ht. split; [exact Hd|exact (IH Hr Ht)]. Qed.

Lemma isDigit_digit d : (d < 10)%nat -> isDigit (ascii_of_nat (48 + d)) = true.
Proof.
  intro H. unfold isDigit. rewrite Ascii.nat_ascii_embedding by lia.
  apply Bool.andb_true_iff. split; apply Nat.leb_le; lia.
Qed.

Lemma alldig_nat_str fuel n : alldig (nat_str fuel n).
Proof.
  revert n. induction fuel as [|f IH]; intro n; [exact (conj eq_refl I)|].
  change (nat_str (S f) n) with (let d := Nat.modulo n 10 in
           let c := String (Ascii.ascii_of_nat (48 + d)) EmptyString in
           if Nat.ltb n 10 then c else nat_str f (Nat.div n 10) ++ c).
  assert (Hd: alldig (String (Ascii.ascii_of_nat (48 + Nat.modulo n 10)) EmptyString)).
  { change (isDigit (Ascii.ascii_of_nat (48 + Nat.modulo n 10)) = true /\ True). split; [|exact I].
    apply isDigit_digit. apply Nat.mod_upper_bound. discriminate. }
  cbv zeta. destruct (Nat.ltb n 10); [exact Hd|]. apply alldig_app; [apply IH|exact Hd].
Qed.

Lemma meth_of_name cnt meth : meth_of ("c" ++ nstr cnt ++ "_" ++ meth) = meth.
Proof.
  unfold meth_of. cbn [append]. rewrite skipdig_dig by apply alldig_nat_str.
  cbn [skipdig isDigit]. cbn. destruct (Ascii.ascii_dec "c"%char "c"%char) as [_|N]; [|exfalso; apply N; reflexivity].
  destruct (Ascii.ascii_dec "_"%char "_"%char) as [_|N]; [reflexivity|exfalso; apply N; reflexivity].
Qed.

Definition rho_of (oldRegs: RegsT) (calls: MethsT) : forall k, string -> type k := fun k n =>
  let dflt := getDefaultConstNative k in
  match n with
  | EmptyString => dflt
  | String c r =>
    if Ascii.ascii_dec c "c"%char then
      match M.find (meth_of n) calls with
      | Some (existT _ s p) => match castK (k1 := ret s) (k2 := k) (snd p) with Some x => x | None => dflt end
      | None => dflt
      end
    else if Ascii.ascii_dec c "r"%char then
      match r with
      | EmptyString => dflt
      | String u r' =>
        if Ascii.ascii_dec u "_"%char then
          match M.find r' oldRegs with
          | Some (existT _ fk v) =>
            match fk as f return fullType type f -> type k with
            | SyntaxKind k' => fun v => match castK (k1 := k') (k2 := k) v with Some x => x | None => dflt end
            | NativeKind _ => fun _ => dflt
            end v
          | None => dflt
          end
        else dflt
      end
    else dflt
  end.

Lemma rho_of_c oldRegs calls k r : rho_of oldRegs calls k (String "c"%char r) =
  match M.find (meth_of (String "c"%char r)) calls with
  | Some (existT _ s p) => match castK (k1 := ret s) (k2 := k) (snd p) with Some x => x | None => getDefaultConstNative k end
  | None => getDefaultConstNative k
  end.
Proof.
  unfold rho_of. destruct (Ascii.ascii_dec "c"%char "c"%char) as [_|N]; [reflexivity|exfalso; apply N; reflexivity].
Qed.

Theorem rho_exists oldRegs calls (decl: list (string * Kind))
  (HB: forall r k, In (r, k) decl -> exists v, M.find r oldRegs = Some (existT _ (SyntaxKind k) v)) :
  (forall r k, In (r, k) decl ->
     M.find r oldRegs = Some (existT _ (SyntaxKind k) (rho_of oldRegs calls k ("r_" ++ r)))) /\
  Hc (rho_of oldRegs calls) calls.
Proof.
  split.
  - intros r k Hin. destruct (HB r k Hin) as (v & Hv).
    unfold rho_of. cbn [append]. 
    destruct (Ascii.ascii_dec "r"%char "c"%char) as [E|_]; [discriminate E|].
    destruct (Ascii.ascii_dec "r"%char "r"%char) as [_|N]; [|exfalso; apply N; reflexivity].
    destruct (Ascii.ascii_dec "_"%char "_"%char) as [_|N]; [|exfalso; apply N; reflexivity].
    rewrite Hv. cbn. rewrite castK_refl. reflexivity.
  - intros cnt meth s a v Hf.
    assert (Hn: "c" ++ nstr cnt ++ "_" ++ meth = String "c"%char (nstr cnt ++ "_" ++ meth)) by reflexivity.
    rewrite Hn, rho_of_c. rewrite <- Hn, meth_of_name, Hf. cbn [snd]. rewrite castK_refl. reflexivity.
Qed.

(** Raccord : pour toute trace [SemAction] d'une action concrète reliée à l'action symbolique par [AR] (pour toute
    valuation), la valuation de la trace donne les effets de l'évaluateur symbolique : garde vraie, écritures et appels
    activés sans doublon et égaux à ceux de la trace, valeur de retour égale.  Sans [ReadNondet] ([NoND]). *)
Theorem ar_conv_run oldRegs (decl: list (string * Kind)) lret (a1: ActionT SE lret) (a2: ActionT type lret)
  (HB: forall r k, In (r, k) decl -> exists v, M.find r oldRegs = Some (existT _ (SyntaxKind k) v))
  (HAR: forall rho, AR rho decl lret a1 a2) (pc: BExp) (cnt: nat) (Nd: NoND a1)
  upd calls rv (Sm: SemAction oldRegs a2 upd calls rv) (Hpc: den (rho_of oldRegs calls) pc = true) :
  let rho := rho_of oldRegs calls in
  den rho (e_guard (runE a1 pc cnt)) = true /\
  NoDup (map fst (enW rho (e_writes (runE a1 pc cnt)))) /\
  NoDup (map fst (enC rho (e_calls (runE a1 pc cnt)))) /\
  rv = den rho (runV a1 pc cnt) /\
  (forall r, M.find r upd = lkW r (enW rho (e_writes (runE a1 pc cnt)))) /\
  (forall m, M.find m calls = None <-> ~ In m (map fst (enC rho (e_calls (runE a1 pc cnt))))).
Proof.
  intro rho. destruct (rho_exists oldRegs calls decl HB) as (Hold & Hcc).
  exact (ar_conv rho oldRegs decl Hold lret a1 a2 (HAR rho) pc cnt Nd upd calls rv Sm Hcc Hpc).
Qed.
