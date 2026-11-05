(** T3, étape 3 (§5.9, étape 2) : raccord du sens réciproque pour les cinq règles à registre natif.  La valuation lit
    [rvv_<r>] et [rvd_<r>] dans une fonction [xs] qui donne la valeur concrète de chaque registre natif ([xs] est
    fournie par l'appelant avec l'hypothèse [WFN] : tout registre natif de l'état d'avant a la valeur [xs r]). *)

From Coq Require Import String Ascii List Arith.
Require Import Kami.Lib.Word Kami.Lib.FMap Kami.Syntax Kami.Semantics.
Require Kami.Lib.Struct.
Require Import fid.FidSym fid.FidSound fid.FidRun fid.FidAR fid.FidKind fid.FidConv fid.FidRho fid.FidGlue fid.FidARN fid.FidConvN fid.FidExN.
Local Open Scope string_scope.

Definition nat_name (n: string) : option (bool * string) :=
  match n with
  | EmptyString => None
  | String a r1 =>
    if Ascii.ascii_dec a "r"%char then
      match r1 with
      | EmptyString => None
      | String b r2 =>
        if Ascii.ascii_dec b "v"%char then
          match r2 with
          | EmptyString => None
          | String c r3 =>
            match r3 with
            | EmptyString => None
            | String d r4 =>
              if Ascii.ascii_dec d "_"%char then
                (if Ascii.ascii_dec c "v"%char then Some (true, r4)
                 else if Ascii.ascii_dec c "d"%char then Some (false, r4) else None)
              else None
            end
          end
        else None
      end
    else None
  end.

Lemma nat_name_vv r : nat_name ("rvv_" ++ r) = Some (true, r).
Proof. reflexivity. Qed.
Lemma nat_name_vd r : nat_name ("rvd_" ++ r) = Some (false, r).
Proof. reflexivity. Qed.
Lemma nat_name_r r : nat_name ("r_" ++ r) = None.
Proof. reflexivity. Qed.
Lemma nat_name_c cnt meth : nat_name ("c" ++ nstr cnt ++ "_" ++ meth) = None.
Proof. reflexivity. Qed.

Definition payload_of (o: option (type (Bit 32))) : type (Bit 32) :=
  match o with Some w => w | None => getDefaultConstNative (Bit 32) end.

Definition rho_ofN oldRegs calls (xs: string -> option (type (Bit 32))) : forall k, string -> type k := fun k n =>
  match nat_name n with
  | Some (true, r) => match castK (k1 := Bool) (k2 := k) (match xs r with Some _ => true | None => false end) with
                      | Some x => x | None => getDefaultConstNative k end
  | Some (false, r) => match castK (k1 := Bit 32) (k2 := k) (payload_of (xs r)) with
                       | Some x => x | None => getDefaultConstNative k end
  | None => rho_of oldRegs calls k n
  end.

Theorem rho_existsN oldRegs calls (decl: list (string * Kind)) (xs: string -> option (type (Bit 32)))
  (HB: forall r k, In (r, k) decl -> exists v, M.find r oldRegs = Some (existT _ (SyntaxKind k) v))
  (WFN: forall r x, M.find r oldRegs = Some (existT _ (@NativeKind (option (type (Bit 32))) None) x) -> x = xs r) :
  (forall r k, In (r, k) decl ->
     M.find r oldRegs = Some (existT _ (SyntaxKind k) (rho_ofN oldRegs calls xs k ("r_" ++ r)))) /\
  (forall r x, M.find r oldRegs = Some (existT _ (@NativeKind (option (type (Bit 32))) None) x) ->
     den (rho_ofN oldRegs calls xs) (SVar Bool ("rvv_" ++ r)) = (match x with Some _ => true | None => false end) /\
     (forall w, x = Some w -> rho_ofN oldRegs calls xs (Bit 32) ("rvd_" ++ r) = w)) /\
  Hc (rho_ofN oldRegs calls xs) calls.
Proof.
  destruct (rho_exists oldRegs calls decl HB) as (Hold & Hcc).
  refine (conj _ (conj _ _)).
  - intros r k Hin. unfold rho_ofN. rewrite nat_name_r. exact (Hold r k Hin).
  - intros r x Hf. pose proof (WFN r x Hf) as Hx. subst x. split.
    + cbn [den]. unfold rho_ofN. rewrite nat_name_vv. rewrite castK_refl. reflexivity.
    + intros w Hw. unfold rho_ofN. rewrite nat_name_vd. rewrite Hw. cbn [payload_of]. rewrite castK_refl. reflexivity.
  - intros cnt meth s a v Hf. unfold rho_ofN. rewrite nat_name_c. exact (Hcc cnt meth s a v Hf).
Qed.

(** Raccord pour une règle [nm] (les cinq règles à registre natif, [ARN] de FidARN.v) : sous les trois hypothèses
    de comportement de [natSome], [natIsSome], [natPayload] sur le genre natif (contrat avec l'extraction OCaml,
    fid_native.ml), toute trace de la règle concrète donne les effets de l'évaluateur symbolique. *)
Theorem rule_convN nm r (Hr: rule_of nm = Some r) (HAR: ARNrule nm) (HN: NoNDrule nm)
  oldRegs (xs: string -> option (type (Bit 32)))
  (HB: forall r0 k, In (r0, k) decl -> exists v, M.find r0 oldRegs = Some (existT _ (SyntaxKind k) v))
  (WFN: forall r0 x, M.find r0 oldRegs = Some (existT _ (@NativeKind (option (type (Bit 32))) None) x) -> x = xs r0)
  (Hn_some : forall e, natSome (option (SExp (Bit 32))) None e = Some e)
  (Hn_isT : forall e, natIsSome (option (SExp (Bit 32))) (Some e) = true)
  (Hn_isF : natIsSome (option (SExp (Bit 32))) None = false)
  (Hn_payS : forall e d, natPayload (option (SExp (Bit 32))) (Some e) d = e)
  (pc: BExp) (cnt: nat) upd calls rv (Sm: SemAction oldRegs (Kami.Lib.Struct.attrType r type) upd calls rv)
  (Hpc: den (rho_ofN oldRegs calls xs) pc = true) :
  let rho := rho_ofN oldRegs calls xs in
  den rho (e_guard (runE (Kami.Lib.Struct.attrType r SE) pc cnt)) = true /\
  NoDup (map fst (enC rho (e_calls (runE (Kami.Lib.Struct.attrType r SE) pc cnt)))) /\
  rv = den rho (runV (Kami.Lib.Struct.attrType r SE) pc cnt) /\
  (forall r1 e, M.find r1 upd = Some e <-> InAll rho (runE (Kami.Lib.Struct.attrType r SE) pc cnt) r1 e) /\
  (forall m, M.find m calls = None <-> ~ In m (map fst (enC rho (e_calls (runE (Kami.Lib.Struct.attrType r SE) pc cnt))))).
Proof.
  intro rho. destruct (rho_existsN oldRegs calls decl xs HB WFN) as (Hold & HoldN & Hcc).
  unfold NoNDrule in HN. rewrite Hr in HN.
  assert (HA: forall rho0, ARN rho0 decl ndecl Void (Kami.Lib.Struct.attrType r SE) (Kami.Lib.Struct.attrType r type)).
  { intro rho0. pose proof (HAR rho0) as H. rewrite Hr in H. exact H. }
  exact (ar_convN rho oldRegs decl ndecl Hold HoldN Hn_some Hn_isT Hn_isF Hn_payS Void _ _ (HA rho) pc cnt HN upd calls rv Sm Hcc Hpc).
Qed.

Lemma nond_instFetchRsIgnore : NoNDrule "instFetchRsIgnore". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_instFetchRq : NoNDrule "instFetchRq". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_instFetchRs : NoNDrule "instFetchRs". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_pgmInitRs : NoNDrule "pgmInitRs". Proof. unfold NoNDrule. nond_tac. Qed.
Lemma nond_pgmInitRsEnd : NoNDrule "pgmInitRsEnd". Proof. unfold NoNDrule. nond_tac. Qed.

(** Existence pour une règle à registre natif : sous la même hypothèse de contrat, si le chemin est actif, la garde
    vraie et les clés d'écriture et d'appel sans doublon, il existe une trace de la règle concrète dont les écritures
    et les appels sont exactement les effets activés (FidExN.v). *)
Theorem rule_existsN nm r (Hr: rule_of nm = Some r) (HAR: ARNrule nm) rho oldRegs
  (Hold : forall r0 k, In (r0, k) decl ->
    M.find r0 oldRegs = Some (existT _ (SyntaxKind k) (rho k ("r_" ++ r0))))
  (HoldN : forall r0, In r0 ndecl -> exists x,
    M.find r0 oldRegs = Some (existT _ (@NativeKind (option (type (Bit 32))) None) x) /\
    den rho (SVar Bool ("rvv_" ++ r0)) = (match x with Some _ => true | None => false end) /\
    (forall w, x = Some w -> rho (Bit 32) ("rvd_" ++ r0) = w))
  (Hn_some : forall e, natSome (option (SExp (Bit 32))) None e = Some e)
  (Hn_isT : forall e, natIsSome (option (SExp (Bit 32))) (Some e) = true)
  (Hn_isF : natIsSome (option (SExp (Bit 32))) None = false)
  (Hn_payS : forall e d, natPayload (option (SExp (Bit 32))) (Some e) d = e)
  (pc: BExp) (cnt: nat) :
  ConclEN rho oldRegs (Kami.Lib.Struct.attrType r SE) (Kami.Lib.Struct.attrType r type) pc cnt.
Proof.
  assert (HA: forall rho0, ARN rho0 decl ndecl Void (Kami.Lib.Struct.attrType r SE) (Kami.Lib.Struct.attrType r type)).
  { intro rho0. pose proof (HAR rho0) as H. rewrite Hr in H. exact H. }
  exact (ar_existsN rho oldRegs decl ndecl Hold HoldN Hn_some Hn_isT Hn_isF Hn_payS Void _ _ (HA rho) pc cnt).
Qed.
