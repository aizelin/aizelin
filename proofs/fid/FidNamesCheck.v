(** T3, étape 3 (§5.10), palier 6 : contrôle calculé que [sanit] est injective sur les noms de registres du
    processeur aplati (le point devient un souligné : deux registres [a.b] et [a_b] se confondraient).  Les autres
    noms d'entrée imprimés ([c<n>_<méthode>], [nd<n>], [rvv_*]/[rvd_*]) dérivent de ceux-ci ou de numéros ; leur
    absence de collision reste contrôlée par Yosys (déclaration en double). *)
From Coq Require Import String List Bool.
Require Import Kami.Lib.Struct Kami.Syntax.
Require Import fid.FidSym fid.FidPrint fid.FidRun.
Import ListNotations.
Local Open Scope string_scope.

Definition reg_names : list string := map (@attrName _) (getRegInits (fst flatI)).

Fixpoint distinct (l: list string) : bool :=
  match l with
  | nil => true
  | x :: r => negb (existsb (String.eqb x) r) && distinct r
  end.

Definition sanit_ok : bool := distinct (map sanit reg_names).

Lemma reg_names_distinct : distinct reg_names = true.
Proof. vm_compute. reflexivity. Qed.

Lemma sanit_injective_on_regs : sanit_ok = true.
Proof. vm_compute. reflexivity. Qed.

(** Aucun nom de registre (après [sanit]) n'a la forme d'un nom engendré : fil [t<n>], opérateur coupé [cut…],
    réponse d'appel [c<n>_…], lecture libre [nd<n>], validité/charge natives [rvv_…]/[rvd_…]. *)
Definition is_digit (c: Ascii.ascii) : bool :=
  let n := Ascii.nat_of_ascii c in andb (Nat.leb 48 n) (Nat.leb n 57).

Definition starts (pre x: string) : bool := String.prefix pre x.

(** [pre] suivi d'un chiffre. *)
Definition starts_dig (pre x: string) : bool :=
  starts pre x &&
  match String.substring (String.length pre) 1 x with
  | String d EmptyString => is_digit d
  | _ => false
  end.

Definition gen_name (x: string) : bool :=
  starts_dig "t" x || starts_dig "c" x || starts_dig "nd" x
  || starts "cut" x || starts "rvv_" x || starts "rvd_" x.

Lemma regs_not_generated : existsb gen_name (map sanit reg_names) = false.
Proof. vm_compute. reflexivity. Qed.

Redirect "fid_nregs" Eval vm_compute in List.length reg_names.
