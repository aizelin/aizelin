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

Redirect "fid_nregs" Eval vm_compute in List.length reg_names.
