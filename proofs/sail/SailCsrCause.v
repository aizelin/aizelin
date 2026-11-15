(** * CSR : [mcause] (0x342), écart entre le modèle Sail et la spécification

    Le modèle Sail légalise l'écriture de [mcause] ([legalize_cause]) : une valeur d'interruption de code non
    plateforme, ou une exception dont le code a un des bits 7 et 6 non nuls, laisse l'ancienne valeur.  La
    spécification de riscv-coq range sans condition le code (31 bits bas) et le bit d'interruption.

    [legalize_cause_keeps] : écrire 0xFFFFFFFF (interruption, code 0x7FFFFFFF) laisse [mcause] inchangé côté Sail,
    alors que la spécification le range : [mcause] n'a donc pas d'équivalence sans restriction sur la valeur
    écrite.  [legalize_cause_keeps_exc] : une exception de code 0xC0 (bits 7 et 6) est aussi ignorée.

    Axiomes : ceux des fonctions du modèle que les définitions mentionnent (voir [axiomes-modele.txt]). *)

Set Default Timeout 300.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailArith Aizelin.Sail.SailRegs Aizelin.Sail.SailExec
  Aizelin.Sail.SailCsr.
Import Defs.
Local Open Scope Z_scope.

Lemma legalize_cause_keeps (o: mword 32) (st: sstate) :
  run (legalize_cause o (Ox"FFFFFFFF") false) st = Some (o, st).
Proof. vm_compute. reflexivity. Qed.

Lemma legalize_cause_keeps_exc (o: mword 32) (st: sstate) :
  run (legalize_cause o (Ox"000000C0") false) st = Some (o, st).
Proof. vm_compute. reflexivity. Qed.

(** Une exception de code 2 (instruction illégale) est acceptée telle quelle. *)
Lemma legalize_cause_accepts_exc (o: mword 32) (st: sstate) :
  run (legalize_cause o (Ox"00000002") false) st = Some ((Ox"00000002" : mword 32), st).
Proof. vm_compute. reflexivity. Qed.
