(** * Contre-épreuve au niveau de l'énoncé : une spécification faussée est réfutée

    Les deux lemmes montrent que le pont [bridge_rop] de [SailEquiv.v] n'est pas vide : si la spécification
    de riscv-coq calculait autre chose que le modèle Sail (ici, [ADD] comme une soustraction, puis [SLT]
    comme une comparaison non signée), il existe des valeurs de registres qui les distinguent, donc l'équivalence
    ne se démontrerait pas.  La contre-épreuve sur le modèle Sail lui-même (un [execute_RTYPE] faussé que
    [SailExec.v] refuse) est dans [scripts/sail-proof.sh].

    Axiomes : aucun. *)

From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Stdlib.Zmod.Zmod Stdlib.Zmod.Bits.
Require Import coqutil.Map.Interface coqutil.Word.Bitwidth coqutil.Word.Bitwidth32.
Require Import riscv.Utility.Utility riscv.Platform.RiscvMachine.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailExec Aizelin.Sail.SailArith Aizelin.Sail.SailEquiv.
Import Defs.
Local Open Scope Z_scope.

Definition spec_rval_add_faux (op: rop) (x y: W) : W :=
  match op with ADD => Zmod.sub x y | _ => spec_rval op x y end.

Lemma add_faux_refute : ~ (forall x y, sail_rop ADD (to_mw x) (to_mw y) = to_mw (spec_rval_add_faux ADD x y)).
Proof.
  intros H. specialize (H (Zmod.of_Z (2 ^ 32) 1) (Zmod.of_Z (2 ^ 32) 1)).
  apply (f_equal uint) in H. cbn [sail_rop spec_rval_add_faux] in H.
  rewrite br_add, !uint_to_mw, Zmod.unsigned_add, Zmod.unsigned_sub, !Zmod.unsigned_of_Z in H.
  vm_compute in H. discriminate.
Qed.

Definition spec_rval_slt_faux (op: rop) (x y: W) : W :=
  match op with SLT => if Z.ltb (Zmod.unsigned x) (Zmod.unsigned y) then zreg1 else zreg0 | _ => spec_rval op x y end.

Lemma slt_faux_refute : ~ (forall x y, sail_rop SLT (to_mw x) (to_mw y) = to_mw (spec_rval_slt_faux SLT x y)).
Proof.
  intros H. specialize (H (Zmod.of_Z (2 ^ 32) (-1)) (Zmod.of_Z (2 ^ 32) 0)).
  apply (f_equal uint) in H. cbn [sail_rop spec_rval_slt_faux] in H.
  rewrite br_slt, !uint_to_mw in H. rewrite !Zmod.signed_of_Z, !Zmod.unsigned_of_Z in H.
  unfold zreg1, zreg0 in H. vm_compute in H. discriminate.
Qed.
