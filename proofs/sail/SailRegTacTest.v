(** * Tests de la tactique de lecture et d'écriture de registres ([SailRegTac.v])

    Axiomes : aucun. *)

From Stdlib Require Import ZArith List Lia.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegTac.
Import Defs.
Local Open Scope Z_scope.

(** Lecture sous annotation de type (le cas qui faisait échouer la réécriture par lemme). *)
Lemma test_read_ascribed (st: sstate) : run ((read_reg senvcfg) : M (mword 64)) st = Some (st senvcfg, st).
Proof. rd. reflexivity. Qed.

(** Lecture sans annotation, puis suite. *)
Lemma test_read_bind (st: sstate) :
  run (read_reg mstatus >>= fun v => returnM (_get_Mstatus_MPRV v)) st = Some (_get_Mstatus_MPRV (st mstatus), st).
Proof. rsteps. reflexivity. Qed.

(** Écriture puis lecture du même registre. *)
Lemma test_write_read (st: sstate) (v: mword 64) :
  run (write_reg senvcfg v >> (read_reg senvcfg : M (mword 64))) st = Some (v, supd st senvcfg v).
Proof. rsteps. rewrite supd_same. reflexivity. Qed.

(** La lecture composée de [senvcfg] termine sans modifier l'état, quel que soit l'état. *)
Lemma test_read_senvcfg (st: sstate) : exists v, run (read_senvcfg tt) st = Some (v, st).
Proof.
  unfold read_senvcfg, inVirtualPrivilege. rsteps.
  destruct (st cur_privilege);
    (unfold privLevel_is_virtual; cbv iota; rsteps; try ifc; rsteps; eexists; reflexivity).
Qed.
