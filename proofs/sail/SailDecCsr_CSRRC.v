(** * Décodage de Sail : une instruction Zicsr (engendré par scripts/sail-gen-dec-csr.py)

    Sur tout mot [w] connu par le masque 0x707F et la valeur de l'instruction, [encdec_backwards] du modèle Sail rend [CSRReg] (resp. [CSRImm]) avec
    le numéro de CSR [w[31:20]], le registre source (resp. l'immédiat de cinq bits), le registre destination, et ne change pas l'état.

    Axiomes : aucun (contrôlés par sail-proof.sh). *)

Set Default Timeout 14400.
From Stdlib Require Import ZArith Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailBits Aizelin.Sail.SailDecode.
Import Defs.
Local Open Scope Z_scope.

Lemma dec_CSRRC (w: mword 32) (st: sstate) : known w 0x707F 0x3073 ->
  run (encdec_backwards w) st = Some (CSRReg (subrange_vec_dec w 31 20, Regidx (subrange_vec_dec w 19 15), Regidx (subrange_vec_dec w 11 7), CSRRC), st).
Proof. intros Hk. dec Hk. Qed.

