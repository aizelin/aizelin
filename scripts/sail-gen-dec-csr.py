#!/usr/bin/env python3
"""Engendre proofs/sail/SailDecCsr_<NOM>.v : le décodeur encdec_backwards du modèle Sail rend CSRReg / CSRImm (champs = tranches du mot) sur tout mot
connu par (0x0000707F, valeur), pour les six instructions Zicsr (CSRRW, CSRRS, CSRRC, CSRRWI, CSRRSI, CSRRCI).
Usage : sail-gen-dec-csr.py          liste des noms
        sail-gen-dec-csr.py NOM      > proofs/sail/SailDecCsr_NOM.v (un fichier par instruction : mémoire)"""
import sys
R = "Regidx (subrange_vec_dec w %d %d)"
rs1, rd = R % (19, 15), R % (11, 7)
HEAD = ("""(** * Décodage de Sail : une instruction Zicsr (engendré par scripts/sail-gen-dec-csr.py)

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
""")
NAMES=["CSRRW","CSRRS","CSRRC","CSRRWI","CSRRSI","CSRRCI"]
if len(sys.argv)==1:
    print(" ".join(NAMES)); sys.exit(0)
ONLY=sys.argv[1]
print(HEAD)
for n, v, op in [("CSRRW", 0x1073, "CSRRW"), ("CSRRS", 0x2073, "CSRRS"), ("CSRRC", 0x3073, "CSRRC")]:
    if n==ONLY: print("""Lemma dec_%s (w: mword 32) (st: sstate) : known w 0x707F 0x%X ->
  run (encdec_backwards w) st = Some (CSRReg (subrange_vec_dec w 31 20, %s, %s, %s), st).
Proof. intros Hk. dec Hk. Qed.
""" % (n, v, rs1, rd, op))
for n, v, op in [("CSRRWI", 0x5073, "CSRRW"), ("CSRRSI", 0x6073, "CSRRS"), ("CSRRCI", 0x7073, "CSRRC")]:
    if n==ONLY: print("""Lemma dec_%s (w: mword 32) (st: sstate) : known w 0x707F 0x%X ->
  run (encdec_backwards w) st = Some (CSRImm (subrange_vec_dec w 31 20, subrange_vec_dec w 19 15, %s, %s), st).
Proof. intros Hk. dec Hk. Qed.
""" % (n, v, rd, op))
