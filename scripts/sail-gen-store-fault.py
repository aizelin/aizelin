#!/usr/bin/env python3
"""Engendre SailMemUserFaultS{1,2}.v : le refus PMP en mode U pour les rangements de 1 et 2 octets (SB, SH).

Les lemmes sont ceux de SailMemUserFaultS.v (rangement de 4 octets), où la largeur 4 est remplacée par N et où les lemmes
dépendant de la largeur de SailMemChecked{N}, SailMemCheckedW{N}, SailMemAccess{N} et SailMemUserSt{N} remplacent ceux de la
largeur 4.  Usage : sail-gen-store-fault.py N   (N = 1 ou 2) ; le dépôt contient exactement la sortie.
"""
import os
import re
import sys

N = int(sys.argv[1])
assert N in (1, 2)
d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "proofs", "sail") + "/"
src = open(d + "SailMemUserFaultS.v", encoding="utf-8").read()
BS = chr(92)


def block(name):
    a = src.index("Lemma " + name + " ")
    b = src.index("Qed.", a) + 4
    return src[a:b]


names = ["runm_mem_write_ea4_deny", "runm_vmem_write_addr4_deny", "runm_vmem_write_explicit4_deny", "runm_vmem_write4_deny",
         "runm_execute_SW_U_deny"]
out = []
for nm in names:
    b = block(nm)
    b = re.sub(r"(?<![0-9A-Za-z_'])4(?![0-9A-Za-z_'])", str(N), b)
    b = b.replace("ea4_deny", "ea%d_deny" % N).replace("addr4_deny", "addr%d_deny" % N)
    b = b.replace("explicit4_deny", "explicit%d_deny" % N).replace("write4_deny", "write%d_deny" % N)
    b = b.replace("run_cpwpp_store_U", "run_cpwpp_store_%d_U" % N).replace("run_gtda_SU", "run_gtda_S_%d_U" % N)
    b = b.replace("run_split_page4", "run_split_page%d" % N)
    for base in ("run_split_cannot", "run_wk_plain"):
        b = re.sub(BS + "b" + base + BS + "b", base + "_%d" % N, b)
    b = b.replace("runm_execute_SW_U_deny", "runm_execute_STORE%d_U_deny" % N)
    out.append(b)
hdr = """(** * Mode U : rangement de %d octet(s) refusé par la PMP, côté Sail

    Comme [SailMemUserFaultS] (rangement de quatre octets), pour la largeur %d : [runm_execute_STORE%d_U_deny] rend le [Trap] de la faute
    d'accès de rangement.  Fichier engendré par [scripts/sail-gen-store-fault.py %d].

    Axiomes : ceux de [SailMemAccessW%d] (extensionnalité fonctionnelle, fonctions du modèle [rv32d.*] mentionnées). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import riscv.Utility.BitSlice.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailDecode Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac Aizelin.Sail.SailExec
  Aizelin.Sail.SailArith Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes
  Aizelin.Sail.SailMemRam Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemTrans Aizelin.Sail.SailMemTransS Aizelin.Sail.SailMemPmaS
  Aizelin.Sail.SailMemWrite Aizelin.Sail.SailMemCheckedW Aizelin.Sail.SailMemAccess
  Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailMemUser Aizelin.Sail.SailMemUserA Aizelin.Sail.SailMemUserL Aizelin.Sail.SailMemUserL2
  Aizelin.Sail.SailMemUserW Aizelin.Sail.SailRunMemX Aizelin.Sail.SailMemUserFault Aizelin.Sail.SailMret
  Aizelin.Sail.SailMemChecked%d Aizelin.Sail.SailMemCheckedW%d Aizelin.Sail.SailMemAccess%d Aizelin.Sail.SailMemAccessW%d
  Aizelin.Sail.SailMemUserSt%d Aizelin.Sail.SailMemUserFaultS.
Import Defs.
Local Open Scope Z_scope.

""" % (N, N, N, N, N, N, N, N, N, N)
sys.stdout.write(hdr + "\n\n".join(out) + "\n")
