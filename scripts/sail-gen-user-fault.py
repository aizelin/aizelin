#!/usr/bin/env python3
"""Engendre SailMemUserFault{1,2}.v : le refus PMP en mode U pour les chargements de 1 et 2 octets.

Les lemmes sont ceux de SailMemUserFault.v (chargement de 4 octets), où la largeur 4 est remplacée par N et où les lemmes
dépendant de la largeur de SailMemChecked{N}, SailMemAccess{N} et SailMemUserLd{N} remplacent ceux de la largeur 4.
Usage : sail-gen-user-fault.py N   (N = 1 ou 2) ; le dépôt contient exactement la sortie.
"""
import re
import sys

N = int(sys.argv[1])
assert N in (1, 2)
import os
d = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "proofs", "sail") + "/"
src = open(d + "SailMemUserFault.v", encoding="utf-8").read()


def block(name):
    a = src.index("Lemma " + name + " ")
    b = src.index("Qed.", a) + 4
    return src[a:b]


names = ["runm_checked_mem_read4_deny", "runm_mem_read4_deny", "runm_translate_and_read4_deny",
         "runm_vmem_read_addr4_deny", "runm_vmem_read_explicit4_deny", "runm_vmem_read4_deny", "runm_execute_LW_U_deny"]
out = []
for nm in names:
    b = block(nm)
    b = re.sub(r"(?<![0-9A-Za-z_'])4(?![0-9A-Za-z_'])", str(N), b)
    b = b.replace("read4_deny", "read%d_deny" % N).replace("addr4_deny", "addr%d_deny" % N)
    b = b.replace("explicit4_deny", "explicit%d_deny" % N)
    b = b.replace("run_cpwpp_load_U", "run_cpwpp_load_%d_U" % N).replace("run_gtda_U", "run_gtda_%d_U" % N)
    b = b.replace("run_split_page4", "run_split_page%d" % N)
    for base in ("run_split_cannot", "run_rk_plain", "av0", "run_assert_t"):
        b = re.sub(r"\b" + base + r"\b", base + "_%d" % N, b)
    b = b.replace("runm_execute_LW_U_deny", "runm_execute_LOAD%d_U_deny" % N)
    b = b.replace("(imm: mword 12) (rs1 rd: regidx)", "(imm: mword 12) (u: bool) (rs1 rd: regidx)")
    b = b.replace("execute_LOAD imm rs1 rd false %d" % N, "execute_LOAD imm rs1 rd u %d" % N)
    out.append(b)
hdr = """(** * Mode U : chargement de %d octet(s) refusé par la PMP, côté Sail

    Comme [SailMemUserFault] (chargement de quatre octets), pour la largeur %d : [runm_execute_LOAD%d_U_deny] rend le [Trap] de
    la faute d'accès de chargement ([is_unsigned] quelconque).  Fichier engendré par [scripts/sail-gen-user-fault.py %d].

    Axiomes : ceux de [SailMemChecked%d], [SailMemAccess%d] (extensionnalité fonctionnelle, fonctions du modèle [rv32d.*] mentionnées). *)

From Stdlib Require Import ZArith List Lia.
From stdpp Require Import bitvector.
From SailStdpp Require Import Base.
Require Import Riscv.rv32d_types Riscv.rv32d Riscv.riscv_extras.
Require Import Aizelin.Sail.SailRun Aizelin.Sail.SailRegs Aizelin.Sail.SailBits Aizelin.Sail.SailJump Aizelin.Sail.SailRegTac
  Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailRunMem Aizelin.Sail.SailBytes Aizelin.Sail.SailMemRam
  Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemUserL Aizelin.Sail.SailRunMemX Aizelin.Sail.SailMemUserA Aizelin.Sail.SailMemUserL2
  Aizelin.Sail.SailMret Aizelin.Sail.SailMemAccess Aizelin.Sail.SailArith Aizelin.Sail.SailExec Aizelin.Sail.SailDecode
  Aizelin.Sail.SailMemChecked%d Aizelin.Sail.SailMemAccess%d Aizelin.Sail.SailMemLoad%d Aizelin.Sail.SailMemUserLd%d
  Aizelin.Sail.SailMemUserFault.
Import Defs.
Local Open Scope Z_scope.

""" % (N, N, N, N, N, N, N, N, N, N)
sys.stdout.write(hdr + "\n\n".join(out) + "\n")
