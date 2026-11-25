#!/usr/bin/env python3
"""Engendre proofs/sail/SailStepLdU_<X>.v (X = LB, LH, LBU, LHU) : l'exécution de Sail du chargement étroit en mode Utilisateur, état final explicite.

[runm_<x>_explicit_U] : comme [SailStepLWU.runm_lw_explicit_U] pour un accès de n octet(s) (n = 1 ou 2), avec [runm_execute_LOAD<n>_U] et l'état final
[sset st (ridx rd) (extend_value u data)].
Usage : sail-gen-step-ld-u.py LB|LH|LBU|LHU > proofs/sail/SailStepLdU_<X>.v
"""
import re
import sys

X = sys.argv[1]
cfg = {
    "LB": (1, "0x3", "false"),
    "LH": (2, "0x1003", "false"),
    "LBU": (1, "0x4003", "true"),
    "LHU": (2, "0x5003", "true"),
}[X]
n, mask, u = cfg
x = X.lower()
src = open(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..", "proofs", "sail") + "/SailStepLWU.v", encoding="utf-8").read()

def sub(old, new, count=None, regex=False):
    global src
    c = len(re.findall(old, src)) if regex else src.count(old)
    assert c > 0 and (count is None or c == count), (old, c)
    src = re.sub(old, new, src) if regex else src.replace(old, new)

a = src.index("Set Default Timeout")
hdr = """(** * %s en mode Utilisateur : l'exécution de Sail, état final explicite (engendré par scripts/sail-gen-step-ld-u.py %s)

    [runm_%s_explicit_U] : comme [SailStepLWU.runm_lw_explicit_U] pour un accès de %d octet(s) ([runm_execute_LOAD%d_U]) ; l'état final est [sset st (ridx rd) (extend_value %s data)], mémoire inchangée.

    Axiomes : ceux de [SailMemUserLd%d] et [SailEquivMemU2]. *)

""" % (X, X, x, n, n, u, n)
src = hdr + src[a:]
sub("Aizelin.Sail.SailMemUserL2", "Aizelin.Sail.SailMemUserLd%d" % n)
sub("Aizelin.Sail.SailDec_LW", "Aizelin.Sail.SailDec_%s" % X)
sub("runm_lw_explicit_U", "runm_%s_explicit_U" % x)
sub(r"\bdec_LW\b", "dec_%s" % X, regex=True)
sub("runm_execute_LW_U imm rs1 rd", "runm_execute_LOAD%d_U imm %s rs1 rd" % (n, u))
sub("0x2003", mask)
sub("uint va mod 4", "uint va mod %d" % n)
sub(") 4 = Some reg", ") %d = Some reg" % n)
sub(" 4 = true", " %d = true" % n)
sub("mword (8 * 4)", "mword (8 * %d)" % n)
sub("(zero_extend' 34 va) 4 (Load Data)", "(zero_extend' 34 va) %d (Load Data)" % n)
sub(r"\) data, mem\)", ") (extend_value %s data), mem)" % u, regex=True)
sys.stdout.write(src)
