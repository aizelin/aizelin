#!/usr/bin/env python3
"""Engendre proofs/sail/SailStep<X>.v (X = LB, LH, LBU, LHU) : le pas des chargements étroits en mode Machine.

Le théorème est celui de SailStepLW.sail_step_lw_M avec la largeur d'accès n (1 ou 2 octets), le mot (funct3), les lemmes de décodage et d'exécution de l'instruction
([dec_<X>], [rdec_<X>], [InvM_decexec_<X>_M], [runm_execute_LOAD<k>_P] où k = n) et l'état final explicite [sset st rd (extend_value u data)].
Usage : sail-gen-step-ld.py LB|LH|LBU|LHU > proofs/sail/SailStep<X>.v
"""
import re
import sys

X = sys.argv[1]
cfg = {
    "LB": (1, "0x3", "false", "Lb"),
    "LH": (2, "0x1003", "false", "Lh"),
    "LBU": (1, "0x4003", "true", "Lbu"),
    "LHU": (2, "0x5003", "true", "Lhu"),
}[X]
n, mask, u, ctor = cfg
x = X.lower()
src = open(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..", "proofs", "sail") + "/SailStepLW.v", encoding="utf-8").read()

def sub(old, new, count=None, regex=False):
    global src
    c = len(re.findall(old, src)) if regex else src.count(old)
    assert c > 0 and (count is None or c == count), (old, c)
    src = re.sub(old, new, src) if regex else src.replace(old, new)

# 1. en-tête
a = src.index("Set Default Timeout")
hdr = """(** * Le pas de %s en mode Machine (engendré par scripts/sail-gen-step-ld.py %s)

    Même énoncé et même preuve que [SailStepLW.sail_step_lw_M] pour un accès de %d octet(s) : [sail_step_%s_M], hypothèses [%s_hyp] (celles de [InvM_decexec_%s_M]), état final explicite de Sail
    [sset st rd (extend_value %s data)] ([runm_%s_explicit]), mémoire de la spécification inchangée.

    Axiomes : ceux de [SailStepLW]. *)

""" % (X, X, n, x, x, X, u, x)
src = hdr + src[a:]

# 2. imports
sub("Aizelin.Sail.SailMemMachL4", "Aizelin.Sail.SailMemMachLd%d" % n)
sub("Aizelin.Sail.SailDec_LW", "Aizelin.Sail.SailDec_%s Aizelin.Sail.SailStepLW" % X)

# 3. identifiants
sub(r"\bdec_LW_ast\b", "dec_%s_ast" % X, regex=True)
sub(r"\bdec_LW\b", "dec_%s" % X, regex=True)
sub(r"\brdec_LW\b", "rdec_%s" % X, regex=True)
sub("runm_lw_explicit", "runm_%s_explicit" % x)
sub("lw_hyp", "%s_hyp" % x)
sub("sail_step_lw_M", "sail_step_%s_M" % x)
sub("InvM_decexec_LW_M", "InvM_decexec_%s_M" % X)
sub("nwfm_lw", "nwfm_%s" % x)
sub("nwfr_leak_lw", "nwfr_leak_%s" % x)
sub("runm_execute_LW_P imm rs1 rd", "runm_execute_LOAD%d_P imm %s rs1 rd" % (n, u))
sub("0x2003", mask)
# 4. largeurs
sub("uint va mod 4", "uint va mod %d" % n)
sub(r"(sign_extend' 32 \(subrange_vec_dec W 31 20\)\)\) mod )4( = 0\))", r"\g<1>%d\g<2>" % n, regex=True)
sub(") 4 = Some reg", ") %d = Some reg" % n)
sub(" 4 = Some zl", " %d = Some zl" % n)
sub("4 (Load Data)", "%d (Load Data)" % n)
sub("mword (8 * 4)", "mword (8 * %d)" % n)
lines = src.split("\n")
for i, l in enumerate(lines):
    if "4 = true" in l and "Fetch" not in l and "isXAddr" not in l:
        lines[i] = l.replace(" 4 = true", " %d = true" % n)
src = "\n".join(lines)
sub("- right; right; reflexivity.", "- %s." % ("left; reflexivity" if n == 1 else "right; left; reflexivity"))
# 5. état final explicite
sub(r"\) data, mem\)", ") (extend_value %s data), mem)" % u, regex=True)
sub(r"7\)\)\) data\b", "7))) (extend_value %s data)" % u, regex=True)
# 5b. lemmes déjà dans SailStepLW (runm_bind0, runm_tail_gen, sset_nextPC) : non répétés
i0 = src.index("Lemma runm_bind0")
i1 = src.index("Lemma dec_%s_ast" % X)
src = src[:i0] + src[i1:]
j0 = src.index("  Lemma sset_nextPC")
j1 = src.index("  Qed.", j0) + len("  Qed.") + 1
src = src[:j0] + src[j1:]
# 6. lemmes côté spécification
sub("Section S.\n", """Ltac nwfi := repeat first [ exact I | split | intro | match goal with |- context [if ?c then _ else _] => destruct c end ].

Section S.
""", count=1)
sub("  Local Notation rel := (@rel Mem Registers).\n", """  Local Notation rel := (@rel Mem Registers).

  Lemma nwfm_%s (rd rs1 imm: Z) : nwfm (Execute.execute (IInstruction (%s rd rs1 imm))).
  Proof. cbn; nwfi. Qed.

  Lemma nwfr_leak_%s (rd rs1 imm: Z) : nwfr (LeakageOfInstr.leakage_of_instr getRegister (IInstruction (%s rd rs1 imm))).
  Proof. cbn; nwfi. Qed.
""" % (x, ctor, x, ctor), count=1)
# les lemmes dec_<X>_ast, sset_nextPC, runm_tail_gen existent déjà dans SailStepLW : on les réutilise
sys.stdout.write(src)
