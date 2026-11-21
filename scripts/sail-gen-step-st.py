#!/usr/bin/env python3
"""Engendre proofs/sail/SailStep<X>.v (X = SB, SH) : le pas des rangements étroits en mode Machine.

Le théorème est celui de SailStepSW.sail_step_sw_M avec la largeur d'accès n (1 ou 2 octets), le mot (funct3), les lemmes de décodage ([dec_<X>], [rdec_<X>],
[InvM_decexec_<X>_M]) et la valeur rangée [regToInt<8n>].
Usage : sail-gen-step-st.py SB|SH > proofs/sail/SailStep<X>.v
"""
import re
import sys

X = sys.argv[1]
cfg = {
    "SB": (1, "0x23", "regToInt8", "Sb"),
    "SH": (2, "0x1023", "regToInt16", "Sh"),
}[X]
n, mask, conv, ctor = cfg
x = X.lower()
src = open(__import__("os").path.join(__import__("os").path.dirname(__import__("os").path.abspath(__file__)), "..", "proofs", "sail") + "/SailStepSW.v", encoding="utf-8").read()

def sub(old, new, count=None, regex=False):
    global src
    c = len(re.findall(old, src)) if regex else src.count(old)
    assert c > 0 and (count is None or c == count), (old, c)
    src = re.sub(old, new, src) if regex else src.replace(old, new)

a = src.index("Set Default Timeout")
hdr = """(** * Le pas de %s en mode Machine (engendré par scripts/sail-gen-step-st.py %s)

    Même énoncé et même preuve que [SailStepSW.sail_step_sw_M] pour un rangement de %d octet(s) : [sail_step_%s_M], hypothèses [%s_hyp] (celles de [InvM_decexec_%s_M]), valeur rangée
    [%s (sgetr s rs2)], mémoire de Sail [mem'] rendue par [InvM_decexec_%s_M], mémoire de la spécification [m2].

    Axiomes : ceux de [SailStepSW]. *)

""" % (X, X, n, x, x, X, conv, X)
src = hdr + src[a:]

sub("Aizelin.Sail.SailDec_SW", "Aizelin.Sail.SailDec_%s" % X)
sub("Aizelin.Sail.SailStepLW.", "Aizelin.Sail.SailStepLW Aizelin.Sail.SailStepSW.")
sub(r"\bdec_SW_ast\b", "dec_%s_ast" % X, regex=True)
sub(r"\bdec_SW\b", "dec_%s" % X, regex=True)
sub(r"\brdec_SW\b", "rdec_%s" % X, regex=True)
sub("sw_hyp", "%s_hyp" % x)
sub("sail_step_sw_M", "sail_step_%s_M" % x)
sub("InvM_decexec_SW_M", "InvM_decexec_%s_M" % X)
sub("nwfs_sw", "nwfs_%s" % x)
sub("nwfr_leak_sw", "nwfr_leak_%s" % x)
sub("0x2023", mask)
sub("uint va mod 4", "uint va mod %d" % n)
sub(r"(11 7\)\)\)\) mod )4( = 0\))", r"\g<1>%d\g<2>" % n, regex=True)
sub(") 4 = Some reg", ") %d = Some reg" % n)
sub("store_bytes 4 ", "store_bytes %d " % n)
sub("regToInt32", conv)
lines = src.split("\n")
for i, l in enumerate(lines):
    if "4 = true" in l and "Fetch" not in l and "isXAddr" not in l:
        lines[i] = l.replace(" 4 = true", " %d = true" % n)
src = "\n".join(lines)
# lemme déjà dans SailStepSW : runm_tail_gen2
i0 = src.index("Lemma runm_tail_gen2")
i1 = src.index("Section S.")
src = src[:i0] + src[i1:]
sub("Section S.\n", """Ltac nwfi := repeat first [ exact I | split | intro | match goal with |- context [if ?c then _ else _] => destruct c end ].

Section S.
""", count=1)
sub("  Local Notation rel := (@rel Mem Registers).\n", """  Local Notation rel := (@rel Mem Registers).

  Lemma nwfs_%s (rs1 rs2 imm: Z) : nwfs (Execute.execute (IInstruction (%s rs1 rs2 imm))).
  Proof. cbn; nwfi. Qed.

  Lemma nwfr_leak_%s (rs1 rs2 imm: Z) : nwfr (LeakageOfInstr.leakage_of_instr getRegister (IInstruction (%s rs1 rs2 imm))).
  Proof. cbn; nwfi. Qed.
""" % (x, ctor, x, ctor), count=1)
sys.stdout.write(src)
