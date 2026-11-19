#!/usr/bin/env python3
"""T8 : lit l'Asm de CompCert (AST interne dumpé par `ccomp -sdump`) et le binaire lié, et produit un fichier Rocq qui les
confronte (proofs/compcert-bridge/T8Validate.v).

Lecture par défaut : le JSON de `ccomp -sdump` (patch patches/compcert/0001-riscv-asmtojson.patch, riscV/AsmToJSON.ml), écrit
à partir des constructeurs `Asm.instruction` APRÈS Asmexpand, avant TargetPrinter.ml : aucun texte n'est relu.  La lecture est
STRICTE : tout constructeur hors de la liste blanche ci-dessous, tout argument inattendu, fait échouer le script.  Il n'est pas
vérifié : c'est une confiance du contrôle (docs/t8-compcert-riscv-coq-cadrage.md).

Recoupement optionnel (--s PROG.s) : relit aussi le texte .s imprimé par TargetPrinter.ml (ancienne lecture) et exige qu'il
dise la même chose que l'AST (fonctions, instructions, étiquettes à renumérotation près, symboles, octets de données).  C'est le
contrôle de l'imprimeur : toute différence est affichée (« DIFF ») et fait échouer le script (code 3).

Usage : t8-asm-to-coq.py NOM PROG.json PROG.elf PROG.bin SORTIE.v [--s PROG.s] [--no-data]
--no-data : ne lit ni ne contrôle les variables globales (programmes de test de tests/dump/, dont les données ne sont pas des Init_int8).
Sortie : un fichier Rocq qui, pour chaque fonction, énonce validated_b = true (et le rejet de toutes les altérations
d'un bit de son code), et, pour chaque donnée, data_b = true.
"""
import json, re, subprocess, sys

args = sys.argv[1:]
no_data = False
if "--no-data" in args:
    no_data = True
    args.remove("--no-data")
text_path = None
if "--s" in args:
    i = args.index("--s")
    text_path = args[i + 1]
    del args[i:i + 2]
name, json_path, elf_path, bin_path, out_path = args[:5]
NM = "riscv64-unknown-elf-nm"
OBJDUMP = "riscv64-unknown-elf-objdump"

# ---------- table des symboles et base du binaire ----------
symaddr = {}
for line in subprocess.check_output([NM, elf_path], text=True).splitlines():
    a, _, s = line.split()
    symaddr[s] = int(a, 16)
base = None
for line in subprocess.check_output([OBJDUMP, "-h", elf_path], text=True).splitlines():
    f = line.split()
    if len(f) >= 7 and f[1] == ".text":
        base = int(f[3], 16)
if base is None:
    sys.exit("section .text introuvable")
img = list(open(bin_path, "rb").read())

# ---------- lecture de l'AST et du texte : scripts/t8_asmread.py (partagé avec t8-dump-check.py) ----------
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from t8_asmread import read_ast, read_text, cross_check

# ---------- engendrement des termes Rocq (commun aux deux lectures) ----------
syms_used = []           # noms de symboles référencés, dans l'ordre
def symid(s):
    if s not in symaddr:
        sys.exit("symbole absent de l'ELF : " + s)
    if s not in syms_used:
        syms_used.append(s)
    return "%d%%positive" % (syms_used.index(s) + 1)
def ireg(a):
    if a[0] != "R" or not (1 <= a[1] <= 31):
        sys.exit("registre ireg attendu (x1..x31) : %r" % (a,))
    return "X%d" % a[1]
def ireg0(a):
    if a[0] != "R":
        sys.exit("registre attendu : %r" % (a,))
    return "X0" if a[1] == 0 else "(X " + ireg(a) + ")"
def zint(a):
    if a[0] != "I":
        sys.exit("entier attendu : %r" % (a,))
    return "(Int.repr (%d))" % a[1]
def ptrofs(n):
    return "(pofs Hp %d eq_refl)" % (n % (1 << 32))
def lbl(a):
    if a[0] != "L":
        sys.exit("étiquette attendue : %r" % (a,))
    return "%d%%positive" % a[1]
def offs(a):
    if a[0] == "I": return "(Ofsimm %s)" % ptrofs(a[1])
    if a[0] == "O": return "(Ofslow %s %s)" % (symid(a[1]), ptrofs(a[2]))
    sys.exit("décalage Ofsimm ou Ofslow attendu : %r" % (a,))
def atom(a):
    if a[0] != "A":
        sys.exit("symbole attendu : %r" % (a,))
    return symid(a[1])

R3 = ('Psubw', 'Pmulw', 'Pmulhw', 'Pmulhuw', 'Pdivw', 'Pdivuw', 'Premw', 'Premuw', 'Psltw', 'Psltuw', 'Pandw', 'Porw', 'Pxorw', 'Psllw', 'Psrlw', 'Psraw')
RI = ('Psltiw', 'Psltiuw', 'Pandiw', 'Poriw', 'Pxoriw', 'Psrliw', 'Psraiw')
BR = ('Pbnew', 'Pbltw', 'Pbltuw', 'Pbgew', 'Pbgeuw')
LDS = ('Plb', 'Plh', 'Plhu', 'Plw', 'Plw_a')
STS = ('Psb', 'Psh')

def emit(code):
    cur = []
    for op, a in code:
        n = len(a)
        if op == "Pmv" and n == 2: t = "Pmv %s %s" % (ireg(a[0]), ireg(a[1]))
        elif op == "Paddiw" and n == 3: t = "Paddiw %s %s %s" % (ireg(a[0]), ireg0(a[1]), zint(a[2]))
        elif op == "Pslliw" and n == 3: t = "Pslliw %s %s %s" % (ireg(a[0]), ireg0(a[1]), zint(a[2]))
        elif op == "Pluiw" and n == 2: t = "Pluiw %s %s" % (ireg(a[0]), zint(a[1]))
        elif op == "Paddw" and n == 3: t = "Paddw %s %s %s" % (ireg(a[0]), ireg0(a[1]), ireg0(a[2]))
        elif op == "Plbu" and n == 3:
            t = "Plbu %s %s %s" % (ireg(a[0]), ireg(a[1]), offs(a[2]))
        elif op == "Psw" and n == 3:
            if a[2][0] == "I" and ireg(a[0]) == "X30" and ireg(a[1]) == "X2" and len(cur) >= 3 and cur[-3] == "Pmv X30 X2" \
               and cur[-2].startswith("Paddiw X2 (X X2) (Int.repr (-") and cur[-1].startswith("Pcfi_adjust"):
                nn = int(re.search(r"\(-(\d+)\)", cur[-2]).group(1))
                if cur[-1] != "Pcfi_adjust (Int.repr (%d))" % nn:
                    sys.exit("preambule de cadre incoherent : " + cur[-1])
                del cur[-3:]
                cur.append("Pallocframe %d %s" % (nn, ptrofs(a[2][1])))
                continue
            t = "Psw %s %s %s" % (ireg(a[0]), ireg(a[1]), offs(a[2]))
        elif op == "Psw_a" and n == 3:
            t = "Psw_a %s %s %s" % (ireg(a[0]), ireg(a[1]), offs(a[2]))
        elif op == "Pbeqw" and n == 3: t = "Pbeqw %s %s %s" % (ireg0(a[0]), ireg0(a[1]), lbl(a[2]))
        elif op == "Pj_l" and n == 1: t = "Pj_l %s" % lbl(a[0])
        elif op == "Pjal_s" and n == 1: t = "Pjal_s %s signature_main" % atom(a[0])
        elif op == "Ploadsymbol" and n == 2:
            if a[1][0] != "S": sys.exit("symbole attendu : %r" % (a[1],))
            if a[1][2] != 0: sys.exit("décalage de symbole non nul : %r" % (a[1],))
            t = "Ploadsymbol %s %s %s" % (ireg(a[0]), symid(a[1][1]), ptrofs(0))
        elif op in R3 and n == 3: t = "%s %s %s %s" % (op, ireg(a[0]), ireg0(a[1]), ireg0(a[2]))
        elif op in RI and n == 3: t = "%s %s %s %s" % (op, ireg(a[0]), ireg0(a[1]), zint(a[2]))
        elif op in BR and n == 3: t = "%s %s %s %s" % (op, ireg0(a[0]), ireg0(a[1]), lbl(a[2]))
        elif op in LDS and n == 3: t = "%s %s %s %s" % (op, ireg(a[0]), ireg(a[1]), offs(a[2]))
        elif op in STS and n == 3: t = "%s %s %s %s" % (op, ireg(a[0]), ireg(a[1]), offs(a[2]))
        elif op in ("Pj_r", "Pjal_r") and n == 1: t = "%s %s signature_main" % (op, ireg(a[0]))
        elif op == "Pj_s" and n == 1: t = "Pj_s %s signature_main" % atom(a[0])
        elif op in ("Pfence", "Pnop") and n == 0: t = op
        elif op == "Ploadsymbol_high" and n == 2:
            if a[1][0] != "S": sys.exit("symbole attendu : %r" % (a[1],))
            t = "Ploadsymbol_high %s %s %s" % (ireg(a[0]), symid(a[1][1]), ptrofs(a[1][2]))
        elif op == "Plabel" and n == 1: t = "Plabel %s" % lbl(a[0])
        elif op == "Pcfi_adjust" and n == 1: t = "Pcfi_adjust %s" % zint(a[0])
        elif op == "Pcfi_rel_offset" and n == 1: t = "Pcfi_rel_offset %s" % zint(a[0])
        else:
            sys.exit("instruction non gérée : %s %r" % (op, a))
        cur.append(t)
    return cur

funcs_raw, datas = read_ast(json_path, with_data=not no_data)
if text_path:
    diffs = cross_check((funcs_raw, datas), read_text(text_path, with_data=not no_data), with_data=not no_data)
    for d in diffs:
        print("DIFF " + d)
    if diffs:
        sys.exit(3)
    print("recoupement AST / .s : identiques (étiquettes à renumérotation près)")
funcs = [(fname, emit(code)) for fname, code in funcs_raw]

# ---------- sortie ----------
o = []
o.append("(* Engendré par scripts/t8-asm-to-coq.py à partir de %s et %s : ne pas éditer. *)" % (json_path.split("/")[-1], elf_path.split("/")[-1]))
o.append("From Coq Require Import ZArith List Bool.")
o.append("Require Import compcert.lib.Integers compcert.common.AST compcert.riscV.Asm.")
o.append("Require Import t8.T8Validate t8.T8Sim t8.T8Link.")
o.append("Import ListNotations.")
o.append("Local Open Scope Z_scope.\n")
o.append("Section %s." % name)
o.append("Variable Hp : Archi.ptr64 = false.\n")
o.append("Definition img : list Z := [%s]." % "; ".join(map(str, img)))
o.append("Definition base : Z := %d." % base)
o.append("Definition symtab : list (positive * Z) := [%s]." %
         "; ".join("(%d%%positive, %d)" % (i + 1, symaddr[s]) for i, s in enumerate(syms_used)))
o.append("(* symboles : %s *)\n" % ", ".join("%d=%s" % (i + 1, s) for i, s in enumerate(syms_used)))
for fname, code in funcs:
    if fname not in symaddr:
        sys.exit("fonction absente de l'ELF : " + fname)
    o.append("Definition code_%s : list instruction :=\n  [ %s ]." % (fname, ";\n    ".join(code)))
    o.append("Definition addr_%s : Z := %d." % (fname, symaddr[fname]))
    # mots réels du binaire : Pallocframe 3, Ploadsymbol 2 (auipc + addi), directives 0, le reste 1
    nreal = sum(0 if t.startswith(("Plabel", "Pcfi")) else 3 if t.startswith("Pallocframe") else
                2 if t.startswith("Ploadsymbol ") else 1 for t in code)
    o.append("Theorem %s_%s_validated : validated img base symtab addr_%s code_%s.\n"
             "Proof. apply validated_sound. vm_compute. reflexivity. Qed." % (name, fname, fname, fname))
    o.append("Theorem %s_%s_link_hyps : exists ls L, layout addr_%s code_%s = Some ls /\\\n"
             "  expand_code (mkenv (assoc symtab) (assoc ls)) addr_%s code_%s = Some L /\\\n"
             "  addr_%s mod 4 = 0 /\\ Z.of_nat (length code_%s) < M32 /\\ (forall i, 0 <= iaddr addr_%s code_%s i < M32).\n"
             "Proof. apply link_ok_sound. vm_compute. reflexivity. Qed."
             % ((name, fname) + (fname, fname) * 4))
    if any(t.startswith("Pfence") for t in code):
        # fence : rd, rs1 et fm sont réservés et ignorés par le décodage de riscv-coq : des altérations d'un bit y sont acceptées à bon droit
        o.append("(* %s contient Pfence : les altérations d'un bit des champs réservés de fence ne sont pas refusées (le décodage les ignore). *)" % fname)
    else:
        o.append("Theorem %s_%s_flips_rejected : forall kb, In kb (all_flips (addr_%s - base) %d) ->\n"
                 "  ~ validated (flip img (fst kb) (snd kb)) base symtab addr_%s code_%s.\n"
                 "Proof. apply flips_rejected_sound. vm_compute. reflexivity. Qed."
                 % (name, fname, fname, nreal * 4, fname, fname))
for dname, bytes_ in datas:
    if dname not in symaddr:
        sys.exit("donnée absente de l'ELF : " + dname)
    o.append("Definition bytes_%s : list Z := [%s]." % (dname, "; ".join(map(str, bytes_))))
    o.append("Theorem %s_%s_data : data_validated img base %d bytes_%s.\n"
             "Proof. apply data_sound. vm_compute. reflexivity. Qed." % (name, dname, symaddr[dname], dname))
    o.append("Theorem %s_%s_data_flips : forallb (fun kb => negb (data_b (flip img (fst kb) (snd kb)) base %d bytes_%s))"
             " (all_flips (%d - base) %d) = true.\nProof. vm_compute. reflexivity. Qed."
             % (name, dname, symaddr[dname], dname, symaddr[dname], len(bytes_)))
o.append("End %s.\n" % name)
open(out_path, "w", encoding="utf8").write("\n".join(o) + "\n")
print("%s : %d fonction(s), %d donnée(s), symboles %s" % (name, len(funcs), len(datas), syms_used))
