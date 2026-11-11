#!/usr/bin/env python3
"""T8 : relit l'assembleur imprimé par CompCert (ccomp -S) et le binaire lié, et produit un fichier Rocq qui les
confronte (proofs/compcert-bridge/T8Validate.v).

Le texte .s est ce que TargetPrinter.ml imprime à partir des Asm.instruction internes (après Asmexpand) ; ce script en
est la lecture inverse, STRICTE : toute ligne hors de la liste blanche ci-dessous fait échouer le script (aucune
instruction n'est ignorée en silence).  Il n'est pas vérifié : c'est une confiance du contrôle (docs/t8-compcert-riscv-coq-cadrage.md).

Usage : t8-asm-to-coq.py NOM PROG.s PROG.elf PROG.bin SORTIE.v
Sortie : un fichier Rocq qui, pour chaque fonction du .s, énonce validated_b = true (et le rejet de toutes les altérations
d'un bit de son code), et, pour chaque donnée de .rodata, data_b = true.
"""
import re, subprocess, sys

name, asm_path, elf_path, bin_path, out_path = sys.argv[1:6]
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

# ---------- lecture stricte du .s ----------
REG = r"x(\d+)"
def ireg(tok):
    m = re.fullmatch(REG, tok)
    if not m or not (1 <= int(m.group(1)) <= 31):
        sys.exit("registre ireg attendu (x1..x31) : " + tok)
    return "X" + m.group(1)
def ireg0(tok):
    if tok == "x0":
        return "X0"
    return "(X " + ireg(tok) + ")"
def imm(tok):
    if not re.fullmatch(r"-?\d+", tok):
        sys.exit("immédiat décimal attendu : " + tok)
    return int(tok)
def zint(n):
    return "(Int.repr (%d))" % n
def ptrofs(n):
    if not (0 <= n % (1 << 32) < (1 << 32)):
        sys.exit("hors intervalle")
    return "(pofs Hp %d eq_refl)" % (n % (1 << 32))

syms_used = []           # noms de symboles référencés, dans l'ordre
def symid(s):
    s = s.replace("@plt", "")
    if s not in symaddr:
        sys.exit("symbole absent de l'ELF : " + s)
    if s not in syms_used:
        syms_used.append(s)
    return "%d%%positive" % (syms_used.index(s) + 1)

def label(tok):
    m = re.fullmatch(r"\.L(\d+)", tok)
    if not m:
        sys.exit("étiquette .Lnnn attendue : " + tok)
    return "%s%%positive" % m.group(1)

def memop(tok):  # ofs(xN)
    m = re.fullmatch(r"(-?\d+)\((x\d+)\)", tok)
    if not m:
        sys.exit("opérande mémoire attendu ofs(xN) : " + tok)
    return "(Ofsimm %s)" % ptrofs(imm(m.group(1))), ireg(m.group(2))

DIRECTIVES_IGNOREES = (".option pic", ".balign", ".text", ".cfi_startproc", ".cfi_endproc", ".type", ".size", ".globl")

funcs = []               # (nom, [termes Coq])
datas = []               # (nom, [octets])
section = None
cur = None               # liste courante de termes ou d'octets
curname = None
for raw in open(asm_path, encoding="utf8").read().splitlines():
    line = raw.strip()
    if not line or line.startswith("#"):
        continue
    if line.startswith(".section"):
        section = ".rodata" if ".rodata" in line else ("note" if "note.GNU-stack" in line else line)
        continue
    if line == ".text":
        section = ".text"
        continue
    if line.startswith(DIRECTIVES_IGNOREES):
        continue
    m = re.fullmatch(r"([A-Za-z_][\w]*):", line)
    if m:
        curname = m.group(1)
        cur = []
        (funcs if section == ".text" else datas).append((curname, cur))
        continue
    m = re.fullmatch(r"\.L(\d+):", line)
    if m:
        cur.append("Plabel %s%%positive" % m.group(1))
        continue
    if section == ".rodata":
        m = re.fullmatch(r"\.byte\s+(\d+)", line)
        if not m:
            sys.exit("donnée non gérée : " + line)
        cur.append(int(m.group(1)))
        continue
    if section != ".text":
        sys.exit("ligne hors section connue : " + line)
    m = re.fullmatch(r"\.cfi_adjust_cfa_offset\s+(-?\d+)", line)
    if m:
        cur.append("Pcfi_adjust %s" % zint(int(m.group(1)))); continue
    m = re.fullmatch(r"\.cfi_rel_offset\s+x\d+,\s*(-?\d+)", line)
    if m:
        cur.append("Pcfi_rel_offset %s" % zint(int(m.group(1)))); continue
    m = re.fullmatch(r"(\w+)\s*(.*)", line)
    if not m:
        sys.exit("ligne illisible : " + line)
    op, rest = m.group(1), [t.strip() for t in m.group(2).split(",")] if m.group(2) else []
    if cur is None:
        sys.exit("instruction hors fonction : " + line)
    if op == "mv" and len(rest) == 2:
        t = "Pmv %s %s" % (ireg(rest[0]), ireg(rest[1]))
    elif op == "addi" and len(rest) == 3:
        t = "Paddiw %s %s %s" % (ireg(rest[0]), ireg0(rest[1]), zint(imm(rest[2])))
    elif op == "slli" and len(rest) == 3:
        t = "Pslliw %s %s %s" % (ireg(rest[0]), ireg0(rest[1]), zint(imm(rest[2])))
    elif op == "lui" and len(rest) == 2:
        t = "Pluiw %s %s" % (ireg(rest[0]), zint(imm(rest[1])))
    elif op == "add" and len(rest) == 3:
        t = "Paddw %s %s %s" % (ireg(rest[0]), ireg0(rest[1]), ireg0(rest[2]))
    elif op == "lbu" and len(rest) == 2:
        o, r = memop(rest[1]); t = "Plbu %s %s %s" % (ireg(rest[0]), r, o)
    elif op == "sw" and len(rest) == 2:
        mm = re.fullmatch(r"(-?\d+)\((x\d+)\)", rest[1])
        if mm and rest[0] == "x30" and mm.group(2) == "x2" and len(cur) >= 3 and cur[-3] == "Pmv X30 X2" \
           and cur[-2].startswith("Paddiw X2 (X X2) (Int.repr (-") and cur[-1].startswith("Pcfi_adjust"):
            nn = -imm(re.search(r"\(-(\d+)\)", cur[-2]).group(0).strip("()"))
            if cur[-1] != "Pcfi_adjust %s" % zint(nn):
                sys.exit("preambule de cadre incoherent : " + cur[-1])
            del cur[-3:]
            cur.append("Pallocframe %d %s" % (nn, ptrofs(imm(mm.group(1)))))
            continue
        o, r = memop(rest[1]); t = "Psw %s %s %s" % (ireg(rest[0]), r, o)
    elif op == "beq" and len(rest) == 3:
        t = "Pbeqw %s %s %s" % (ireg0(rest[0]), ireg0(rest[1]), label(rest[2]))
    elif op == "j" and len(rest) == 1:
        t = "Pj_l %s" % label(rest[0])
    elif op == "call" and len(rest) == 1:
        t = "Pjal_s %s signature_main" % symid(rest[0])
    elif op == "lla" and len(rest) == 2:
        t = "Ploadsymbol %s %s %s" % (ireg(rest[0]), symid(rest[1]), ptrofs(0))
    else:
        sys.exit("instruction non gérée : " + line)
    cur.append(t)

# ---------- sortie ----------
o = []
o.append("(* Engendré par scripts/t8-asm-to-coq.py à partir de %s et %s : ne pas éditer. *)" % (asm_path.split("/")[-1], elf_path.split("/")[-1]))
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
    nreal = sum(1 for t in code if not t.startswith(("Plabel", "Pcfi")))
    nreal += sum(1 for t in code if t.startswith("Ploadsymbol"))
    o.append("Theorem %s_%s_validated : validated img base symtab addr_%s code_%s.\n"
             "Proof. apply validated_sound. vm_compute. reflexivity. Qed." % (name, fname, fname, fname))
    o.append("Theorem %s_%s_link_hyps : exists ls L, layout addr_%s code_%s = Some ls /\\\n"
             "  expand_code (mkenv (assoc symtab) (assoc ls)) addr_%s code_%s = Some L /\\\n"
             "  addr_%s mod 4 = 0 /\\ Z.of_nat (length code_%s) < M32 /\\ (forall i, 0 <= iaddr addr_%s code_%s i < M32).\n"
             "Proof. apply link_ok_sound. vm_compute. reflexivity. Qed."
             % ((name, fname) + (fname, fname) * 4))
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