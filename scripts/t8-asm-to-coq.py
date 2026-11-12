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

Usage : t8-asm-to-coq.py NOM PROG.json PROG.elf PROG.bin SORTIE.v [--s PROG.s]
Sortie : un fichier Rocq qui, pour chaque fonction, énonce validated_b = true (et le rejet de toutes les altérations
d'un bit de son code), et, pour chaque donnée, data_b = true.
"""
import json, re, subprocess, sys

args = sys.argv[1:]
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

# ---------- représentation commune : instruction = (constructeur, [arguments]) ----------
# arguments : ("R", n) registre xn ; ("I", v) entier ; ("L", n) étiquette ; ("A", nom) symbole ; ("S", nom, ofs) symbole+décalage
def parse_reg(tok):
    m = re.fullmatch(r"x(\d+)", tok)
    if not m or not (0 <= int(m.group(1)) <= 31):
        sys.exit("registre x0..x31 attendu : " + tok)
    return int(m.group(1))

# ---------- lecture de l'AST (JSON de ccomp -sdump) ----------
def read_ast(path):
    try:
        d = json.load(open(path, encoding="utf8"))
    except FileNotFoundError:
        sys.exit("%s absent : CompCert sans le patch patches/compcert/0001-riscv-asmtojson.patch (ccomp -sdump ne produit rien)" % path)
    if d.get("Architecture") != "riscV":
        sys.exit("architecture inattendue dans le dump : %r" % d.get("Architecture"))
    prog = d["Asm Ast"]
    def conv(a):
        if not isinstance(a, dict) or len(a) != 1:
            sys.exit("argument inattendu : %r" % (a,))
        (k, v), = a.items()
        if k == "Register": return ("R", parse_reg(v))
        if k == "Integer": return ("I", int(v))
        if k == "Label": return ("L", int(v))
        if k == "Atom": return ("A", v)
        if k == "Symbol": return ("S", v["Name"], int(v["Offset"]))
        sys.exit("argument non géré : %r" % (a,))
    funcs, datas = [], []
    for f in prog["Functions"]:
        code = [(i["Mnemonic"], [conv(a) for a in i["Args"]]) for i in f["Fun Code"]]
        funcs.append((f["Fun Name"], code))
    for v in prog["Global Variables"]:
        if v["Var Section"].get("Section Name") != "Const" or not v["Var Readonly"] or v["Var Volatile"]:
            sys.exit("variable non gérée (attendu : const, non volatile) : " + v["Var Name"])
        bs = []
        for it in v["Var Init"]:
            if list(it.keys()) != ["Init_int8"]:
                sys.exit("donnée non gérée (Init_int8 seulement) : %r" % (it,))
            bs.append(it["Init_int8"] % 256)
        datas.append((v["Var Name"], bs))
    return funcs, datas

# ---------- ancienne lecture du texte .s (recoupement seulement) ----------
def read_text(path):
    DIRECTIVES_IGNOREES = (".option pic", ".balign", ".text", ".cfi_startproc", ".cfi_endproc", ".type", ".size", ".globl")
    def imm(tok):
        if not re.fullmatch(r"-?\d+", tok):
            sys.exit("immédiat décimal attendu : " + tok)
        return ("I", int(tok))
    def lab(tok):
        m = re.fullmatch(r"\.L(\d+)", tok)
        if not m:
            sys.exit("étiquette .Lnnn attendue : " + tok)
        return ("L", int(m.group(1)))
    def memop(tok):
        m = re.fullmatch(r"(-?\d+)\((x\d+)\)", tok)
        if not m:
            sys.exit("opérande mémoire attendu ofs(xN) : " + tok)
        return ("R", parse_reg(m.group(2))), ("I", int(m.group(1)))
    funcs, datas = [], []
    section = cur = None
    for raw in open(path, encoding="utf8").read().splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith(".section"):
            section = ".rodata" if ".rodata" in line else ("note" if "note.GNU-stack" in line else line)
            continue
        if line == ".text":
            section = ".text"; continue
        if line.startswith(DIRECTIVES_IGNOREES):
            continue
        m = re.fullmatch(r"([A-Za-z_][\w]*):", line)
        if m:
            cur = []
            (funcs if section == ".text" else datas).append((m.group(1), cur))
            continue
        m = re.fullmatch(r"\.L(\d+):", line)
        if m:
            cur.append(("Plabel", [("L", int(m.group(1)))])); continue
        if section == ".rodata":
            m = re.fullmatch(r"\.byte\s+(\d+)", line)
            if not m:
                sys.exit("donnée non gérée : " + line)
            cur.append(int(m.group(1))); continue
        if section != ".text":
            sys.exit("ligne hors section connue : " + line)
        m = re.fullmatch(r"\.cfi_adjust_cfa_offset\s+(-?\d+)", line)
        if m:
            cur.append(("Pcfi_adjust", [("I", int(m.group(1)))])); continue
        m = re.fullmatch(r"\.cfi_rel_offset\s+x(\d+),\s*(-?\d+)", line)
        if m:
            if m.group(1) != "1":
                sys.exit("cfi_rel_offset sur un registre autre que x1 : " + line)
            cur.append(("Pcfi_rel_offset", [("I", int(m.group(2)))])); continue
        m = re.fullmatch(r"(\w+)\s*(.*)", line)
        if not m:
            sys.exit("ligne illisible : " + line)
        op, rest = m.group(1), [t.strip() for t in m.group(2).split(",")] if m.group(2) else []
        if cur is None:
            sys.exit("instruction hors fonction : " + line)
        R = lambda t: ("R", parse_reg(t))
        if op == "mv" and len(rest) == 2: t = ("Pmv", [R(rest[0]), R(rest[1])])
        elif op == "addi" and len(rest) == 3: t = ("Paddiw", [R(rest[0]), R(rest[1]), imm(rest[2])])
        elif op == "andi" and len(rest) == 3: t = ("Pandiw", [R(rest[0]), R(rest[1]), imm(rest[2])])
        elif op == "ori" and len(rest) == 3: t = ("Poriw", [R(rest[0]), R(rest[1]), imm(rest[2])])
        elif op == "xori" and len(rest) == 3: t = ("Pxoriw", [R(rest[0]), R(rest[1]), imm(rest[2])])
        elif op == "slti" and len(rest) == 3: t = ("Psltiw", [R(rest[0]), R(rest[1]), imm(rest[2])])
        elif op == "sltiu" and len(rest) == 3: t = ("Psltiuw", [R(rest[0]), R(rest[1]), imm(rest[2])])
        elif op == "slt" and len(rest) == 3: t = ("Psltw", [R(rest[0]), R(rest[1]), R(rest[2])])
        elif op == "sltu" and len(rest) == 3: t = ("Psltuw", [R(rest[0]), R(rest[1]), R(rest[2])])
        elif op == "srli" and len(rest) == 3: t = ("Psrliw", [R(rest[0]), R(rest[1]), imm(rest[2])])
        elif op == "srai" and len(rest) == 3: t = ("Psraiw", [R(rest[0]), R(rest[1]), imm(rest[2])])
        elif op == "sll" and len(rest) == 3: t = ("Psllw", [R(rest[0]), R(rest[1]), R(rest[2])])
        elif op == "srl" and len(rest) == 3: t = ("Psrlw", [R(rest[0]), R(rest[1]), R(rest[2])])
        elif op == "sra" and len(rest) == 3: t = ("Psraw", [R(rest[0]), R(rest[1]), R(rest[2])])
        elif op == "slli" and len(rest) == 3: t = ("Pslliw", [R(rest[0]), R(rest[1]), imm(rest[2])])
        elif op == "lui" and len(rest) == 2: t = ("Pluiw", [R(rest[0]), imm(rest[1])])
        elif op == "add" and len(rest) == 3: t = ("Paddw", [R(rest[0]), R(rest[1]), R(rest[2])])
        elif op == "sub" and len(rest) == 3: t = ("Psubw", [R(rest[0]), R(rest[1]), R(rest[2])])
        elif op == "and" and len(rest) == 3: t = ("Pandw", [R(rest[0]), R(rest[1]), R(rest[2])])
        elif op == "or" and len(rest) == 3: t = ("Porw", [R(rest[0]), R(rest[1]), R(rest[2])])
        elif op == "xor" and len(rest) == 3: t = ("Pxorw", [R(rest[0]), R(rest[1]), R(rest[2])])
        elif op == "lbu" and len(rest) == 2:
            r, o = memop(rest[1]); t = ("Plbu", [R(rest[0]), r, o])
        elif op == "sw" and len(rest) == 2:
            r, o = memop(rest[1]); t = ("Psw", [R(rest[0]), r, o])
        elif op == "beq" and len(rest) == 3: t = ("Pbeqw", [R(rest[0]), R(rest[1]), lab(rest[2])])
        elif op == "bne" and len(rest) == 3: t = ("Pbnew", [R(rest[0]), R(rest[1]), lab(rest[2])])
        elif op == "blt" and len(rest) == 3: t = ("Pbltw", [R(rest[0]), R(rest[1]), lab(rest[2])])
        elif op == "bge" and len(rest) == 3: t = ("Pbgew", [R(rest[0]), R(rest[1]), lab(rest[2])])
        elif op == "bltu" and len(rest) == 3: t = ("Pbltuw", [R(rest[0]), R(rest[1]), lab(rest[2])])
        elif op == "bgeu" and len(rest) == 3: t = ("Pbgeuw", [R(rest[0]), R(rest[1]), lab(rest[2])])
        elif op == "j" and len(rest) == 1: t = ("Pj_l", [lab(rest[0])])
        elif op == "call" and len(rest) == 1: t = ("Pjal_s", [("A", rest[0].replace("@plt", ""))])
        elif op == "lla" and len(rest) == 2: t = ("Ploadsymbol", [R(rest[0]), ("S", rest[1], 0)])
        else:
            sys.exit("instruction non gérée : " + line)
        cur.append(t)
    return funcs, datas

def renumber_labels(code):
    """renumérote les étiquettes par ordre de première apparition (le compteur de l'imprimeur, transl_label, fait de même)"""
    m, out = {}, []
    for op, a in code:
        b = []
        for x in a:
            if x[0] == "L":
                m.setdefault(x[1], len(m) + 1); x = ("L", m[x[1]])
            b.append(x)
        out.append((op, b))
    return out

def cross_check(ast, txt):
    diffs = []
    (af, ad), (tf, td) = ast, txt
    adict, tdict = dict(af), dict(tf)
    for n in sorted(set(adict) | set(tdict)):
        if n not in adict: diffs.append("fonction %s seulement dans le .s" % n); continue
        if n not in tdict: diffs.append("fonction %s seulement dans l'AST" % n); continue
        a, t = renumber_labels(adict[n]), renumber_labels(tdict[n])
        if len(a) != len(t): diffs.append("fonction %s : %d instructions dans l'AST, %d dans le .s" % (n, len(a), len(t)))
        for k, (x, y) in enumerate(zip(a, t)):
            if x != y: diffs.append("fonction %s, instruction %d : AST %r, .s %r" % (n, k, x, y))
    ad_, td_ = dict(ad), dict(td)
    for n in sorted(set(ad_) | set(td_)):
        if ad_.get(n) != td_.get(n): diffs.append("donnée %s : AST %r, .s %r" % (n, ad_.get(n), td_.get(n)))
    return diffs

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
def atom(a):
    if a[0] != "A":
        sys.exit("symbole attendu : %r" % (a,))
    return symid(a[1])

def emit(code):
    cur = []
    for op, a in code:
        n = len(a)
        if op == "Pmv" and n == 2: t = "Pmv %s %s" % (ireg(a[0]), ireg(a[1]))
        elif op == "Paddiw" and n == 3: t = "Paddiw %s %s %s" % (ireg(a[0]), ireg0(a[1]), zint(a[2]))
        elif op == "Pandiw" and n == 3: t = "Pandiw %s %s %s" % (ireg(a[0]), ireg0(a[1]), zint(a[2]))
        elif op == "Poriw" and n == 3: t = "Poriw %s %s %s" % (ireg(a[0]), ireg0(a[1]), zint(a[2]))
        elif op == "Pxoriw" and n == 3: t = "Pxoriw %s %s %s" % (ireg(a[0]), ireg0(a[1]), zint(a[2]))
        elif op in ("Psltiw", "Psltiuw") and n == 3: t = "%s %s %s %s" % (op, ireg(a[0]), ireg0(a[1]), zint(a[2]))
        elif op in ("Psltw", "Psltuw") and n == 3: t = "%s %s %s %s" % (op, ireg(a[0]), ireg0(a[1]), ireg0(a[2]))
        elif op in ("Psrliw", "Psraiw") and n == 3: t = "%s %s %s %s" % (op, ireg(a[0]), ireg0(a[1]), zint(a[2]))
        elif op in ("Psllw", "Psrlw", "Psraw") and n == 3: t = "%s %s %s %s" % (op, ireg(a[0]), ireg0(a[1]), ireg0(a[2]))
        elif op == "Pslliw" and n == 3: t = "Pslliw %s %s %s" % (ireg(a[0]), ireg0(a[1]), zint(a[2]))
        elif op == "Pluiw" and n == 2: t = "Pluiw %s %s" % (ireg(a[0]), zint(a[1]))
        elif op == "Paddw" and n == 3: t = "Paddw %s %s %s" % (ireg(a[0]), ireg0(a[1]), ireg0(a[2]))
        elif op == "Psubw" and n == 3: t = "Psubw %s %s %s" % (ireg(a[0]), ireg0(a[1]), ireg0(a[2]))
        elif op == "Pandw" and n == 3: t = "Pandw %s %s %s" % (ireg(a[0]), ireg0(a[1]), ireg0(a[2]))
        elif op == "Porw" and n == 3: t = "Porw %s %s %s" % (ireg(a[0]), ireg0(a[1]), ireg0(a[2]))
        elif op == "Pxorw" and n == 3: t = "Pxorw %s %s %s" % (ireg(a[0]), ireg0(a[1]), ireg0(a[2]))
        elif op == "Plbu" and n == 3:
            if a[2][0] != "I": sys.exit("décalage Ofsimm attendu : %r" % (a[2],))
            t = "Plbu %s %s (Ofsimm %s)" % (ireg(a[0]), ireg(a[1]), ptrofs(a[2][1]))
        elif op == "Psw" and n == 3:
            if a[2][0] != "I": sys.exit("décalage Ofsimm attendu : %r" % (a[2],))
            if ireg(a[0]) == "X30" and ireg(a[1]) == "X2" and len(cur) >= 3 and cur[-3] == "Pmv X30 X2" \
               and cur[-2].startswith("Paddiw X2 (X X2) (Int.repr (-") and cur[-1].startswith("Pcfi_adjust"):
                nn = int(re.search(r"\(-(\d+)\)", cur[-2]).group(1))
                if cur[-1] != "Pcfi_adjust (Int.repr (%d))" % nn:
                    sys.exit("preambule de cadre incoherent : " + cur[-1])
                del cur[-3:]
                cur.append("Pallocframe %d %s" % (nn, ptrofs(a[2][1])))
                continue
            t = "Psw %s %s (Ofsimm %s)" % (ireg(a[0]), ireg(a[1]), ptrofs(a[2][1]))
        elif op == "Pbeqw" and n == 3: t = "Pbeqw %s %s %s" % (ireg0(a[0]), ireg0(a[1]), lbl(a[2]))
        elif op in ("Pbnew", "Pbltw", "Pbgew", "Pbltuw", "Pbgeuw") and n == 3: t = "%s %s %s %s" % (op, ireg0(a[0]), ireg0(a[1]), lbl(a[2]))
        elif op == "Pj_l" and n == 1: t = "Pj_l %s" % lbl(a[0])
        elif op == "Pjal_s" and n == 1: t = "Pjal_s %s signature_main" % atom(a[0])
        elif op == "Ploadsymbol" and n == 2:
            if a[1][0] != "S": sys.exit("symbole attendu : %r" % (a[1],))
            if a[1][2] != 0: sys.exit("décalage de symbole non nul : %r" % (a[1],))
            t = "Ploadsymbol %s %s %s" % (ireg(a[0]), symid(a[1][1]), ptrofs(0))
        elif op == "Plabel" and n == 1: t = "Plabel %s" % lbl(a[0])
        elif op == "Pcfi_adjust" and n == 1: t = "Pcfi_adjust %s" % zint(a[0])
        elif op == "Pcfi_rel_offset" and n == 1: t = "Pcfi_rel_offset %s" % zint(a[0])
        else:
            sys.exit("instruction non gérée : %s %r" % (op, a))
        cur.append(t)
    return cur

funcs_raw, datas = read_ast(json_path)
if text_path:
    diffs = cross_check((funcs_raw, datas), read_text(text_path))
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
