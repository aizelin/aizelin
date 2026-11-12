"""T8 : lecture de l'Asm de CompCert, partagée par t8-asm-to-coq.py (générateur) et t8-dump-check.py (couverture du dumper).

Représentation commune : instruction = (constructeur, [arguments]) ; argument :
  ("R", n) registre xn ; ("I", v) entier ; ("L", n) étiquette ; ("A", nom) symbole ;
  ("S", nom, ofs) symbole + décalage ; ("O", nom, ofs) décalage bas %pcrel_lo du symbole nom + ofs.

Deux lectures du même programme :
  read_ast  : le JSON de `ccomp -sdump` (patches/compcert/0001-riscv-asmtojson.patch), lecture stricte ;
  read_text : le texte .s imprimé par TargetPrinter.ml, pour le recoupement seulement.
Toute forme inconnue fait échouer la lecture (sys.exit), jamais ignorée."""
import json, re, sys

def parse_reg(tok):
    m = re.fullmatch(r"x(\d+)", tok)
    if not m or not (0 <= int(m.group(1)) <= 31):
        sys.exit("registre x0..x31 attendu : " + tok)
    return int(m.group(1))

# ---------- tables : mnémonique du texte -> constructeur ----------
TXT_R3 = {"add": "Paddw", "sub": "Psubw", "mul": "Pmulw", "mulh": "Pmulhw", "mulhu": "Pmulhuw", "div": "Pdivw",
          "divu": "Pdivuw", "rem": "Premw", "remu": "Premuw", "slt": "Psltw", "sltu": "Psltuw", "and": "Pandw",
          "or": "Porw", "xor": "Pxorw", "sll": "Psllw", "srl": "Psrlw", "sra": "Psraw"}
TXT_RI = {"addi": "Paddiw", "slti": "Psltiw", "sltiu": "Psltiuw", "andi": "Pandiw", "ori": "Poriw", "xori": "Pxoriw",
          "slli": "Pslliw", "srli": "Psrliw", "srai": "Psraiw"}
TXT_BR = {"beq": "Pbeqw", "bne": "Pbnew", "blt": "Pbltw", "bltu": "Pbltuw", "bge": "Pbgew", "bgeu": "Pbgeuw"}
TXT_LD = {"lb": "Plb", "lbu": "Plbu", "lh": "Plh", "lhu": "Plhu", "lw": "Plw"}
TXT_ST = {"sb": "Psb", "sh": "Psh", "sw": "Psw"}
# le texte ne distingue pas lw de lw_a ni sw de sw_a : le recoupement les identifie
NORMALISE = {"Plw_a": "Plw", "Psw_a": "Psw"}

# ---------- lecture de l'AST (JSON de ccomp -sdump) ----------
def read_ast(path, with_data=True, fold_any=False):
    """fold_any : identifie Plw_a/Psw_a à Plw/Psw (le générateur : les simulations de T8Mem et T8Prod sont écrites pour Mint32)."""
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
        if k == "Ofslow": return ("O", v["Name"], int(v["Offset"]))
        sys.exit("argument non géré : %r" % (a,))
    funcs, datas = [], []
    nfolded = {}
    for f in prog["Functions"]:
        code = [(i["Mnemonic"], [conv(a) for a in i["Args"]]) for i in f["Fun Code"]]
        if fold_any:
            for k, (op, a) in enumerate(code):
                if op in NORMALISE:
                    code[k] = (NORMALISE[op], a); nfolded[op] = nfolded.get(op, 0) + 1
        funcs.append((f["Fun Name"], code))
    if nfolded:
        print("NOTE : %s replié(s) en Plw/Psw (accès Many32 sur un registre entier ; l'équivalence avec Mint32 n'est pas démontrée)" %
              ", ".join("%s x%d" % kv for kv in sorted(nfolded.items())))
    if with_data:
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

# ---------- lecture du texte .s (recoupement seulement) ----------
def read_text(path, with_data=True):
    DIRECTIVES_IGNOREES = (".option pic", ".option nopic", ".balign", ".text", ".cfi_startproc", ".cfi_endproc", ".type", ".size", ".globl")
    def imm(tok):
        if not re.fullmatch(r"-?\d+", tok):
            sys.exit("immédiat décimal attendu : " + tok)
        return ("I", int(tok))
    def lab(tok):
        m = re.fullmatch(r"\.L(\d+)", tok)
        if not m:
            sys.exit("étiquette .Lnnn attendue : " + tok)
        return ("L", int(m.group(1)))
    def symoff(tok):
        m = re.fullmatch(r"([A-Za-z_][\w.$]*)(?:\s*([+-])\s*(\d+))?", tok)
        if not m:
            sys.exit("symbole [+ décalage] attendu : " + tok)
        return m.group(1), (0 if m.group(2) is None else int(m.group(3)) * (1 if m.group(2) == "+" else -1))
    R = lambda t: ("R", parse_reg(t))
    funcs, datas = [], []
    section = cur = None
    latest_auipc = None
    jumptables = []          # (étiquette de table, étiquettes déclarées par la pseudo-instruction)
    tabledata = {}           # étiquette de table -> étiquettes lues dans les données
    curtable = None
    lines = [raw.strip() for raw in open(path, encoding="utf8").read().splitlines()]
    i = 0
    def memop(tok):
        m = re.fullmatch(r"(-?\d+)\((x\d+)\)", tok)
        if m:
            return R(m.group(2)), ("I", int(m.group(1)))
        m = re.fullmatch(r"%pcrel_lo\(1b\)\((x\d+)\)", tok)
        if m:
            if latest_auipc is None:
                sys.exit("%pcrel_lo sans auipc précédent : " + tok)
            return R(m.group(1)), ("O", latest_auipc[0], latest_auipc[1])
        sys.exit("opérande mémoire attendu ofs(xN) ou %pcrel_lo(1b)(xN) : " + tok)
    while i < len(lines):
        line = lines[i]; i += 1
        if not line:
            continue
        # pseudo-instruction Pbtbl : « # jumptable [ ... ] », six instructions, « # end pseudoinstr btbl »
        m = re.fullmatch(r"# jumptable \[ ((?:\.L\d+ )*)\]", line)
        if m:
            if cur is None or section != ".text":
                sys.exit("table de saut hors fonction : " + line)
            tbl = [int(x) for x in re.findall(r"\.L(\d+)", m.group(1))]
            body = [re.sub(r"\s+", " ", lines[i + k]) for k in range(7)]
            i += 7
            m1 = re.fullmatch(r"sll x6, (x\d+), 2", body[0])
            m2 = re.fullmatch(r"lla x31, \.L(\d+)", body[1])
            if not (m1 and m2 and body[2:] == ["add x6, x31, x6", "lw x6, 0(x6)", "add x6, x31, x6", "jr x6", "# end pseudoinstr btbl"]):
                sys.exit("expansion de table de saut inattendue : %r" % (body,))
            jumptables.append((int(m2.group(1)), tbl))
            cur.append(("Pbtbl", [R(m1.group(1))] + [("L", l) for l in tbl]))
            continue
        if line.startswith("#"):
            continue
        if line.startswith(".section"):
            section = ".rodata" if ".rodata" in line else ("note" if "note.GNU-stack" in line else line)
            continue
        if line == ".text":
            section = ".text"; continue
        if line.startswith(DIRECTIVES_IGNOREES):
            continue
        # données et tables hors du code
        if section != ".text":
            m = re.fullmatch(r"\.L(\d+):", line)
            if m:
                curtable = int(m.group(1)); tabledata[curtable] = []; continue
            m = re.fullmatch(r"\.long\s+\.L(\d+)\s*-\s*\.L(\d+)", line)
            if m and curtable is not None and int(m.group(2)) == curtable:
                tabledata[curtable].append(int(m.group(1))); continue
            m = re.fullmatch(r"([A-Za-z_][\w]*):", line)
            if m:
                curtable = None
                cur = []
                if with_data:
                    datas.append((m.group(1), cur))
                continue
            if not with_data:
                continue
            m = re.fullmatch(r"\.byte\s+(\d+)", line)
            if section == ".rodata" and m:
                cur.append(int(m.group(1))); continue
            sys.exit(("donnée non gérée : " if section == ".rodata" else "ligne hors section connue : ") + line)
        m = re.fullmatch(r"([A-Za-z_][\w]*):", line)
        if m:
            cur = []
            funcs.append((m.group(1), cur))
            continue
        m = re.fullmatch(r"\.L(\d+):", line)
        if m:
            cur.append(("Plabel", [("L", int(m.group(1)))])); continue
        m = re.fullmatch(r"\.cfi_adjust_cfa_offset\s+(-?\d+)", line)
        if m:
            cur.append(("Pcfi_adjust", [("I", int(m.group(1)))])); continue
        m = re.fullmatch(r"\.cfi_rel_offset\s+x(\d+),\s*(-?\d+)", line)
        if m:
            if m.group(1) != "1":
                sys.exit("cfi_rel_offset sur un registre autre que x1 : " + line)
            cur.append(("Pcfi_rel_offset", [("I", int(m.group(2)))])); continue
        m = re.fullmatch(r"1:\s*auipc\s+(x\d+),\s*%pcrel_hi\((.+)\)", line)
        if m:
            if cur is None:
                sys.exit("instruction hors fonction : " + line)
            latest_auipc = symoff(m.group(2).strip())
            cur.append(("Ploadsymbol_high", [R(m.group(1)), ("S", latest_auipc[0], latest_auipc[1])])); continue
        m = re.fullmatch(r"(\w+)\s*(.*)", line)
        if not m:
            sys.exit("ligne illisible : " + line)
        op, rest = m.group(1), [t.strip() for t in m.group(2).split(",")] if m.group(2) else []
        if cur is None:
            sys.exit("instruction hors fonction : " + line)
        n = len(rest)
        if op == "mv" and n == 2: t = ("Pmv", [R(rest[0]), R(rest[1])])
        elif op in TXT_RI and n == 3: t = (TXT_RI[op], [R(rest[0]), R(rest[1]), imm(rest[2])])
        elif op in TXT_R3 and n == 3: t = (TXT_R3[op], [R(rest[0]), R(rest[1]), R(rest[2])])
        elif op == "lui" and n == 2: t = ("Pluiw", [R(rest[0]), imm(rest[1])])
        elif op in TXT_LD and n == 2:
            r, o = memop(rest[1]); t = (TXT_LD[op], [R(rest[0]), r, o])
        elif op in TXT_ST and n == 2:
            r, o = memop(rest[1]); t = (TXT_ST[op], [R(rest[0]), r, o])
        elif op in TXT_BR and n == 3: t = (TXT_BR[op], [R(rest[0]), R(rest[1]), lab(rest[2])])
        elif op == "j" and n == 1: t = ("Pj_l", [lab(rest[0])])
        elif op == "tail" and n == 1: t = ("Pj_s", [("A", rest[0].replace("@plt", ""))])
        elif op == "call" and n == 1: t = ("Pjal_s", [("A", rest[0].replace("@plt", ""))])
        elif op == "jr" and n == 1: t = ("Pj_r", [R(rest[0])])
        elif op == "jalr" and n == 1: t = ("Pjal_r", [R(rest[0])])
        elif op in ("lla", "la") and n == 2:
            s, o = symoff(rest[1]); t = ("Ploadsymbol", [R(rest[0]), ("S", s, o)])
        elif op == "nop" and n == 0: t = ("Pnop", [])
        elif op == "fence" and n == 0: t = ("Pfence", [])
        else:
            sys.exit("instruction non gérée : " + line)
        cur.append(t)
    for lt, tbl in jumptables:
        if tabledata.get(lt) != tbl:
            sys.exit("table de saut .L%d : déclarée %r, données %r" % (lt, tbl, tabledata.get(lt)))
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

def cross_check(ast, txt, with_data=True):
    diffs = []
    (af, ad), (tf, td) = ast, txt
    adict = {n: [(NORMALISE.get(op, op), a) for op, a in code] for n, code in af}
    tdict = dict(tf)
    for n in sorted(set(adict) | set(tdict)):
        if n not in adict: diffs.append("fonction %s seulement dans le .s" % n); continue
        if n not in tdict: diffs.append("fonction %s seulement dans l'AST" % n); continue
        a, t = renumber_labels(adict[n]), renumber_labels(tdict[n])
        if len(a) != len(t): diffs.append("fonction %s : %d instructions dans l'AST, %d dans le .s" % (n, len(a), len(t)))
        for k, (x, y) in enumerate(zip(a, t)):
            if x != y: diffs.append("fonction %s, instruction %d : AST %r, .s %r" % (n, k, x, y))
    if with_data:
        ad_, td_ = dict(ad), dict(td)
        for n in sorted(set(ad_) | set(td_)):
            if ad_.get(n) != td_.get(n): diffs.append("donnée %s : AST %r, .s %r" % (n, ad_.get(n), td_.get(n)))
    return diffs
