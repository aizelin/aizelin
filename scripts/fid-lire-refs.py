#!/usr/bin/env python3
"""Recoupement indépendant de l'afficheur relu en Rocq (T3, palier 18).

Relit les références SystemVerilog imprimées par FidPrint3 (`FID_SV=3 ./fid_gen.exe <dossier>`, un fichier fid_<règle>.v par
règle) avec un lexeur et une table de formes réécrits ICI d'après proofs/fid/FidRead.v, FidReadTable.v et FidReadDecl.v /
FidReadLine.v, sans rien en importer.  Ce n'est pas une preuve : c'est la confrontation du modèle Coq au texte réel.

Vérifie, pour chaque fichier :
  - toute ligne est d'un genre connu (module, input, output, `);`, assign, wire, endmodule) ; aucun commentaire ;
  - tout caractère est dans [A-Za-z0-9_$], dans l'ensemble des caractères de structure, ou un retour à la ligne ;
  - toute ligne `  wire` est reconnue par EXACTEMENT un modèle (ligne de nœud : 64 modèles ; ligne de constante : 2) ;
  - tous les arguments lus sont des identifiants (liste blanche) ;
  - les fils de nœud sont t0..t(N-1) dans l'ordre, les constantes tN.. consécutives, aucun nom déclaré deux fois ;
  - chaque argument est un nombre décimal ou un nom déjà déclaré (entrée ou fil antérieur).

Usage : scripts/fid-lire-refs.py <dossier des références> [--mutant K]
  --mutant K : retire la forme d'expression K de la table ; le contrôle DOIT alors échouer si la forme K est utilisée
               (contre-épreuve : un résultat « 0 ligne non reconnue » n'est pas vide).
Code de sortie 0 si tout est reconnu, 1 sinon."""
import sys, os, re, glob, collections

PUNCT_NOTE = "liste blanche des caractères d'identifiant : [0-9A-Za-z_$] ; tout autre caractère est un jeton à lui seul"


def is_wl(c):
    return c.isascii() and (c.isalnum() or c in "_$")


def lex(s):
    toks, cur = [], ""
    for c in s:
        if is_wl(c):
            cur += c
        else:
            if cur:
                toks.append(("I", cur)); cur = ""
            toks.append(("S", c))
    if cur:
        toks.append(("I", cur))
    return toks


def ident_b(s):
    return s != "" and all(is_wl(c) for c in s)


L = lambda s: ("L", s)
H = ("H",)
bin_ = lambda op: [H, L(op), H]

# Les 31 formes d'expression de FidReadTable.tbl (dans l'ordre)
TBL = [
    [L("!"), H], bin_(" && "), bin_(" || "), [L("~"), H], [L("-"), H],                      # 0-4
    bin_(" + "), bin_(" - "), bin_(" & "), bin_(" | "), bin_(" ^ "), bin_(" << "), bin_(" >> "),   # 5-11
    [L("$signed("), H, L(") >>> "), H],                                                       # 12
    [L("{"), H, L(", "), H, L("}")], [L("{"), H, L("}")], [L("{}")],                          # 13-15
    [H, L("["), H, L(":"), H, L("]")],                                                         # 16
    [L("{"), H, L("'b0, "), H, L("}")],                                                        # 17
    [L("{{"), H, L("{"), H, L("["), H, L(":"), H, L("]}}, "), H, L("}")],                     # 18
    [H, L("["), H, L(" * "), H, L(" +: "), H, L("]")],                                         # 19
    [L("("), H, L(" & ~({"), H, L("'b0, {"), H, L("{1'b1}}} << ("), H, L(" * "), H,
     L("))) | ({"), H, L("'b0, "), H, L("} << ("), H, L(" * "), H, L("))")],                  # 20
    [H, L(" ? "), H, L(" : "), H],                                                             # 21
    [L("1'b1")], bin_(" == "), bin_(" < "),                                                    # 22-24
    [L("$signed("), H, L(") < $signed("), H, L(")")],                                          # 25
    bin_(" * "), bin_(" / "), bin_(" % "),                                                     # 26-28
    [L("$signed("), H, L(") / $signed("), H, L(")")],                                          # 29
    [L("$signed("), H, L(") % $signed("), H, L(")")],                                          # 30
]
assert len(TBL) == 31


def snoc_semi(t):
    if not t:
        return [L(";")]
    if len(t) == 1 and t[0][0] == "L":
        return [L(t[0][1] + ";")]
    return [t[0]] + snoc_semi(t[1:])


H1 = [L("  wire "), H, L(" = ")]
H2 = [L("  wire ["), H, L(":0] "), H, L(" = ")]
LTMPL = [H, L("'"), H]


def tables(mutant=None):
    rtbl = [None if i == mutant else t for i, t in enumerate(TBL)] + [[H]]     # 32 : la copie d'un identifiant en dernier
    dtbl = [(h + snoc_semi(t)) if t is not None else None for h in (H1, H2) for t in rtbl]
    ltbl = [h + snoc_semi(LTMPL) for h in (H1, H2)]
    return dtbl, ltbl


def matchp(t, toks):
    pos, args = 0, []
    for it in t:
        if it[0] == "L":
            lt = lex(it[1])
            if toks[pos:pos + len(lt)] != lt:
                return None
            pos += len(lt)
        else:
            if pos >= len(toks) or toks[pos][0] != "I":
                return None
            args.append(toks[pos][1]); pos += 1
    return args if pos == len(toks) else None


def full_matches(T, toks):
    out = []
    for i, t in enumerate(T):
        if t is None:
            continue
        a = matchp(t, toks)
        if a is not None:
            out.append((i, a))
    return out


def main(argv):
    mutant = None
    if "--mutant" in argv:
        k = argv.index("--mutant"); mutant = int(argv[k + 1]); del argv[k:k + 2]
    if len(argv) != 2:
        print(__doc__); return 2
    files = sorted(glob.glob(os.path.join(argv[1], "fid_*.v")))
    if not files:
        print("aucune référence dans", argv[1]); return 1
    dtbl, ltbl = tables(mutant)
    errs, kinds, forms = [], collections.Counter(), collections.Counter()
    nlit = collections.Counter()
    in_re = re.compile(r"^  input wire (\[\d+:0\] )?([A-Za-z0-9_$]+),?$")
    out_re = re.compile(r"^  output wire (\[\d+:0\] )?([A-Za-z0-9_$]+),?$")
    asg_re = re.compile(r"^  assign ([A-Za-z0-9_$]+) = ([A-Za-z0-9_$]*);$")
    for fp in files:
        base = os.path.basename(fp)
        text = open(fp, encoding="ascii", newline="").read()
        for c in text:
            if not (is_wl(c) or c == "\n" or c in " []{}(),:?!&|^~+-<>=*/%;'"):
                errs.append((base, 0, "caractère inattendu %r" % c)); break
        lines = text.split("\n")
        if lines[-1] != "":
            errs.append((base, 0, "pas de retour à la ligne final"))
        lines = lines[:-1]
        declared, nodes, consts = set(), [], []
        for ln, line in enumerate(lines, 1):
            if line.startswith("module fid_"):
                kinds["module"] += 1
            elif line == ");":
                kinds["fin des ports"] += 1
            elif line == "endmodule":
                kinds["endmodule"] += 1
            elif line.startswith("  input wire "):
                m = in_re.match(line); kinds["input"] += 1
                if not m: errs.append((base, ln, "ligne input illisible : " + line))
                else: declared.add(m.group(2))
            elif line.startswith("  output wire "):
                m = out_re.match(line); kinds["output"] += 1
                if not m: errs.append((base, ln, "ligne output illisible : " + line))
            elif line.startswith("  assign "):
                m = asg_re.match(line); kinds["assign"] += 1
                if not m: errs.append((base, ln, "ligne assign illisible : " + line))
            elif line.startswith("  wire "):
                toks = lex(line)
                fd, fl = full_matches(dtbl, toks), full_matches(ltbl, toks)
                if len(fd) + len(fl) != 1:
                    errs.append((base, ln, "ligne wire reconnue par %d modèle(s) : %s" % (len(fd) + len(fl), line)))
                    continue
                if fd:
                    idx, args = fd[0]
                    hl = 1 if idx < 32 else 2
                    forms[(idx // 32, idx % 32)] += 1
                    kinds["wire (nœud)"] += 1; target = nodes
                else:
                    idx, args = fl[0]
                    hl = 1 if idx == 0 else 2
                    nlit[idx] += 1
                    kinds["wire (constante)"] += 1; target = consts
                name = args[hl - 1]
                for j, a in enumerate(args):
                    if not ident_b(a):
                        errs.append((base, ln, "argument non identifiant %r" % a))
                    elif target is consts and j == hl + 1:        # « h<hex> » : valeur de la constante
                        if not re.fullmatch(r"h[0-9a-f]+", a):
                            errs.append((base, ln, "valeur de constante illisible %r" % a))
                    elif not (a.isdigit() or a in declared or a == name):
                        errs.append((base, ln, "nom %r utilisé sans déclaration antérieure : %s" % (a, line)))
                if name in declared:
                    errs.append((base, ln, "nom déclaré deux fois : " + name))
                declared.add(name); target.append((ln, name))
            else:
                kinds["autre"] += 1
                errs.append((base, ln, "ligne inconnue : " + line))
        N = len(nodes)
        if [n for _, n in nodes] != ["t%d" % i for i in range(N)]:
            errs.append((base, 0, "fils de nœud non consécutifs t0..t%d" % (N - 1)))
        if [n for _, n in consts] != ["t%d" % (N + i) for i in range(len(consts))]:
            errs.append((base, 0, "constantes non consécutives à partir de t%d" % N))
    print("fichiers : %d" % len(files))
    for k, v in sorted(kinds.items()):
        print("  %-18s %7d" % (k, v))
    print("lignes de nœud par (classe de largeur, forme) : %d couples utilisés, %d formes distinctes"
          % (len(forms), len({f for (_, f) in forms})))
    print("lignes de constante : largeur 1 : %d, largeur > 1 : %d" % (nlit[0], nlit[1]))
    print("erreurs : %d" % len(errs))
    for e in errs[:40]:
        print("  ", e)
    if mutant is not None:
        print("(mutant : forme %d retirée de la table ; %s)" % (mutant, "ÉCHEC attendu obtenu" if errs else "AUCUN échec : contrôle vide !"))
    return 1 if errs else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
