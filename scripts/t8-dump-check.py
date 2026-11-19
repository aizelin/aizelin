#!/usr/bin/env python3
"""T8 : contrôle de couverture du dumper (patches/compcert/0001-riscv-asmtojson.patch) sur un programme C quelconque.

Compare, fonction par fonction, le JSON de `ccomp -sdump` (AST de l'Asm après Asmexpand) et le texte .s imprimé par
TargetPrinter.ml (mêmes instructions, mêmes registres, mêmes immédiats, mêmes symboles, mêmes décalages, mêmes tables de
saut ; étiquettes à renumérotation près ; `lw`/`lw_a` et `sw`/`sw_a` identifiés).  Échec (code 3) à la moindre différence,
et (code 4) si le dump contient « Unsupported » : un constructeur entier que le dumper ne sait pas écrire.
Les données ne sont pas comparées ici (le générateur t8-asm-to-coq.py les contrôle pour ses deux programmes).

Usage : t8-dump-check.py PROG.json PROG.s [--constructors FICHIER]
  --constructors : ajoute à FICHIER les constructeurs rencontrés (un par ligne), pour la liste de couverture."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from t8_asmread import read_ast, read_text, cross_check

args = sys.argv[1:]
out = None
if "--constructors" in args:
    i = args.index("--constructors"); out = args[i + 1]; del args[i:i + 2]
json_path, text_path = args
ast = read_ast(json_path, with_data=False)
txt = read_text(text_path, with_data=False)
diffs = cross_check(ast, txt, with_data=False)
for d in diffs:
    print("DIFF " + d)
seen = sorted({op for _, code in ast[0] for op, _ in code})
n = sum(len(code) for _, code in ast[0])
if out:
    with open(out, "a", encoding="utf8") as f:
        f.write("\n".join(seen) + "\n")
if diffs:
    sys.exit(3)
if "Unsupported" in seen:
    print("Unsupported dans %s" % json_path)
    sys.exit(4)
print("%s : %d fonction(s), %d instructions, %d constructeurs, identiques" % (os.path.basename(json_path), len(ast[0]), n, len(seen)))
