#!/usr/bin/env python3
"""Produit le fichier Coq de données du validateur (proofs/user/Validate.v) pour un programme lié.

Aucune interprétation sémantique ici : on découpe les lignes de l'assembleur en étiquettes et
instructions (opérandes en chaînes brutes), on regroupe l'image binaire en mots de 32 bits et on
recopie la table des symboles de `nm`.  Le contrôle lui-même est fait par Coq.

Usage : mk-validate-data.py NOM BASE IMAGE.bin NM.txt OBJ:SYMBOLE_DE_DEPART:FICHIER.s ... > NomData.v
"""
import re
import struct
import sys


def coq_str(s):
    return '"' + s.replace('"', '""') + '"'


def split_ops(s):
    ops, cur, depth = [], "", 0
    for ch in s:
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        if ch == "," and depth == 0:
            ops.append(cur.strip())
            cur = ""
        else:
            cur += ch
    if cur.strip():
        ops.append(cur.strip())
    return ops


def items_of_asm(path):
    out, code = [], True
    for raw in open(path, encoding="utf-8"):
        line = raw.split("#", 1)[0].strip()
        if not line:
            continue
        m = re.match(r"^([A-Za-z_.$][\w.$]*):\s*(.*)$", line)
        if m:
            if code:
                out.append("Lbl " + coq_str(m.group(1)))
            line = m.group(2).strip()
            if not line:
                continue
        if line.startswith("."):
            d = line.split()[0]
            if d == ".text":
                code = True
            elif d == ".section":
                code = line.split()[1].startswith(".text")
            elif d in (".data", ".bss"):
                code = False
            continue
        if not code:
            continue
        parts = line.split(None, 1)
        ops = split_ops(parts[1]) if len(parts) > 1 else []
        out.append("Ins %s [%s]" % (coq_str(parts[0]), "; ".join(coq_str(o) for o in ops)))
    return out


def main():
    name, base, binp, nmp = sys.argv[1], int(sys.argv[2], 0), sys.argv[3], sys.argv[4]
    objs = [a.split(":", 2) for a in sys.argv[5:]]
    data = open(binp, "rb").read()
    data += b"\0" * (-len(data) % 4)
    words = struct.unpack("<%dI" % (len(data) // 4), data)
    syms = []
    for line in open(nmp):
        f = line.split()
        if len(f) == 3 and re.fullmatch(r"[0-9a-fA-F]+", f[0]):
            syms.append((f[2], int(f[0], 16)))
    print("(* Généré par scripts/mk-validate-data.py : ne pas éditer. *)")
    print("From Stdlib Require Import ZArith List String.\nImport ListNotations.")
    print("Require Import Validate.\nOpen Scope Z_scope. Open Scope string_scope.\n")
    print("Definition %s_base : Z := %d." % (name, base))
    print("Definition %s_words : list Z := [%s]." % (name, "; ".join(map(str, words))))
    print("Definition %s_syms : list (string * Z) := [%s]." % (
        name, "; ".join("(%s, %d)" % (coq_str(s), a) for s, a in syms)))
    for obj, start, path in objs:
        print("Definition %s_%s_items : list item := [%s]." % (name, obj, ";\n  ".join(items_of_asm(path))))
        print("Eval vm_compute in validate_diag (mk_fetch %s_base %s_words) %s_syms %s_%s_items %s."
              % (name, name, name, name, obj, coq_str(start)))
        print("Lemma %s_%s_ok : validate (mk_fetch %s_base %s_words) %s_syms %s_%s_items %s = true."
              % (name, obj, name, name, name, name, obj, coq_str(start)))
        print("Proof. vm_compute. reflexivity. Qed.\n")


main()
