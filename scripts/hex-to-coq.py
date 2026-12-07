#!/usr/bin/env python3
"""Transcrit l'image système (program0..3.hex, une ligne par octet, quatre voies) en une liste de mots Coq.

Usage : hex-to-coq.py DOSSIER SORTIE.v          écrit la définition img_words (8192 mots de 32 bits, petit-boutiste)
        hex-to-coq.py DOSSIER --check FICHIER.v  vérifie que FICHIER.v contient exactement ces mots (sortie 0 si oui)

Le fichier produit est l'objet formel de proofs/kernel/KImageHex.v : la seule confiance accordée à ce script est
celle d'une transcription fidèle (un mot par ligne de quatre octets, dans l'ordre), que --check rejoue."""
import hashlib
import re
import sys

RAM_BYTES = 1 << 15  # image de 32 Kio ; 1 << 16 pour le jalon 6b (taille déduite de program0.hex par read_image)


def read_image(d):
    n = len(open("%s/program0.hex" % d, "rb").read().decode().split())
    assert n in (8192, 16384), "taille d'image inattendue : %d octets par voie" % n
    ram = bytearray(4 * n)
    digests = []
    for k in range(4):
        data = open("%s/program%d.hex" % (d, k), "rb").read()
        digests.append(hashlib.sha256(data).hexdigest()[:16])
        lines = data.decode().split()
        assert len(lines) == n, (k, len(lines))
        for i, l in enumerate(lines):
            ram[4 * i + k] = int(l, 16)
    return ram, digests


def words_of(ram):
    return [int.from_bytes(ram[4 * i: 4 * i + 4], "little") for i in range(len(ram) // 4)]


def render(words, digests):
    out = []
    out.append("(** * Image système réelle, transcrite de program0..3.hex par scripts/hex-to-coq.py — NE PAS ÉDITER.")
    out.append("")
    out.append("    [img_words] : les %d mots de 32 bits de la RAM" % len(words) + " (petit-boutiste, adresse 4·i pour le i-ième mot),")
    out.append("    tels que les écrit scripts/mk-image.py.  SHA-256 (16 premiers caractères) des quatre fichiers :")
    out.append("    program0.hex %s, program1.hex %s, program2.hex %s, program3.hex %s." % tuple(digests))
    out.append("    Contrôle : hex-to-coq.py DOSSIER --check proofs/kernel/KImageWords.v. *)")
    out.append("")
    out.append("From Stdlib Require Import ZArith List.")
    out.append("Import ListNotations.")
    out.append("Open Scope Z_scope.")
    out.append("")
    out.append("Definition img_words : list Z := [")
    for i in range(0, len(words), 8):
        chunk = words[i:i + 8]
        line = "  " + "; ".join("0x%08x" % w for w in chunk)
        if i + 8 < len(words):
            line += ";"
        out.append(line)
    out.append("].")
    out.append("")
    return "\n".join(out) + "\n"


def parse_coq(path):
    txt = open(path, encoding="utf-8").read()
    m = re.search(r"Definition img_words : list Z := \[(.*?)\]\.", txt, re.S)
    assert m, "img_words introuvable dans " + path
    return [int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]+)", m.group(1))]


def main():
    d = sys.argv[1]
    ram, digests = read_image(d)
    words = words_of(ram)
    if len(sys.argv) >= 4 and sys.argv[2] == "--check":
        got = parse_coq(sys.argv[3])
        if got != words:
            bad = [i for i in range(min(len(got), len(words))) if got[i] != words[i]][:3]
            print("DIFFÉRENCE : %s ne correspond pas à l'image de %s (longueurs %d / %d, premiers mots %s)"
                  % (sys.argv[3], d, len(got), len(words), bad))
            sys.exit(1)
        print("OK : %s = image de %s (%d mots)" % (sys.argv[3], d, len(words)))
        return
    open(sys.argv[2], "w", encoding="utf-8", newline="\n").write(render(words, digests))
    nz = sum(1 for w in words if w)
    print("écrit %s : %d mots dont %d non nuls" % (sys.argv[2], len(words), nz))


main()
