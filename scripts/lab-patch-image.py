#!/usr/bin/env python3
"""Aizelin Lab, mode sécurité : copie une image (program0..3.hex) en remplaçant un mot.

Usage : lab-patch-image.py DOSSIER_IMAGE SORTIE ADRESSE ANCIEN NOUVEAU    (valeurs en hexadécimal)

Le mot à ADRESSE doit valoir ANCIEN (sinon refus : l'image n'est pas celle attendue).  L'image produite
n'est PAS l'image vérifiée (proofs/kernel/KImageWords.v) : elle sert seulement à montrer en simulation la
réaction du matériel et du noyau à un programme fautif.
"""
import os
import sys

RAM_BYTES = 1 << 15


def main():
    src, out, addr, old, new = sys.argv[1], sys.argv[2], int(sys.argv[3], 16), int(sys.argv[4], 16), int(sys.argv[5], 16)
    assert addr % 4 == 0 and addr < RAM_BYTES
    lanes = [open("%s/program%d.hex" % (src, k)).read().split() for k in range(4)]
    i = addr // 4
    cur = sum(int(lanes[k][i], 16) << (8 * k) for k in range(4))
    if cur != old:
        sys.exit("mot à %#x : %08x, attendu %08x" % (addr, cur, old))
    os.makedirs(out, exist_ok=True)
    for k in range(4):
        lanes[k][i] = "%02x" % ((new >> (8 * k)) & 0xFF)
        with open("%s/program%d.hex" % (out, k), "w", newline="\n") as f:
            f.write("\n".join(lanes[k]) + "\n")
    print("mot à %#x : %08x -> %08x, image écrite dans %s" % (addr, old, new, out))


if __name__ == "__main__":
    main()
