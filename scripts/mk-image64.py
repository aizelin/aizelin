#!/usr/bin/env python3
"""Jalon 6b : image de 64 Kio = moitié basse (32 Kio) de proofs/kernel/KImageWords.v (image 32 Kio du noyau)
+ moitié haute (0x8000..0xFFFF) de l'image de démarrage sécurisé du jalon 6a (build/image.bin du dépôt secure-boot).
Écrit program0..3.hex (une ligne par octet, 16384 lignes par voie) dans DOSSIER.
Usage : mk-image64.py KImageWords.v image6a.bin DOSSIER
La moitié haute n'est pas signée pour ce noyau : seule sa présence compte pour les preuves (octets arbitraires, décision D3 de 6a)."""
import re, sys, os
txt = open(sys.argv[1], encoding="utf-8").read()
m = re.search(r"Definition img_words : list Z := \[(.*?)\]\.", txt, re.S)
words = [int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]+)", m.group(1))]
assert len(words) == 8192, len(words)
low = b"".join(w.to_bytes(4, "little") for w in words)
up = open(sys.argv[2], "rb").read()
assert len(up) == 65536
ram = low + up[0x8000:]
os.makedirs(sys.argv[3], exist_ok=True)
for k in range(4):
    with open("%s/program%d.hex" % (sys.argv[3], k), "w", newline="\n") as f:
        for i in range(len(ram) // 4):
            f.write("%02x\n" % ram[4 * i + k])
print("image 64 Kio écrite dans", sys.argv[3], ": octets non nuls au-dessus de 0x8000 :", sum(1 for b in up[0x8000:] if b))
