#!/usr/bin/env python3
"""Interruption du minuteur sur l'image réelle du noyau (docs/irq-noninterference-cadrage.md §1).

Usage : irq-noyau.py image DOSSIER      écrit program0..3.hex : l'image de proofs/kernel/KImageWords.v, avec boot.s
                                         modifié (PATCH) : mie.MTIE = 1 et mstatus.MPIE = 1 avant le mret
        irq-noyau.py analyse TRACE      lit la trace brute du banc (lignes R) et relève, pour chaque interruption prise
                                         en mode utilisateur, l'instruction interrompue et la reprise du processus

Ce n'est PAS l'image vérifiée : un seul changement, dans boot.s (saut à 0xd8, où sont écrits li t0,0x80 ; csrw mie ;
csrw mstatus ; mret, dans le vide laissé après les routines PMP).  Le noyau, les stubs et les processus sont inchangés."""
import re
import sys

PATCH = {0x54: 0x0840006F,   # jal x0, 0xd8 (à la place de csrw mstatus, zero)
         0xD8: 0x08000293,   # addi t0, x0, 0x80
         0xDC: 0x30429073,   # csrw mie, t0      (MTIE)
         0xE0: 0x30029073,   # csrw mstatus, t0  (MPIE : MIE = 1 après mret, mode U)
         0xE4: 0x30200073}   # mret


def words(path):
    t = open(path, encoding="utf-8").read()
    m = re.search(r"Definition img_words : list Z := \[(.*?)\]\.", t, re.S)
    return [int(x, 16) for x in re.findall(r"0x([0-9a-fA-F]+)", m.group(1))]


def image(d):
    root = __file__.rsplit("/scripts/", 1)[0]
    w = words(root + "/proofs/kernel/KImageWords.v")
    assert w[0x54 // 4] == 0x30001073 and all(w[a // 4] == 0 for a in (0xD8, 0xDC, 0xE0, 0xE4))
    for a, v in PATCH.items():
        w[a // 4] = v
    for k in range(4):
        with open("%s/program%d.hex" % (d, k), "w") as f:
            for x in w:
                f.write("%02x\n" % ((x >> (8 * k)) & 0xFF))


def analyse(path):
    R = []
    for ln in open(path, encoding="utf-8"):
        if ln.startswith("R "):
            R.append(ln.split())
    n = 0
    for k, f in enumerate(R):
        if int(f[3], 16) != 0x100 or k == 0:
            continue
        cause = mepc = None
        for q in range(k, min(len(R), k + 64)):
            w = int(R[q][4], 16)
            if R[q][5] == "-":
                continue
            if w & 0xFFFFF07F == 0x34202073 and cause is None:
                cause = int(R[q][6], 16)
            if w & 0xFFFFF07F == 0x34102073 and mepc is None:
                mepc = int(R[q][6], 16)
        if cause is None or mepc is None:
            continue
        # reprise : premier retrait ensuite dans la même page de 4 Kio que mepc (le même processus)
        resume = None
        for q in range(k, len(R)):
            p2 = int(R[q][3], 16)
            if p2 >> 12 == mepc >> 12:
                resume = (R[q][1], p2)
                break
        n += 1
        kind = "interruption" if cause >> 31 else "trap cause %d" % cause
        print("%3d cycle %s : %s, mepc 0x%x, reprise 0x%x (cycle %s)%s"
              % (n, f[1], kind, mepc, resume[1] if resume else 0, resume[0] if resume else "-",
                 "  <- instruction interrompue sautée" if cause >> 31 and resume and resume[1] == mepc + 4 else ""))
    return 0


if __name__ == "__main__":
    if sys.argv[1] == "image":
        image(sys.argv[2])
    else:
        sys.exit(analyse(sys.argv[2]))
