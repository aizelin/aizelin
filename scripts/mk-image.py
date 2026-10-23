#!/usr/bin/env python3
"""Assemble l'image mémoire du système (RAM de 2^13 mots) et écrit program0..3.hex (une ligne par
octet, quatre voies) comme attendu par system.v.

Usage : mk-image.py DOSSIER_COQ BOOT.bin PRODUCER.bin CONSUMER.bin SORTIE
  DOSSIER_COQ contient entry.txt exit.txt tramp.txt kernel.txt consts.txt (écrits par KImage.v).
"""
import re
import struct
import sys

RAM_BYTES = 1 << 15
ENTRY, EXIT_, TRAMP, KBASE = 0x100, 0x1A8, 0x250, 0x280
CUR, CBASE, QBASE, TDOM, TSRC, TDST = 0x800, 0x840, 0xA00, 0xA40, 0xA50, 0xA60
KSP, NP, NE, CAP = 0x1800, 2, 2, 4
PARTS = [0x2000, 0x3000]          # points d'entrée des processus 0 et 1
CFG = [0x080B0D08, 0x0B080D08]    # pmpcfg0 de chaque processus (cfgP0, cfgP1 de KernelPmpProc.v), mot 0 du contexte
PART_TOP = [0x6000, 0x8000]


def words(path):
    txt = open(path).read()
    m = re.search(r"\[(.*)\]", txt, re.S)
    return [int(x) for x in m.group(1).replace("\n", " ").split(";")]


def main():
    d, bootp, prodp, consp, out = sys.argv[1:6]
    consts = open(d + "/consts.txt").read()
    nums = [int(x) for x in re.findall(r"-?\d+", consts)]
    assert nums[:3] == [ENTRY, TRAMP, KBASE], ("constantes de KImage.v différentes", nums)
    ktrap = KBASE + nums[3]
    ram = bytearray(RAM_BYTES)

    def put(addr, data):
        assert addr + len(data) <= RAM_BYTES
        assert not any(ram[addr:addr + len(data)]), "recouvrement à %#x" % addr
        ram[addr:addr + len(data)] = data

    def putw(addr, ws):
        put(addr, b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in ws))

    entry, exit_, tramp, kern = (words(d + "/%s.txt" % n) for n in ("entry", "exit", "tramp", "kernel"))
    assert ENTRY + 4 * len(entry) == EXIT_, (len(entry), "exit_prog_a0 doit suivre entry_prog")
    assert EXIT_ + 4 * len(exit_) <= TRAMP
    assert TRAMP + 4 * len(tramp) <= KBASE
    assert KBASE + 4 * len(kern) <= CUR
    putw(ENTRY, entry); putw(EXIT_, exit_); putw(TRAMP, tramp); putw(KBASE, kern)
    boot = open(bootp, "rb").read(); assert len(boot) <= ENTRY
    put(0, boot)
    # données du noyau
    putw(CUR, [0, NP])
    ctx = [[0] * 36 for _ in range(NP)]
    for p in range(NP):
        ctx[p][32] = PARTS[p]       # mepc : point d'entrée
        ctx[p][0] = CFG[p]          # pmpcfg0 du processus (écrit par trap_exit)
        ctx[p][2] = PART_TOP[p]     # sp utilisateur initial (crt0 le recalcule)
        ctx[p][35] = KSP            # pile du noyau
    putw(CBASE, [w for c in ctx for w in c])
    putw(QBASE, [0] * (NE * (CAP + 1)))
    putw(TDOM, [0, 1]); putw(TSRC, [0, 1]); putw(TDST, [1, 0])
    # arguments de kernel_trap, rangés au sommet de la pile du noyau
    putw(KSP, [CUR, CBASE, QBASE, TDOM, TSRC, TDST, NE, CAP])
    # programmes utilisateur
    put(PARTS[0], open(prodp, "rb").read()); put(PARTS[1], open(consp, "rb").read())
    for k in range(4):
        with open("%s/program%d.hex" % (out, k), "w") as f:
            for i in range(0, RAM_BYTES, 4):
                f.write("%02x\n" % ram[i + k])
    print("image : noyau %d mots, entry %d, exit %d, tramp %d ; kernel_trap à %#x" % (
        len(kern), len(entry), len(exit_), len(tramp), ktrap))


main()
