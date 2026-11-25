#!/usr/bin/env python3
"""Assemble l'image mémoire du système (RAM de 2^13 mots) et écrit program0..3.hex (une ligne par
octet, quatre voies) comme attendu par system.v.

Usage : mk-image.py DOSSIER_COQ BOOT.bin PRODUCER.bin CONSUMER.bin SORTIE
  DOSSIER_COQ contient entry.txt exit.txt tramp.txt kernel.txt snip.txt consts.txt (écrits par KImage.v).
        mk-image.py --n3 KImageWords.v IDLE.bin SORTIE
  Essai à trois processus (cadrage du projet 7, docs/n-processus-cadrage.md §5) : repart de l'image à deux
  processus (noyau, amorce, programmes pris tels quels), porte `np` à 3 et ajoute un processus 2 (IDLE.bin à 0x1C00,
  pile [0x6000, 0x7000), routine PMP à 0x7C0, domaine 2 ; la routine du processus 1 débute son RW à 0x7000 ;
  domaine 2 sans endpoint).  Aucun fichier Coq n'est lu ni recompilé.
"""
import re
import struct
import sys

RAM_BYTES = 1 << 15
ENTRY, EXIT_, TRAMP, KBASE = 0x100, 0x1A8, 0x250, 0x280
CUR, CBASE, QBASE, TDOM, TSRC, TDST = 0x800, 0x840, 0xA00, 0xA40, 0xA50, 0xA60
KSP, NP, NE, CAP = 0x1800, 2, 2, 4
PARTS = [0x2000, 0x3000]          # points d'entrée des processus 0 et 1
SNIP = [0x60, 0x9C]              # routine de réglage PMP de chaque processus (KernelPmpSnip.v), mot 0 du contexte
PART_TOP = [0x6000, 0x8000]


def words(path):
    txt = open(path).read()
    m = re.search(r"\[(.*)\]", txt, re.S)
    return [int(x) for x in m.group(1).replace("\n", " ").split(";")]


N3_ENTRY, N3_TOP, N3_SNIP = 0x1C00, 0x7000, 0x7C0


def li(rd, v):
    """lui (+ addi) chargeant v (32 bits) dans le registre rd."""
    v &= 0xFFFFFFFF
    lo = v & 0xFFF
    if lo >= 0x800:
        lo -= 0x1000
    hi = ((v - lo) & 0xFFFFFFFF) >> 12
    ws = [(hi << 12) | (rd << 7) | 0x37]
    if lo:
        ws.append(((lo & 0xFFF) << 20) | (rd << 15) | (rd << 7) | 0x13)
    return ws


def csrw(csr, rs):
    return [(csr << 20) | (rs << 15) | (1 << 12) | 0x73]


def snip3():
    """Routine PMP du processus 2 : e1 TOR R-X [0x1C00, 0x1E00), e3 TOR RW [0x6000, 0x7000), e0 et e2 éteintes."""
    adr = [0x1C00 >> 2, 0x1E00 >> 2, 0x6000 >> 2, 0x7000 >> 2]
    ws = []
    for i, a in enumerate(adr):
        ws += li(5, a) + csrw(0x3B0 + i, 5)
    ws += li(5, 0x0B000D00) + csrw(0x3A0, 5)
    ws += [0x00008067]                      # jalr x0, 0(ra)
    return ws


def retarget_snip1(ram, base, old=0x1800, new=0x1C00):
    """Dans la routine du processus 1, pmpaddr2 passe de 0x1800 à 0x1C00 (mots : le RW du consommateur commence à
    0x7000 au lieu de 0x6000) ; seule l'immédiate de l'addi change, la longueur reste la même."""
    t, last = 0, None
    for i in range(15):
        w = struct.unpack("<I", ram[base + 4 * i:base + 4 * i + 4])[0]
        op = w & 0x7F
        if op == 0x37:
            t = w & 0xFFFFF000
        elif op == 0x13:
            imm = (w >> 20) - 0x1000 if w >> 31 else w >> 20
            t, last = (t + imm) & 0xFFFFFFFF, (i, imm, w)
        elif op == 0x73 and (w >> 20) == 0x3B2:
            assert t == old and last, (hex(t), "pmpaddr2 du processus 1 inattendu")
            i0, imm, w0 = last
            nw = (w0 & 0xFFFFF) | (((imm + new - old) & 0xFFF) << 20)
            ram[base + 4 * i0:base + 4 * i0 + 4] = struct.pack("<I", nw)
            return
    raise AssertionError("pmpaddr2 absent de la routine du processus 1")


def main_n3(wordsp, idlep, out):
    txt = open(wordsp).read()
    m = re.search(r"img_words : list Z := \[(.*?)\]\.", txt, re.S)
    ws = [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", m.group(1))]
    assert len(ws) == RAM_BYTES // 4
    ram = bytearray(RAM_BYTES)
    for i, w in enumerate(ws):
        ram[4 * i:4 * i + 4] = struct.pack("<I", w)
    NP3 = 3
    def put(addr, data):
        assert not any(ram[addr:addr + len(data)]), "recouvrement à %#x" % addr
        ram[addr:addr + len(data)] = data
    def putw(addr, ws_):
        ram[addr:addr + 4 * len(ws_)] = b"".join(struct.pack("<I", w & 0xFFFFFFFF) for w in ws_)
    retarget_snip1(ram, SNIP[1])
    idle = open(idlep, "rb").read()
    assert len(idle) <= 0x200
    put(N3_ENTRY, idle)
    sn = snip3()
    assert N3_SNIP + 4 * len(sn) <= CUR, (len(sn), "la routine 2 doit tenir sous 0x800")
    put(N3_SNIP, b"".join(struct.pack("<I", w) for w in sn))
    putw(CUR, [0, NP3])
    ctx = [[0] * 36 for _ in range(NP3)]
    ent, snp, top = PARTS + [N3_ENTRY], SNIP + [N3_SNIP], PART_TOP + [N3_TOP]
    for p in range(NP3):
        ctx[p][32], ctx[p][0], ctx[p][2], ctx[p][35] = ent[p], snp[p], top[p], KSP
    exp = [w for c in ctx[:2] for w in c]
    got = struct.unpack("<%dI" % len(exp), bytes(ram[CBASE:CBASE + 4 * len(exp)]))
    assert list(got) == [w & 0xFFFFFFFF for w in exp], "contextes initiaux différents de l'image à deux processus"
    putw(CBASE + 4 * 72, ctx[2])
    assert CBASE + 144 * NP3 <= QBASE
    putw(TDOM, [0, 1, 2]); putw(TSRC, [0, 1]); putw(TDST, [1, 0])
    for k in range(4):
        with open("%s/program%d.hex" % (out, k), "w") as f:
            for i in range(0, RAM_BYTES, 4):
                f.write("%02x\n" % ram[i + k])
    print("image à trois processus : processus 2 à %#x (%d octets), routine PMP à %#x (%d mots)" % (
        N3_ENTRY, len(idle), N3_SNIP, len(sn)))


def main():
    if sys.argv[1] == "--n3":
        return main_n3(*sys.argv[2:5])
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

    entry, exit_, tramp, kern, snip = (words(d + "/%s.txt" % n) for n in ("entry", "exit", "tramp", "kernel", "snip"))
    assert ENTRY + 4 * len(entry) == EXIT_, (len(entry), "exit_prog_a0 doit suivre entry_prog")
    assert EXIT_ + 4 * len(exit_) <= TRAMP
    assert TRAMP + 4 * len(tramp) <= KBASE
    assert KBASE + 4 * len(kern) <= CUR
    putw(ENTRY, entry); putw(EXIT_, exit_); putw(TRAMP, tramp); putw(KBASE, kern)
    boot = open(bootp, "rb").read(); assert len(boot) <= SNIP[0]
    assert len(snip) == 30 and SNIP[0] + 4 * 15 == SNIP[1] and SNIP[1] + 4 * 15 <= ENTRY
    putw(SNIP[0], snip)
    put(0, boot)
    # données du noyau
    putw(CUR, [0, NP])
    ctx = [[0] * 36 for _ in range(NP)]
    for p in range(NP):
        ctx[p][32] = PARTS[p]       # mepc : point d'entrée
        ctx[p][0] = SNIP[p]         # adresse de la routine PMP du processus (appelée par trap_exit)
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
