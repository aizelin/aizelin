#!/usr/bin/env python3
"""Moniteur RVFI en simulation : contrôle les retraits enregistrés par verif/lab/tb_lab.v (+rvfi) comme le feraient
les contrôles de riscv-formal sur un port RVFI (docs/c3-eqy/rvfi-evaluation.md, mise à jour du 2026-10-29), mais sur
une exécution simulée au lieu d'un contrôle borné : rien de formel, aucun outil téléchargé.

Usage : rvfi-check.py RVFI TRACE_BRUTE DOSSIER_IMAGE
  RVFI : lignes V et W écrites par le banc (+rvfi) ; TRACE_BRUTE : sa trace (+trace), dont on lit les requêtes du bus
  (lignes M) ; DOSSIER_IMAGE : program0..3.hex.

Contrôles, à chaque retrait dans l'ordre (sortie 1 au premier écart, avec les dix premiers) :
  - instruction : le mot de l'image à son adresse (rvfi_insn, rvfi_pc_rdata) ; rd retiré = champ rd (rvfi_rd_addr) ;
  - registres lus (rvfi_rs1_rdata, rvfi_rs2_rdata, contrôle « reg » de riscv-formal) : val1 et val2 de l'élément retiré
    égaux aux registres architecturaux, reconstitués à partir des écritures des retraits précédents (x0 = 0), pour
    les registres que l'instruction lit vraiment ; pour un rangement, val1 = rs2 ; pour un accès mémoire, l'adresse
    vaut rs1 plus l'immédiat (rvfi_mem_addr) ;
  - mémoire (rvfi_mem_wdata, _wmask, _addr) : chaque rangement retiré a sa requête d'écriture sur le bus (adresse,
    donnée, octets) et chaque chargement sa requête de lecture, depuis le retrait précédent ;
  - pc suivant (rvfi_pc_wdata, contrôles pc_fwd et pc_bwd) : la redirection w2d écrite pour ce pc depuis le retrait
    précédent, sinon la prédiction portée par l'élément ; elle doit être le pc du retrait suivant (traps et
    interruptions compris : commitPcP y écrit npcP, l'adresse du gestionnaire).
Une faute de fetch de la PMP (cause 1) est retirée comme l'instruction refusée (wbNm, entrée privilégiée, pour une
instruction « Nm » ; reqLdF ou reqStF pour un accès mémoire) : ses opérandes ont été lus au décodage et son pc suivant
est le gestionnaire, les mêmes contrôles s'y appliquent.  Les écritures de CSR ne sont pas suivies (pas de champ CSR
dans l'élément retiré).
"""
import sys

RAM_BYTES = 1 << 15
MASK = 0xFFFFFFFF


def sext(v, bits):
    return v - (1 << bits) if v >> (bits - 1) & 1 else v


def read_image(d):
    # comme scripts/lab-trace.py : une ligne par octet, voie k de chaque mot dans programk.hex ; les images de gen.py
    # s'arrêtent après le programme (le reste de la RAM vaut 0)
    ram = bytearray(RAM_BYTES)
    for k in range(4):
        lines = open("%s/program%d.hex" % (d, k)).read().split()
        assert len(lines) <= RAM_BYTES // 4, (k, len(lines))
        for i, l in enumerate(lines):
            ram[4 * i + k] = int(l, 16)
    return [int.from_bytes(ram[4 * i: 4 * i + 4], "little") for i in range(RAM_BYTES // 4)]


def main():
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    rvfi, raw, imgdir = sys.argv[1:4]
    words = read_image(imgdir)
    V, W = [], []
    for ln in open(rvfi):
        f = ln.split()
        if f and f[0] == "V":
            V.append(f)
        elif f and f[0] == "W":
            W.append((int(f[1]), int(f[2], 16), int(f[3], 16)))
    bus = []
    for ln in open(raw):
        f = ln.split()
        if f and f[0] == "M":
            bus.append((int(f[1]), f[2], int(f[3], 16), int(f[4], 16), int(f[5], 16)))
    regs = [0] * 32
    errors = []
    n = {"retraits": 0, "image": 0, "rd": 0, "rs1": 0, "rs2": 0, "adresses": 0, "bus": 0, "pc": 0, "redirections": 0}
    wi = bi = 0
    prev_cyc, expect_pc = 0, None
    for f in V:
        cyc, kind, pc, inst = int(f[1]), f[2], int(f[3], 16), int(f[4], 16)
        rd = None if f[5] == "-" else int(f[5])
        val = None if f[6] == "-" else int(f[6], 16)
        v1, v2, addr, be, pred = int(f[7], 16), int(f[8], 16), int(f[9], 16), int(f[10], 16), int(f[11], 16)
        n["retraits"] += 1
        err = lambda m: errors.append("cycle %d, pc %08x (%s %08x) : %s" % (cyc, pc, kind, inst, m))
        if expect_pc is not None:
            n["pc"] += 1
            if pc != expect_pc:
                err("pc suivant annoncé %08x, retrait suivant à %08x" % (expect_pc, pc))
        op, f3, rs1, rs2 = inst & 0x7F, (inst >> 12) & 7, (inst >> 15) & 31, (inst >> 20) & 31
        if pc < RAM_BYTES:
            n["image"] += 1
            if words[pc // 4] != inst:
                err("l'image contient %08x" % words[pc // 4])
        if rd is not None:
            n["rd"] += 1
            if rd != (inst >> 7) & 31:
                err("rd retiré %d, champ rd %d" % (rd, (inst >> 7) & 31))
        imm_i, imm_s = sext(inst >> 20, 12), sext(((inst >> 25) << 5) | ((inst >> 7) & 31), 12)
        if kind in "NZ":
            if op in (0x13, 0x33, 0x63, 0x67) or (op == 0x73 and f3 in (1, 2, 3)):
                n["rs1"] += 1
                if v1 != regs[rs1]:
                    err("rs1 = x%d lu %08x, registre architectural %08x" % (rs1, v1, regs[rs1]))
            if op in (0x33, 0x63):
                n["rs2"] += 1
                if v2 != regs[rs2]:
                    err("rs2 = x%d lu %08x, registre architectural %08x" % (rs2, v2, regs[rs2]))
        elif kind in "SG" and op == 0x23:
            n["rs2"] += 1
            if v1 != regs[rs2]:
                err("valeur rangée %08x, rs2 = x%d vaut %08x" % (v1, rs2, regs[rs2]))
            n["adresses"] += 1
            if addr != (regs[rs1] + imm_s) & MASK:
                err("adresse %08x, rs1 + imm = %08x" % (addr, (regs[rs1] + imm_s) & MASK))
        elif kind in "LlF" and op == 0x03:
            n["adresses"] += 1
            if addr != (regs[rs1] + imm_i) & MASK:
                err("adresse %08x, rs1 + imm = %08x" % (addr, (regs[rs1] + imm_i) & MASK))
        # requête sur le bus depuis le retrait précédent (le rangement est demandé par reqSt, le chargement par reqLd)
        if kind in "SLl":
            want = ("W", addr, v1, be) if kind == "S" else ("R", addr)
            while bi < len(bus) and bus[bi][0] <= prev_cyc:
                bi += 1
            j, hit = bi, False
            while j < len(bus) and bus[j][0] <= cyc:
                b = bus[j]
                if (b[1], b[2], b[3], b[4]) == want or (kind != "S" and (b[1], b[2]) == want):
                    hit = True
                    break
                j += 1
            n["bus"] += 1
            if not hit:
                err("aucune requête %s sur le bus depuis le cycle %d" % (want, prev_cyc))
        # pc suivant : redirection w2d écrite pour ce pc depuis le retrait précédent, sinon la prédiction
        while wi < len(W) and W[wi][0] <= prev_cyc:
            wi += 1
        nxt, j = pred, wi
        while j < len(W) and W[j][0] <= cyc:
            if W[j][1] == pc:
                nxt = W[j][2]
                n["redirections"] += 1
            j += 1
        expect_pc = nxt
        if kind in "NL" and rd:
            regs[rd] = val
        prev_cyc = cyc
    print("moniteur RVFI : %d retraits ; %d instructions comparées à l'image, %d rd, %d rs1 et %d rs2 comparés aux "
          "registres architecturaux, %d adresses, %d requêtes du bus, %d pc suivants (%d par redirection w2d)" %
          (n["retraits"], n["image"], n["rd"], n["rs1"], n["rs2"], n["adresses"], n["bus"], n["pc"], n["redirections"]))
    if errors:
        print("%d écarts, premiers :" % len(errors))
        for e in errors[:10]:
            print("  " + e)
        sys.exit(1)
    print("aucun écart")


if __name__ == "__main__":
    main()
