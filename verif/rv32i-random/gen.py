#!/usr/bin/env python3
"""Test différentiel RV32I : générateur de programmes aléatoires + interpréteur de référence.

Génère un programme aléatoire (sans boucle : sauts en avant seulement), l'écrit sous forme des
quatre fichiers `program{0..3}.hex` attendus par `system.v` (un fichier par octet d'un mot,
petit-boutiste), exécute le même programme avec un interpréteur RV32I écrit ici (indépendant de
Kami, de riscv-coq et de Bluespec) et écrit la mémoire finale attendue.

Le programme :
  1. met des valeurs aléatoires dans x1..x30 (LUI + ADDI) ; x31 = base de la zone de données ;
  2. exécute N instructions aléatoires (LUI, AUIPC, OP-IMM, OP, chargements, rangements alignés,
     branches, JAL, JALR, ces derniers toujours vers l'avant) ;
  3. range x1..x31 puis un marqueur à RESULT_BASE, et boucle sur place (`jal x0, 0`).
Instructions M (MUL, MULH, MULHSU, MULHU, DIV, DIVU, REM, REMU) incluses, avec des valeurs initiales
choisies pour atteindre les cas limites (division par zéro, MIN / -1).
Avec GEN_CSR=1 (J3b/A1.3) : instructions Zicsr (CSRRW/S/C et variantes immédiates) sur les cinq CSR
du cœur (mscratch, mtvec, mepc, mcause, mtval), avec rd quelconque ou x0 ; les cinq CSR sont lues et
rangées à RESULT_BASE + 4*32.. avant le marqueur.
Avec GEN_TRAP=1 (J3b/A2.1) : ecall, ebreak, mot nul (instruction illégale), accès aux CSR particulières (isa-conf : CSR
inexistantes et écriture d'une CSR en lecture seule = trap de cause 2 ; CSR existantes sans registre lues 0) ; mtvec
pointe sur un gestionnaire (mepc += 4 ; mret) placé à 0xF00.
Avec GEN_TRAP=1 (J3b/A2.3), instructions illégales générales (mots aléatoires, encodages valides altérés :
OP/OP-IMM à funct7 faux, JALR à funct3 non nul, MISC-MEM à funct3 autre que 0 et 1, SYSTEM à funct3 = 4 ou à champs faux,
opcodes inexistants) : trap de cause 2, mtval = le mot (ses 16 bits bas si ses deux bits bas ne valent pas 11 : codage
d'une instruction de 16 bits, isa-conf) ; fence et fence.i, champs réservés quelconques, s'exécutent comme des NOP.
Avec GEN_CSR=1 ou GEN_TRAP=1 (J3b/A3.0) : mstatus (0x300), mie (0x304), mip (0x344) lus et écrits champ par champ
(MIE bit 3, MPIE bit 7, MPP bits 12:11 filtré sur {0, 3}, isa-conf2 : TW bit 21 ; MSIE bit 3, MTIE bit 7, MEIE bit 11 ;
isa-conf : MSIP en
lecture seule, toujours 0 ; tous les autres bits lisent 0 et s'écrivent sans effet), mcounteren, mhpmcounter3,
pmpcfg1 (lus 0, écriture ignorée), wfi (sans effet), sfence.vma, uret et sret (isa-conf2 : instruction illégale,
cause 2, mtval 0 : ni mode S ni extension N) ; les traps mettent MPIE := MIE, MIE := 0,
MPP := M ; mret met MIE := MPIE, MPIE := 1, MPP := U ; isa-conf : mtvec garde l'adresse écrite alignée sur 4,
pmpcfg0 légalise un octet W sans R (pmp_legal).
Hors périmètre volontairement : accès non alignés, autres CSR, instructions A/F, mode U, encodages réservés d'opcode LOAD, STORE ou BRANCH (le matériel les exécute comme lw, sw, branche non
prise : la plateforme refuse leur trap).

Usage : gen.py <graine> <répertoire de sortie> [nombre d'instructions [troncature]]
(la troncature, en nombre d'instructions du corps, sert à localiser une divergence)
Écrit : program0..3.hex (programme) et expected.txt (lignes « M <adresse mot> <valeur hex> »).
"""
import os
import random
import sys

TIMER_ON = os.environ.get("GEN_TIMER", "0") == "1"        # J3b/A3.2 : interruptions de timer (MTIP), rejeu d'oracle
PMP_ON = os.environ.get("GEN_PMP", "0") == "1"            # J3b/A4.2 : régions PMP aléatoires avant les blocs en mode U ; C4b : et fetch vérifié (frontière X dans le bloc)
IRQ_ON = os.environ.get("GEN_IRQ", "0") == "1" or TIMER_ON or PMP_ON    # J3b/A3.1 : blocs en mode U (isa-conf : MSIP en
                                                                         # lecture seule, plus d'interruption logicielle)
TRAP_ON = os.environ.get("GEN_TRAP", "0") == "1" or IRQ_ON
CSR_ON = os.environ.get("GEN_CSR", "0") == "1" or TRAP_ON
# scripts/sail-random.sh (GEN_SAIL=1) : rester dans le domaine où l'ISA et le cœur s'accordent, pour comparer le cœur
# au modèle officiel Sail.  Sont exclus les écarts du cœur à l'ISA qui restent (docs/spec-sail.md) : mcycle et minstret
# lus 0 (Sail compte) ; et les choix laissés par l'ISA où Sail en fait un autre : mtval
# d'un trap d'accès CSR et de sfence.vma, uret, sret (isa-conf2 : 0 pour le cœur, le mot pour Sail), code réservé
# écrit dans mcause, bits de pmpaddr au-delà des 32 bits d'adresse physique.
SAIL_ON = os.environ.get("GEN_SAIL", "0") == "1"
CSRS = [0x340, 0x305, 0x341, 0x342, 0x343]     # mscratch, mtvec, mepc, mcause, mtval
# J3b/A2.1 : en mode GEN_TRAP, mscratch (sauvegarde de x31 par le gestionnaire) et mtvec (adresse du
# gestionnaire) sont réservés ; le corps touche mepc, mcause, mtval et quelques CSR à comportement
# particulier.  isa-conf : la carte des CSR existantes est celle du modèle Sail (csr_exists) ; toute autre adresse
# lève une instruction illégale (cause 2, mtval 0), comme l'écriture d'une CSR en lecture seule (bits 11:10 = 11) ;
# les CSR existantes sans registre se lisent 0, écriture ignorée ; misa se lit 0x40101100.
# GEN_SAIL : aucun trap d'accès CSR (le cœur met mtval à 0, Sail y met le mot : l'ISA laisse le choix), ni mcycle,
# minstret et leurs moitiés hautes (lus 0 par le cœur, comptés par Sail), ni écriture de menvcfg (FIOM), ni pmpcfg0
# avec L ou NA4/NAPOT (verrou et modes absents du cœur).
CSRS_ODD = ([0xF11, 0xF12, 0xF13, 0xF14, 0xF15, 0x301, 0x30A, 0x310, 0x31A, 0x323, 0x33F, 0xB1F, 0xB83, 0x3A3, 0x3BF]
            + ([] if SAIL_ON else [0xB00, 0xB02, 0xB80, 0xB82, 0xC00, 0xC01, 0xC02, 0x000, 0x102, 0x100, 0x104,
                                   0x144, 0x302, 0x320, 0x345, 0x3A4, 0x3C0, 0x7A0, 0xB01, 0xF10, 0xF16, 0xFFF]))
MISA = 0x40101100
CSR_PMP = [0x3A0, 0x3B0, 0x3B1, 0x3B2, 0x3B3]    # J3b/A4.0 : pmpcfg0, pmpaddr0..3 (lecture/écriture ; pmpcfg0 légalisé par pmp_legal)
PMP_MASK = 0x0F0F0F0F                          # R W X et bit bas de A (OFF/TOR) de chaque octet ; L et réservés à 0
CSR_NEW = [0x300, 0x304, 0x344] + CSR_PMP       # J3b/A3.0 : mstatus, mie, mip ; A4.0 : + PMP
CSRS_BODY = ([0x341, 0x342, 0x343] if TRAP_ON else CSRS) + CSR_NEW
CSR_ZERO = [0x306, 0xB03, 0x3A1]               # isa-conf : mcounteren, mhpmcounter3, pmpcfg1 : existent, lus 0, écriture ignorée
CSR_READBACK = CSRS + CSR_NEW + CSR_ZERO       # lues et rangées à RESULT_BASE + 4*32.. en fin de programme
N_RB = len(CSR_READBACK)
N_RB_DUMP = len(CSRS) + len(CSR_NEW) + 3       # mots de CSR que verif/rv32i-random/tb.v imprime


def csr_exists(a):
    """isa-conf : CSR existantes, carte du modèle Sail (RV32IM, modes M et U, sans S ni compteurs U) ; copie de
    csr_exists de patches/riscv-coq/0004 et de rv32CsrExists de patches/kami/0015."""
    return (a in (0x300, 0x301, 0x304, 0x305, 0x306, 0x30A, 0x310, 0x31A) or 0x323 <= a <= 0x33F or 0x340 <= a <= 0x344
            or 0x3A0 <= a <= 0x3A3 or 0x3B0 <= a <= 0x3BF or (0xB00 <= a <= 0xB1F and a != 0xB01)
            or (0xB80 <= a <= 0xB9F and a != 0xB81) or 0xF11 <= a <= 0xF15)


def pmp_legal(v):
    """isa-conf : pmpcfg0 WARL : masque 0x0F0F0F0F, puis un octet avec W = 1 et R = 0 (réservé) perd R, W et X, comme
    dans le modèle Sail."""
    m = v & PMP_MASK
    for k8 in range(4):
        if (m >> (8 * k8)) & 3 == 2:
            m &= ~(7 << (8 * k8))
    return m
HANDLER = 0xF00             # adresse du gestionnaire de trap (mtvec) : dans les 1024 mots de la mémoire programme
# A3.1 : journal des traps et interruptions tenu par le gestionnaire (mscratch pointe dessus pendant le corps) :
# mot 0 = x30 sauvé, mot 1 = x29 sauvé, mot 2 = nombre d'entrées, puis (mepc, mcause) par entrée.
LOG_BASE = 0x5000
LOG_BYTES = 0x800
LOG_MAX = (LOG_BYTES - 12) // 8 - 2

DATA_BASE = 0x4000          # x31 pendant le corps du programme ; zone accédée : [0x3800, 0x4800)
DATA_LO, DATA_HI = 0x3800, 0x4800
RESULT_BASE = 0x6000
MEM_WORDS = 8192            # 32 Ko, comme LGSZW = 13 dans system.v
MASK = 0xFFFFFFFF


def sx(v, bits):
    v &= (1 << bits) - 1
    return v - (1 << bits) if v >> (bits - 1) else v


def ld_rd(rd, off, sz):
    """Destination d'un chargement : x30 tiré avec un déplacement de rang pair devient x0 (règle repLdZ du cœur,
    jamais exercée sinon : docs/couverture.md). Aucun tirage en plus : la suite aléatoire de chaque graine est inchangée."""
    return 0 if rd == 30 and (off // sz) % 2 == 0 else rd


def r_type(f7, rs2, rs1, f3, rd, op):
    return (f7 << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | op


def i_type(imm, rs1, f3, rd, op):
    return ((imm & 0xFFF) << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | op


def s_type(imm, rs2, rs1, f3, op):
    return (((imm >> 5) & 0x7F) << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | ((imm & 0x1F) << 7) | op


def b_type(imm, rs2, rs1, f3, op):
    return (((imm >> 12) & 1) << 31) | (((imm >> 5) & 0x3F) << 25) | (rs2 << 20) | (rs1 << 15) | \
           (f3 << 12) | (((imm >> 1) & 0xF) << 8) | (((imm >> 11) & 1) << 7) | op


def u_type(imm20, rd, op):
    return ((imm20 & 0xFFFFF) << 12) | (rd << 7) | op


def j_type(imm, rd, op):
    return (((imm >> 20) & 1) << 31) | (((imm >> 1) & 0x3FF) << 21) | (((imm >> 11) & 1) << 20) | \
           (((imm >> 12) & 0xFF) << 12) | (rd << 7) | op


OP_LUI, OP_AUIPC, OP_JAL, OP_JALR, OP_BR, OP_LD, OP_ST, OP_IMM, OP_OP = \
    0x37, 0x17, 0x6F, 0x67, 0x63, 0x03, 0x23, 0x13, 0x33
OP_SYSTEM = 0x73
OP_MISC = 0x0F


def classify(inst):
    """Classe un mot d'après la spécification RISC-V (RV32IM + Zicsr + fence/fence.i + SYSTEM), écrite ici,
    indépendamment de Kami et de riscv-coq : « ok » (instruction valide que le générateur sait exécuter),
    « illegal » (trap de cause 2, mtval = le mot), « nos » (isa-conf2 : sfence.vma, uret, sret, valides mais
    sans mode S ni extension N : trap de cause 2, mtval 0), « mem » (opcode LOAD/STORE/BRANCH : hors périmètre)."""
    op, f3, f7 = inst & 0x7F, (inst >> 12) & 7, inst >> 25
    rd, rs1, imm12 = (inst >> 7) & 31, (inst >> 15) & 31, inst >> 20
    if op in (OP_LD, OP_ST, OP_BR):
        return "mem"
    if op in (OP_LUI, OP_AUIPC, OP_JAL):
        return "ok"
    if op == OP_JALR:
        return "ok" if f3 == 0 else "illegal"
    if op == OP_IMM:
        if f3 == 1:
            return "ok" if f7 == 0 else "illegal"
        if f3 == 5:
            return "ok" if f7 in (0, 0x20) else "illegal"
        return "ok"
    if op == OP_OP:
        if f7 in (0, 1):
            return "ok"
        if f7 == 0x20:
            return "ok" if f3 in (0, 5) else "illegal"
        return "illegal"
    if op == OP_MISC:
        if f3 == 0:                                       # isa-conf : rd, rs1 et fm réservés, ignorés
            return "ok"                                   # fence
        if f3 == 1:                                       # isa-conf : imm, rs1 et rd réservés, ignorés
            return "ok"                                   # fence.i
        return "illegal"
    if op == OP_SYSTEM:
        if f3 in (1, 2, 3, 5, 6, 7):
            return "ok"
        if f3 == 4:
            return "illegal"
        if rd == 0 and f7 == 9:
            return "nos"                                  # sfence.vma (isa-conf2 : instruction illégale, mtval 0)
        if rd == 0 and rs1 == 0:
            if imm12 in (0, 1, 0x302, 0x105):
                return "ok"                               # ecall, ebreak, mret, wfi (A3.0 : sans effet)
            if imm12 in (0x002, 0x102):
                return "nos"                              # uret, sret (isa-conf2 : instruction illégale, mtval 0)
        return "illegal"
    return "illegal"


def rand_illegal(rnd):
    """Un mot de classe « illegal » : mot aléatoire ou encodage valide dont on altère quelques bits."""
    bases = [r_type(0, 1, 2, 0, 3, OP_OP), r_type(0x20, 1, 2, 5, 3, OP_OP), r_type(1, 1, 2, 4, 3, OP_OP),
             i_type(3, 1, 1, 2, OP_IMM), i_type(0x403, 1, 5, 2, OP_IMM), i_type(7, 1, 5, 2, OP_IMM),
             i_type(0, 1, 0, 2, OP_JALR), 0x0000000F, 0x0000100F, 0x0FF0000F, 0x00000073, 0x00100073, 0x30200073,
             i_type(0x341, 1, 1, 2, OP_SYSTEM), u_type(5, 2, OP_LUI), u_type(5, 2, OP_AUIPC), j_type(8, 1, OP_JAL)]
    while True:
        if rnd.random() < 0.3:
            w = rnd.getrandbits(32)
        else:
            w = rnd.choice(bases)
            for _ in range(rnd.choice([1, 1, 2, 3])):
                w ^= 1 << rnd.randrange(32)
        if classify(w) == "illegal":
            return w


def user_inst(rnd, reg, src):
    """Une instruction sans effet de privilège (pour les blocs en mode U) : LUI, AUIPC, OP-IMM (sans décalage), OP,
    chargement ou rangement relatifs à x31."""
    k = rnd.random()
    if k < 0.15:
        return u_type(rnd.getrandbits(20), reg(), OP_LUI)
    if k < 0.25:
        return u_type(rnd.getrandbits(20), reg(), OP_AUIPC)
    if k < 0.55:
        return i_type(rnd.randrange(-2048, 2048), src(), rnd.choice([0, 2, 3, 4, 6, 7]), reg(), OP_IMM)
    if k < 0.80:
        f3 = rnd.randrange(8)
        return r_type(0x20 if f3 in (0, 5) and rnd.random() < 0.5 else 0, src(), src(), f3, reg(), OP_OP)
    if k < 0.90:
        f3, sz = rnd.choice([(0, 1), (1, 2), (2, 4), (4, 1), (5, 2)])
        off = rnd.randrange(-2048, 2048) // sz * sz
        return i_type(off, 31, f3, ld_rd(reg(), off, sz), OP_LD)
    f3, sz = rnd.choice([(0, 1), (1, 2), (2, 4)])
    return s_type(rnd.randrange(-2048, 2048) // sz * sz, src(), 31, f3, OP_ST)


def irq_handler():
    """Gestionnaire unique (A3.1), à HANDLER : journalise (mepc, mcause) dans le journal pointé par mscratch,
    puis (interruption, mcause < 0) efface MSIP, ou (trap) avance mepc de 4 et, pour un ecall venu du mode U ou
    une faute d'accès instruction (cause 1, C4b), remet MPP := M ; revient par mret.  Préserve x1..x31 (x29 et x30 sont sauvés dans le journal, x31 dans mscratch)."""
    h = [i_type(0x340, 31, 1, 31, OP_SYSTEM),       # 0  csrrw x31, mscratch, x31 : x31 := journal, mscratch := x31 du corps
         s_type(0, 30, 31, 2, OP_ST),               # 1  sw x30, 0(x31)
         s_type(4, 29, 31, 2, OP_ST),               # 2  sw x29, 4(x31)
         i_type(8, 31, 2, 30, OP_LD),               # 3  lw x30, 8(x31) : nombre d'entrées
         i_type(3, 30, 1, 29, OP_IMM),              # 4  slli x29, x30, 3
         r_type(0, 31, 29, 0, 29, OP_OP),           # 5  add x29, x29, x31
         i_type(1, 30, 0, 30, OP_IMM),              # 6  addi x30, x30, 1
         s_type(8, 30, 31, 2, OP_ST),               # 7  sw x30, 8(x31)
         i_type(0x341, 0, 2, 30, OP_SYSTEM),        # 8  csrrs x30, mepc, x0
         s_type(12, 30, 29, 2, OP_ST),              # 9  sw x30, 12(x29)
         i_type(0x342, 0, 2, 30, OP_SYSTEM),        # 10 csrrs x30, mcause, x0
         s_type(16, 30, 29, 2, OP_ST),              # 11 sw x30, 16(x29)
         b_type(4 * (24 - 12), 0, 30, 4, OP_BR),    # 12 blt x30, x0, 24 : interruption
         i_type(-8, 30, 0, 29, OP_IMM),             # 13 addi x29, x30, -8
         b_type(4 * (17 - 14), 0, 29, 0, OP_BR),    # 14 beq x29, x0, 17 : ecall venu de U
         i_type(-1, 30, 0, 29, OP_IMM),             # 15 addi x29, x30, -1
         b_type(4 * (20 - 16), 0, 29, 1, OP_BR),    # 16 bne x29, x0, 20 : ni ecall venu de U, ni faute de fetch (cause 1)
         u_type(2, 29, OP_LUI),                     # 17 lui x29, 2
         i_type(-2048, 29, 0, 29, OP_IMM),          # 18 addi x29, x29, -2048 : 0x1800 (masque de MPP)
         i_type(0x300, 29, 2, 0, OP_SYSTEM),        # 19 csrrs x0, mstatus, x29 : MPP := M
         i_type(0x341, 0, 2, 30, OP_SYSTEM),        # 20 csrrs x30, mepc, x0
         i_type(4, 30, 0, 30, OP_IMM),              # 21 addi x30, x30, 4
         i_type(0x341, 30, 1, 0, OP_SYSTEM),        # 22 csrrw x0, mepc, x30
         j_type(4 * ((29 if TIMER_ON else 26) - 23), 0, OP_JAL),   # 23 jal x0, 26 (29 en mode timer)
         i_type(8, 0, 0, 30, OP_IMM),               # 24 addi x30, x0, 8
         i_type(0x344, 30, 3, 0, OP_SYSTEM),        # 25 csrrc x0, mip, x30 : MSIP := 0
         ] + ([u_type(0x02004, 30, OP_LUI),                # 26 lui x30, 0x02004 : base du comparateur du CLINT
               i_type(-1, 0, 0, 29, OP_IMM),               # 27 addi x29, x0, -1
               s_type(4, 29, 30, 2, OP_ST)] if TIMER_ON else []) + [   # 28 sw x29, 4(x30) : mtimecmp haut := -1 (plus de MTIP)
         i_type(0, 31, 2, 30, OP_LD),               # 26 lw x30, 0(x31)
         i_type(4, 31, 2, 29, OP_LD),               # 27 lw x29, 4(x31)
         i_type(0x340, 31, 1, 31, OP_SYSTEM),       # 28 csrrw x31, mscratch, x31 : x31 restauré, mscratch := journal
         0x30200073]                                # 29 mret
    return h


def gen(seed, n, cut=None, m_ext=True):
    rnd = random.Random(seed)
    prog = []
    reg = lambda: rnd.randrange(1, 31)       # x1..x30 : cibles et sources (x31 réservé)

    def rwx(n):
        """Bits R W X d'une entrée PMP (tirés parmi n valeurs ; W sans R, réservé, est légalisé par pmp_legal)."""
        return rnd.randrange(n)
    src = lambda: rnd.choice([0] + list(range(1, 31)))
    if TRAP_ON:                              # mtvec := gestionnaire (x1 est réécrit juste après)
        prog.append(u_type(1, 1, OP_LUI))                        # x1 = 0x1000
        prog.append(i_type(HANDLER - 0x1000, 1, 0, 1, OP_IMM))    # x1 = HANDLER
        prog.append(i_type(0x305, 1, 1, 0, OP_SYSTEM))          # csrrw x0, mtvec, x1
        if IRQ_ON:                                               # A3.1 : mscratch := journal du gestionnaire
            prog.append(u_type(LOG_BASE >> 12, 1, OP_LUI))
            prog.append(i_type(0x340, 1, 1, 0, OP_SYSTEM))      # csrrw x0, mscratch, x1
            if rnd.random() < 0.8:                              # MSIE := 1 et MIE := 1 (sinon les interruptions restent rares)
                prog.append(i_type(0x304, 8, 6, 0, OP_SYSTEM))  # csrrsi x0, mie, 8
                prog.append(i_type(0x300, 8, 6, 0, OP_SYSTEM))  # csrrsi x0, mstatus, 8
            if TIMER_ON and rnd.random() < 0.9:                 # A3.2 : MTIE := 1
                prog.append(i_type(0x80, 0, 0, 1, OP_IMM))      # addi x1, x0, 0x80
                prog.append(i_type(0x304, 1, 2, 0, OP_SYSTEM))  # csrrs x0, mie, x1
    # 1. initialisation
    special = [0, 1, MASK, 0x80000000, 0x7FFFFFFF, 2, MASK - 1]
    for r in range(1, 31):
        v = rnd.choice(special) if (m_ext and rnd.random() < 0.3) else rnd.getrandbits(32)
        prog.append(u_type(((v + 0x800) >> 12) & 0xFFFFF, r, OP_LUI))
        prog.append(i_type(sx(v, 12), r, 0, r, OP_IMM))
    prog.append(u_type(DATA_BASE >> 12, 31, OP_LUI))
    prog.append(i_type(sx(DATA_BASE, 12), 31, 0, 31, OP_IMM))
    body_start = len(prog)
    # 2. corps : on place les instructions une à une ; les sauts visent un indice futur
    fixups = []                   # (indice, genre, paramètres) : sauts dont le décalage est fixé à la fin
    forbidden = set()             # A3.1 : indices intérieurs aux blocs en mode U : un saut n'y atterrit jamais
    while len(prog) - body_start < n:
        k = rnd.random()
        i = len(prog)
        room = body_start + n - i  # instructions restantes dans le corps
        if TIMER_ON and rnd.random() < 0.05 and room > 8:      # A3.2 : programmer le comparateur ou basculer MTIE
            if rnd.random() < 0.75:
                blk = [u_type(0x02004, 30, OP_LUI),                   # lui x30, 0x02004
                       s_type(4, 0, 30, 2, OP_ST),                    # sw x0, 4(x30) : mtimecmp haut := 0
                       i_type(rnd.randrange(20, 1500), 0, 0, 29, OP_IMM),   # addi x29, x0, delai
                       s_type(0, 29, 30, 2, OP_ST)]                   # sw x29, 0(x30) : mtimecmp bas := delai
            else:
                blk = [i_type(0x80, 0, 0, 30, OP_IMM),                # addi x30, x0, 0x80
                       i_type(0x304, 30, rnd.choice([2, 3]), 0, OP_SYSTEM)]   # csrrs/csrrc x0, mie, x30
            forbidden.update(range(i + 1, i + len(blk)))              # un saut n'atterrit jamais au milieu du bloc
            prog.extend(blk)
        elif IRQ_ON and rnd.random() < 0.10:                  # A3.1 : basculer MSIE, MIE ; isa-conf : écrire MSIP est sans effet
            prog.append(rnd.choice(
                [i_type(0x344, 8, 6, 0, OP_SYSTEM)] * 2 +                                # csrrsi x0, mip, 8  (sans effet)
                [i_type(0x304, 8, 6, 0, OP_SYSTEM),                                      # csrrsi x0, mie, 8  (MSIE := 1)
                 i_type(0x300, 8, 6, 0, OP_SYSTEM), i_type(0x300, 8, 6, 0, OP_SYSTEM),   # csrrsi x0, mstatus, 8 (MIE := 1)
                 i_type(0x300, 8, 7, 0, OP_SYSTEM),                                      # csrrci x0, mstatus, 8 (MIE := 0)
                 i_type(0x304, 8, 7, 0, OP_SYSTEM),                                      # csrrci x0, mie, 8  (MSIE := 0)
                 i_type(0x344, 8, 7, 0, OP_SYSTEM)]))                                    # csrrci x0, mip, 8  (sans effet)
        elif IRQ_ON and rnd.random() < 0.03 and room > 24:    # A3.1 : bloc exécuté en mode U
            r = reg()
            blk = []
            ublk = [user_inst(rnd, reg, src) for _ in range(rnd.randrange(1, 7))]
            ublk.append(0x00000073)                                 # ecall depuis U (cause 8) : le gestionnaire revient en M
            if PMP_ON and rnd.random() < 0.8:
                v0 = (DATA_BASE + rnd.randrange(-2048, 2048)) >> 2
                v1 = v0 + rnd.randrange(0, 600)
                writes = None
                setmprv = rnd.random() < 0.3                    # isa-conf2 lot C : MPRV := 1 avant le mret vers U, qui doit l'effacer
                if rnd.random() < 0.35:                         # C4b : frontière X dans le bloc : le fetch au-delà est refusé (cause 1)
                    ustart = i + 3 * 4 + 6 + (2 if setmprv else 0)   # indice (= mot) du premier mot du bloc U
                    bnd = ustart + rnd.randrange(0, len(ublk) + 1)
                    if bnd < v0 and v0 != MASK:
                        cfg = (0x0D | (rnd.randrange(2) << 1)) | ((0x08 | rwx(4)) << 8) | ((0x08 | rwx(8)) << 16)
                        writes = ((0x3B0, bnd), (0x3B1, v0), (0x3B2, v1), (0x3A0, cfg))
                if writes is None:                              # A4.2 : deux régions TOR autour de la zone de données
                    cfg = (0x08 | rwx(8)) | ((0x08 | rwx(8)) << 8) if rnd.random() < 0.7 else (0x08 | rwx(8))
                    if rnd.random() < 0.15:
                        v0 = 0x3FFFFFFF if SAIL_ON else MASK       # région 0 couvrant tout l'espace (Sail : 30 bits de pmpaddr)
                    writes = ((0x3B0, v0), (0x3B1, v1), (0x3A0, cfg))
                for csr_a, v in writes:
                    blk += [u_type(((v + 0x800) >> 12) & 0xFFFFF, r, OP_LUI),
                            i_type(sx(v & 0xFFF, 12), r, 0, r, OP_IMM),
                            i_type(csr_a, r, 1, 0, OP_SYSTEM)]  # csrrw x0, csr, r
            else:
                setmprv = False
            blk += [i_type(rnd.choice([0, 0x80]), 0, 0, r, OP_IMM),   # addi r, x0, MPIE
                   i_type(0x300, r, 1, 0, OP_SYSTEM)]               # csrrw x0, mstatus, r  (MIE := 0, MPP := U)
            if setmprv:
                blk += [u_type(0x20, r, OP_LUI),                    # lui r, 0x20 : bit 17
                        i_type(0x300, r, 2, 0, OP_SYSTEM)]          # csrrs x0, mstatus, r : MPRV := 1 (aucun accès aux données avant le mret)
            blk += [u_type(0, r, OP_AUIPC),                          # auipc r, 0
                   i_type(16, r, 0, r, OP_IMM),                     # addi r, r, 16 : adresse du premier mot du bloc U
                   i_type(0x341, r, 1, 0, OP_SYSTEM),               # csrrw x0, mepc, r
                   0x30200073]                                      # mret : passe en mode U
            blk += ublk
            forbidden.update(range(i + 1, i + len(blk)))
            prog.extend(blk)
        elif TRAP_ON and rnd.random() < 0.04:
            prog.append(rnd.choice([0x00000073, 0x00100073, 0x00000000]))    # ecall, ebreak, mot nul
        elif TRAP_ON and rnd.random() < 0.06:
            prog.append(rand_illegal(rnd))                        # A2.3 : instruction illégale générale
        elif TRAP_ON and rnd.random() < 0.02:                 # fence, fence.i
            if rnd.random() < 0.5:
                prog.append(rnd.choice([OP_MISC | (rnd.randrange(256) << 20), 0x0000100F]))
            else:                                             # isa-conf : rd, rs1, fm et immédiat réservés quelconques
                prog.append(OP_MISC | (rnd.randrange(32) << 7) | (rnd.choice([0, 1]) << 12) | (rnd.randrange(32) << 15)
                            | (rnd.randrange(4096) << 20))
        elif TRAP_ON and rnd.random() < 0.04:                 # A2.2 : saut ou branche à cible désalignée (ne saute jamais)
            kind = rnd.choice(["jal", "jalr", "br"])
            if kind == "jal":
                prog.append(j_type(rnd.randrange(-4096, 4096) * 4 + 2, rnd.choice([0, reg()]), OP_JAL))
            elif kind == "jalr":
                prog.append(i_type(rnd.randrange(-512, 512) * 4 + rnd.choice([2, 3]), 0, 0, rnd.choice([0, reg()]), OP_JALR))
            else:
                prog.append(b_type(rnd.randrange(-512, 512) * 4 + 2, src(), src(), rnd.choice([0, 1, 4, 5, 6, 7]), OP_BR))
        elif CSR_ON and rnd.random() < 0.03:                   # A3.0 : wfi est un NOP ; isa-conf2 : sfence.vma, uret et
            # sret lèvent l'instruction illégale, mtval 0 : seulement avec GEN_TRAP, qui garde le gestionnaire (GEN_SAIL :
            # exclus, Sail met le mot dans mtval)
            prog.append(rnd.choice([0x10500073] + ([] if SAIL_ON or not TRAP_ON else
                                                   [r_type(9, src(), src(), 0, 0, OP_SYSTEM), 0x00200073, 0x10200073])))
        elif CSR_ON and rnd.random() < 0.15:
            f3 = rnd.choice([1, 2, 3, 5, 6, 7])
            rs1f = rnd.randrange(32) if f3 >= 5 else rnd.choice([0, 0] + list(range(1, 31)))
            if TRAP_ON:
                addr = rnd.choice(CSRS_BODY + (CSRS_ODD + CSR_ZERO if rnd.random() < 0.4 else []))
            else:
                addr = rnd.choice(CSRS_BODY + (CSR_ZERO if rnd.random() < 0.2 else []))
            if SAIL_ON and (addr >> 10 == 3 or addr == 0x30A):
                # GEN_SAIL : CSR en lecture seule seulement lues (pas de trap d'accès) ; menvcfg aussi (FIOM figé à 0
                # par le cœur, permis sans mode S ; Sail le garde écrivable)
                f3, rs1f = rnd.choice([2, 3]), 0
            elif addr == 0x300 or (SAIL_ON and (addr == 0x342 or addr in CSR_PMP)):
                # Valeur construite dans un registre, puis csrrw/csrrs/csrrc : mstatus (MPP réservé exclu ; isa-conf2 :
                # TW écrivable, sans effet ici puisque wfi n'est jamais émis en mode U ; lot C : MPRV seulement avec
                # GEN_TRAP, dont le gestionnaire reprend les fautes d'accès que MPRV = 1 et MPP = U provoquent en mode M),
                # et pour GEN_SAIL : mcause (WLRL : codes existants), pmpaddr (30 bits : Sail n'en garde pas plus)
                if addr == 0x300:
                    v = ((rnd.getrandbits(1) << 3) | (rnd.getrandbits(1) << 7) | (rnd.choice([0, 3]) << 11)
                         | (rnd.getrandbits(1) << 21) | ((1 if TRAP_ON and rnd.random() < 0.3 else 0) << 17))
                elif addr == 0x342:                   # mcause est WLRL : seulement des codes existants
                    v = rnd.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 0x80000003, 0x80000007, 0x8000000B])
                elif addr == 0x3A0:
                    # R W X et bit bas de A de chaque octet ; W sans R compris, légalisé comme dans Sail (pmp_legal).
                    # Ni L (verrou, absent du cœur), ni NA4/NAPOT, ni bits réservés : Sail les traite autrement.
                    v = rnd.getrandbits(32) & 0x0F0F0F0F
                else:
                    v = rnd.getrandbits(30)
                r = reg()
                prog.append(u_type(((v + 0x800) >> 12) & 0xFFFFF, r, OP_LUI))
                prog.append(i_type(sx(v & 0xFFF, 12), r, 0, r, OP_IMM))
                forbidden.update(range(i + 1, i + 3))   # un saut n'atterrit jamais entre la construction et l'écriture
                f3, rs1f = (1 if addr in (0x342,) or addr in CSR_PMP else rnd.choice([1, 2, 3])), r
            prog.append(i_type(addr, rs1f, f3, rnd.choice([0] + [reg()] * 3), OP_SYSTEM))
        elif k < 0.04:
            prog.append(u_type(rnd.getrandbits(20), reg(), OP_LUI))
        elif k < 0.08:
            prog.append(u_type(rnd.getrandbits(20), reg(), OP_AUIPC))
        elif k < 0.30:
            f3 = rnd.choice([0, 2, 3, 4, 6, 7, 1, 5, 5])
            if f3 in (1, 5):
                sh = rnd.randrange(32)
                f7 = 0x20 if (f3 == 5 and rnd.random() < 0.5) else 0
                prog.append(i_type((f7 << 5) | sh, src(), f3, reg(), OP_IMM))
            else:
                prog.append(i_type(rnd.randrange(-2048, 2048), src(), f3, reg(), OP_IMM))
        elif k < 0.55:
            f3 = rnd.randrange(8)
            f7 = 0x20 if f3 in (0, 5) and rnd.random() < 0.5 else 0
            if m_ext and rnd.random() < 0.35:
                f7 = 1                      # extension M : MUL MULH MULHSU MULHU DIV DIVU REM REMU
            prog.append(r_type(f7, src(), src(), f3, reg(), OP_OP))
        elif k < 0.67:
            f3, sz = rnd.choice([(0, 1), (1, 2), (2, 4), (4, 1), (5, 2)])
            off = rnd.randrange(-2048, 2048) // sz * sz
            prog.append(i_type(off, 31, f3, ld_rd(reg(), off, sz), OP_LD))
        elif k < 0.79:
            f3, sz = rnd.choice([(0, 1), (1, 2), (2, 4)])
            off = rnd.randrange(-2048, 2048) // sz * sz
            prog.append(s_type(off, src(), 31, f3, OP_ST))
        elif k < 0.89 and room > 6:
            skip = rnd.randrange(1, 5)
            f3 = rnd.choice([0, 1, 4, 5, 6, 7])
            fixups.append((i, "br", f3, src(), src(), skip + 1))
            prog.append(0)
        elif k < 0.94 and room > 6:
            skip = rnd.randrange(1, 4)
            fixups.append((i, "jal", rnd.choice([0, reg()]), skip + 1))
            prog.append(0)
        elif room > 8:
            skip = rnd.randrange(1, 4)
            t = reg()
            prog.append(0)                                                         # AUIPC, fixé plus loin
            fixups.append((i + 1, "jalr", t, rnd.choice([0, reg()]), skip + 1))   # cible : i + 1 + skip + 1
            prog.append(0)
        else:
            prog.append(i_type(rnd.randrange(-2048, 2048), src(), 0, reg(), OP_IMM))
    # un peu de remplissage pour que tout saut en avant atterrisse dans le programme
    for _ in range(6):
        prog.append(i_type(1, reg(), 0, reg(), OP_IMM))
    # fixation des sauts : une cible ne doit jamais être un JALR (sinon il utiliserait un registre
    # que son AUIPC compagnon n'a pas préparé) ; dans ce cas on vise l'instruction suivante.
    is_jalr = {i for (i, kind, *_r) in fixups if kind == "jalr"}
    for i, kind, *a in fixups:
        j = i + a[-1] if kind != "jalr" else i + a[-1]
        while j in is_jalr or j in forbidden:
            j += 1
        assert j < len(prog)
        if kind == "br":
            f3, rs2, rs1, _ = a
            prog[i] = b_type(4 * (j - i), rs2, rs1, f3, OP_BR)
        elif kind == "jal":
            rd, _ = a
            prog[i] = j_type(4 * (j - i), rd, OP_JAL)
        else:
            t, rd, _ = a
            prog[i - 1] = u_type(0, t, OP_AUIPC)
            prog[i] = i_type(4 * (j - (i - 1)), t, 0, rd, OP_JALR)
    if cut is not None:                    # diagnostic : tronquer le corps à `cut` instructions
        k = body_start + cut
        assert k <= len(prog) - 6 and (prog[k] & 0x7F) != OP_JALR
        prog = prog[:k] + [i_type(1, 1, 0, 1, OP_IMM)] * 6   # 6 NOP (addi x1,x1,1 : pas des NOP, mais ref identique)
    # 3. rangement des registres + marqueur + boucle
    if TRAP_ON:                                        # isa-conf2 lot C : MPRV := 0 avant les rangements du mode M
        prog.append(u_type(0x20, 31, OP_LUI))           # lui x31, 0x20 : bit 17
        prog.append(i_type(0x300, 31, 3, 0, OP_SYSTEM)) # csrrc x0, mstatus, x31
    prog.append(u_type(RESULT_BASE >> 12, 31, OP_LUI))   # x31 := RESULT_BASE (perd la base de données)
    # (x31 avant l'écrasement est perdu : non observé ; on range x1..x30 puis un marqueur)
    for r in range(1, 31):
        prog.append(s_type(4 * (r - 1), r, 31, 2, OP_ST))
    if CSR_ON:
        for j, a in enumerate(CSR_READBACK):
            prog.append(i_type(a, 0, 2, 1, OP_SYSTEM))             # csrrs x1, csr, x0 : lecture seule
            prog.append(s_type(4 * (32 + j), 1, 31, 2, OP_ST))
    if IRQ_ON:                                                  # A3.1 : plus d'interruption avant le marqueur final
        prog.append(i_type(0x304, 0, 1, 0, OP_SYSTEM))          # csrrw x0, mie, x0
    prog.append(u_type(0xC0FFE, 1, OP_LUI))
    prog.append(s_type(4 * 30, 1, 31, 2, OP_ST))
    prog.append(j_type(0, 0, OP_JAL))
    assert len(prog) <= (HANDLER // 4 if TRAP_ON else 1024), len(prog)
    if IRQ_ON:                             # A3.1 : gestionnaire unique des traps et des interruptions, avec journal
        prog += [i_type(0, 0, 0, 0, OP_IMM)] * (HANDLER // 4 - len(prog))
        prog += irq_handler()
    elif TRAP_ON:                          # gestionnaire de trap à HANDLER : mepc += 4 puis mret
        prog += [i_type(0, 0, 0, 0, OP_IMM)] * (HANDLER // 4 - len(prog))
        prog += [i_type(0x340, 31, 1, 31, OP_SYSTEM),       # csrrw x31, mscratch, x31 (sauve x31)
                 i_type(0x341, 0, 2, 31, OP_SYSTEM),        # csrrs x31, mepc, x0
                 i_type(4, 31, 0, 31, OP_IMM),              # addi x31, x31, 4
                 i_type(0x341, 31, 1, 0, OP_SYSTEM),        # csrrw x0, mepc, x31
                 i_type(0x340, 0, 2, 31, OP_SYSTEM),        # csrrs x31, mscratch, x0 (restaure x31)
                 0x30200073]                                # mret
    return prog


class Ref:
    def __init__(self, prog, replay=None):
        self.mem = bytearray(MEM_WORDS * 4)
        for i, w in enumerate(prog):
            self.mem[4 * i:4 * i + 4] = w.to_bytes(4, "little")
        self.x = [0] * 32
        self.pc = 0
        self.csr = {a: 0 for a in CSRS}
        self.pmp = {a: 0 for a in CSR_PMP}              # A4.0
        # J3b/A3.0 : champs de mstatus, mie, mip (remise à zéro : MPP = U, tout à 0)
        self.mie = self.mpie = self.mpp = 0
        self.tw = 0                                    # isa-conf2 : mstatus.TW (bit 21), écrivable, wfi sans effet
        self.mprv = 0                                  # isa-conf2 lot C : mstatus.MPRV (bit 17), écrivable et effectif
        self.mode = 3                                  # A3.1 : mode courant (3 = M, 0 = U) ; remise à zéro : M
        self.mtie = self.msie = self.meie = self.msip = 0
        self.replay = list(replay or [])              # A3.2 : pc des interruptions MTI prises par le matériel, dans l'ordre

    def csr_read(self, a):
        if a in self.csr:
            return self.csr[a]
        if a in self.pmp:
            return self.pmp[a]
        if a == 0x300:
            return (self.tw << 21) | (self.mprv << 17) | (self.mpp << 11) | (self.mpie << 7) | (self.mie << 3)
        if a == 0x304:
            return (self.meie << 11) | (self.mtie << 7) | (self.msie << 3)
        if a == 0x344:
            return self.msip << 3
        if a == 0x301:
            return MISA
        assert csr_exists(a), hex(a)                  # isa-conf : toute autre CSR existante se lit 0
        return 0

    def csr_write(self, a, new):
        if a in self.csr:                             # mepc : alignement sur 4 ; isa-conf : mtvec, mode direct seul
            self.csr[a] = new & (MASK & ~3 if a in (0x341, 0x305) else MASK)
        elif a in self.pmp:
            self.pmp[a] = pmp_legal(new) if a == 0x3A0 else new & MASK
        elif a == 0x300:
            self.mie, self.mpie, self.tw, self.mprv = (new >> 3) & 1, (new >> 7) & 1, (new >> 21) & 1, (new >> 17) & 1
            if (new >> 11) & 3 in (0, 3):             # MPP : WARL, seulement U (0) et M (3)
                self.mpp = (new >> 11) & 3
        elif a == 0x304:
            self.msie, self.mtie, self.meie = (new >> 3) & 1, (new >> 7) & 1, (new >> 11) & 1
        # les autres (isa-conf : mip, dont MSIP en lecture seule, misa, CSR lues 0) : écriture ignorée

    def pmp_ok(self, store, addr, sz):
        """A4.2 : règle PMP (TOR seulement, entrée de plus petit numéro, couverture totale, mode M sans verrou).
        isa-conf2 lot C : les données du mode M avec MPRV = 1 sont vérifiées avec le mode MPP."""
        mode = self.mpp if (self.mode == 3 and self.mprv) else self.mode
        cfg = self.pmp[0x3A0]
        a = [self.pmp[0x3B0 + j] for j in range(4)]
        w0, w1 = addr >> 2, (addr + sz - 1) >> 2
        for j in range(4):
            c = (cfg >> (8 * j)) & 0xFF
            if not (c >> 3) & 1:
                continue
            lo, hi = (0 if j == 0 else a[j - 1]), a[j]
            if lo < hi and lo <= w1 and w0 < hi:
                cont = lo <= w0 and w1 < hi
                if mode == 3:
                    return cont
                return cont and bool((c >> (1 if store else 0)) & 1)
        return mode == 3

    def fetch_ok(self):
        """C4b : accès instruction de 4 octets au pc.  En mode M (sans verrou) un fetch aligné n'échoue jamais ; en mode U
        l'entrée de plus petit numéro qui contient le mot décide (bit X), sans entrée le fetch échoue."""
        if self.mode == 3:
            return True
        cfg = self.pmp[0x3A0]
        a = [self.pmp[0x3B0 + j] for j in range(4)]
        w = self.pc >> 2
        for j in range(4):
            c = (cfg >> (8 * j)) & 0xFF
            if not (c >> 3) & 1:
                continue
            lo, hi = (0 if j == 0 else a[j - 1]), a[j]
            if lo < hi and lo <= w < hi:
                return bool((c >> 2) & 1)
        return False

    def trap(self, cause, tval=0):
        """Entrée de trap : MPIE := MIE, MIE := 0, MPP := mode, mode := M, mepc := pc, mcause := cause, mtval := tval, pc := mtvec (base, mode ignoré)."""
        self.mpie, self.mie, self.mpp, self.mode = self.mie, 0, self.mode, 3
        self.csr[0x341] = self.pc & ~3 & MASK
        self.csr[0x342] = cause
        self.csr[0x343] = tval & MASK
        self.pc = self.csr[0x305] & ~3 & MASK

    def load(self, a, n):
        assert 0 <= a and a + n <= len(self.mem), hex(a)
        return int.from_bytes(self.mem[a:a + n], "little")

    def store(self, a, n, v):
        if 0x02000000 <= a < 0x02010000:            # A3.2 : registres du CLINT (hors mémoire) : sans effet sur le modèle
            assert TIMER_ON, hex(a)
            return
        assert 0 <= a and a + n <= len(self.mem), hex(a)
        self.mem[a:a + n] = (v & ((1 << (8 * n)) - 1)).to_bytes(n, "little")

    def w(self, rd, v):
        if rd:
            self.x[rd] = v & MASK

    @staticmethod
    def muldiv(f3, a, b, sa, sb):
        """Extension M, d'après la spécification RISC-V non privilégiée (chap. M)."""
        def tdiv(x, y):                    # division entière tronquée vers zéro
            q = abs(x) // abs(y)
            return q if (x < 0) == (y < 0) else -q
        if f3 == 0:
            return (a * b) & MASK
        if f3 == 1:
            return ((sa * sb) >> 32) & MASK
        if f3 == 2:
            return ((sa * b) >> 32) & MASK
        if f3 == 3:
            return (a * b) >> 32
        if f3 == 4:
            if b == 0:
                return MASK
            if a == 0x80000000 and b == MASK:
                return a
            return tdiv(sa, sb) & MASK
        if f3 == 5:
            return MASK if b == 0 else a // b
        if f3 == 6:
            if b == 0:
                return a
            if a == 0x80000000 and b == MASK:
                return 0
            return (sa - sb * tdiv(sa, sb)) & MASK
        return a if b == 0 else a % b

    def irq(self):
        """Entrée d'interruption logicielle de la machine (A3.1) : comme un trap, avec mcause := 2^31 + 3 et mtval := 0."""
        self.trap(0x80000003)

    def step(self):
        inst = self.load(self.pc, 4)
        if not self.fetch_ok():                        # C4b : faute d'accès instruction (cause 1, mtval = pc), avant toute interruption
            self.trap(1, self.pc)
            return
        # A3.1 : le matériel prend une interruption en attente et activée (MSIE et MSIP, et mode U ou MIE) à la place de
        # l'instruction qui arrive au commit, sauf si c'est un chargement ou un rangement (elle est alors prise à la première
        # instruction suivante qui n'en est pas un : décision D2 de docs/j3b-zicsr-traps.md).
        if IRQ_ON and self.msie and self.msip and (self.mode == 0 or self.mie) and (inst & 0x7F) not in (OP_LD, OP_ST):
            self.irq()
            return
        # A3.2 : le fil MTIP est un ORACLE : on rejoue les interruptions MTI que le matériel a prises (journal du
        # gestionnaire) ; chacune doit être légale ici (MTIE, mode U ou MIE, instruction ni chargement ni rangement).
        if TIMER_ON and self.replay and self.replay[0] == self.pc:
            assert self.mtie and (self.mode == 0 or self.mie) and (inst & 0x7F) not in (OP_LD, OP_ST), \
                f"interruption MTI illégale à pc={self.pc:#x}"
            self.replay.pop(0)
            self.trap(0x80000007)
            return
        if self.mode == 0:                             # en mode U, le générateur n'émet que ecall et des instructions sans privilège
            assert (inst & 0x7F) != OP_SYSTEM or inst == 0x73, hex(inst)
        if TRAP_ON and classify(inst) == "illegal":    # instruction illégale (A2.3) : cause 2, mtval = le mot
            self.trap(2, inst if inst & 3 == 3 else inst & 0xFFFF)   # isa-conf : mtval = l'instruction dans sa longueur
            return
        if classify(inst) == "nos":                    # isa-conf2 : sfence.vma, uret, sret : cause 2, mtval 0
            self.trap(2)
            return
        op = inst & 0x7F
        rd, f3, rs1, rs2, f7 = (inst >> 7) & 31, (inst >> 12) & 7, (inst >> 15) & 31, (inst >> 20) & 31, inst >> 25
        a, b = self.x[rs1], self.x[rs2]
        sa, sb = sx(a, 32), sx(b, 32)
        npc = (self.pc + 4) & MASK
        if op == OP_LUI:
            self.w(rd, inst & 0xFFFFF000)
        elif op == OP_AUIPC:
            self.w(rd, self.pc + (inst & 0xFFFFF000))
        elif op == OP_JAL:
            imm = sx(((inst >> 31) << 20) | (((inst >> 12) & 0xFF) << 12) | (((inst >> 20) & 1) << 11) |
                     (((inst >> 21) & 0x3FF) << 1), 21)
            if (self.pc + imm) & 3:                    # cible désalignée : cause 0, mtval = cible, rd inchangé (A2.2)
                self.trap(0, (self.pc + imm) & MASK)
                return
            self.w(rd, self.pc + 4)
            npc = (self.pc + imm) & MASK
        elif op == OP_JALR:
            imm = sx(inst >> 20, 12)
            if (a + imm) & MASK & 2:                   # cible désalignée (le bit 0 est effacé) : cause 0
                self.trap(0, (a + imm) & MASK & ~1)
                return
            self.w(rd, self.pc + 4)
            npc = (a + imm) & MASK & ~1
        elif op == OP_BR:
            imm = sx(((inst >> 31) << 12) | (((inst >> 7) & 1) << 11) | (((inst >> 25) & 0x3F) << 5) |
                     (((inst >> 8) & 0xF) << 1), 13)
            t = {0: a == b, 1: a != b, 4: sa < sb, 5: sa >= sb, 6: a < b, 7: a >= b}[f3]
            if t:
                if (self.pc + imm) & 3:
                    self.trap(0, (self.pc + imm) & MASK)
                    return
                npc = (self.pc + imm) & MASK
        elif op == OP_LD:
            ad = (a + sx(inst >> 20, 12)) & MASK
            if not self.pmp_ok(False, ad, {0: 1, 1: 2, 2: 4, 4: 1, 5: 2}[f3]):   # A4.2 : faute d'accès (cause 5)
                self.trap(5, ad)
                return
            v = {0: lambda: sx(self.load(ad, 1), 8), 1: lambda: sx(self.load(ad, 2), 16),
                 2: lambda: self.load(ad, 4), 4: lambda: self.load(ad, 1), 5: lambda: self.load(ad, 2)}[f3]()
            self.w(rd, v)
        elif op == OP_ST:
            ad = (a + sx(((inst >> 25) << 5) | ((inst >> 7) & 0x1F), 12)) & MASK
            if not self.pmp_ok(True, ad, {0: 1, 1: 2, 2: 4}[f3]):          # A4.2 : faute d'accès (cause 7)
                self.trap(7, ad)
                return
            self.store(ad, {0: 1, 1: 2, 2: 4}[f3], b)
        elif op == OP_SYSTEM and f3 == 0 and rd == 0 and rs1 == 0 and (inst >> 20) in (0, 1, 0x302):
            if (inst >> 20) == 0x302:                  # mret : retour à mepc, MIE := MPIE, MPIE := 1, MPP := U
                assert self.mode == 3                  # mret depuis U serait un trap : non généré
                newmode = self.mpp
                self.mie, self.mpie, self.mpp, self.mode = self.mpie, 1, 0, newmode
                if newmode != 3:                       # isa-conf2 lot C : mret qui quitte le mode M remet MPRV à 0
                    self.mprv = 0
                npc = self.csr[0x341]
            else:                                      # ecall (cause 11), ebreak (cause 3), en mode M
                self.trap((11 if self.mode == 3 else 8) if (inst >> 20) == 0 else 3)
                return
        elif op == OP_SYSTEM and f3 != 0:
            a_csr = inst >> 20
            wen = f3 in (1, 5) or rs1 != 0             # l'instruction écrit-elle la CSR ?
            if not csr_exists(a_csr) or (a_csr >> 10 == 3 and wen):
                self.trap(2)                           # isa-conf : CSR inexistante, ou écriture d'une CSR en lecture seule
                return
            old = self.csr_read(a_csr)
            src = rs1 if f3 >= 5 else a                # variantes immédiates : champ rs1 = uimm
            if f3 in (1, 5):
                new = src
            elif f3 in (2, 6):
                new = old | src
            else:
                new = old & ~src & MASK
            self.w(rd, old)
            if wen:
                self.csr_write(a_csr, new)
        elif op == OP_SYSTEM and f3 == 0 and rd == 0 and rs1 == 0 and (inst >> 20) == 0x105:
            pass                                       # wfi : sans effet (A3.0)
        elif op == OP_MISC:                            # fence, fence.i valides : sans effet (classify a écarté le reste)
            assert classify(inst) == "ok", hex(inst)
        elif op == OP_OP and f7 == 1:
            self.w(rd, self.muldiv(f3, a, b, sa, sb))
        elif op in (OP_IMM, OP_OP):
            if op == OP_IMM:
                imm = sx(inst >> 20, 12)
                bb, sbb = imm & MASK, imm
                sub = False
            else:
                bb, sbb = b, sb
                sub = (f7 == 0x20 and f3 == 0)
            sh = bb & 31
            if f3 == 0:
                v = a - bb if sub else a + bb
            elif f3 == 1:
                v = a << sh
            elif f3 == 2:
                v = int(sa < sbb)
            elif f3 == 3:
                v = int(a < (bb & MASK))
            elif f3 == 4:
                v = a ^ bb
            elif f3 == 5:
                v = (sa >> sh) if (inst >> 30) & 1 else (a >> sh)
            elif f3 == 6:
                v = a | bb
            else:
                v = a & bb
            self.w(rd, v)
        else:
            raise ValueError(f"opcode non géré {op:#x} à pc={self.pc:#x}")
        self.pc = npc

    def run(self, limit=100000):
        for _ in range(limit):
            before = self.pc
            self.step()
            if self.pc == before:      # boucle sur place : fin
                return
        raise RuntimeError("pas de fin")


def main():
    seed, outdir = int(sys.argv[1]), sys.argv[2]
    n = int(sys.argv[3]) if len(sys.argv) > 3 else 600
    cut = int(sys.argv[4]) if len(sys.argv) > 4 else None
    prog = gen(seed, n, cut)
    for k in range(4):
        with open(f"{outdir}/program{k}.hex", "w") as f:
            for w in prog:
                f.write(f"{(w >> (8 * k)) & 0xFF:02x}\n")
    replay = None
    rp = os.environ.get("REPLAY")                    # A3.2 : journal du matériel (lignes « M <mot> <hex> » de actual.txt)
    if rp:
        mem = {}
        for line in open(rp):
            if line.startswith("M "):
                _, a, v = line.split()
                mem[int(a)] = int(v, 16)
        base = LOG_BASE // 4
        cnt = mem[base + 2]
        replay = [mem[base + 3 + 2 * k] for k in range(cnt) if mem[base + 4 + 2 * k] == 0x80000007]
    ref = Ref(prog, replay)
    ref.run()
    if replay is not None:
        assert not ref.replay, f"interruptions MTI non rejouées : {[hex(x) for x in ref.replay]}"
    assert ref.load(LOG_BASE + 8, 4) <= LOG_MAX, "journal plein"
    with open(f"{outdir}/expected.txt", "w") as f:
        for lo, hi in ((DATA_LO, DATA_HI), (LOG_BASE, LOG_BASE + LOG_BYTES), (RESULT_BASE, RESULT_BASE + 4 * (32 + N_RB_DUMP))):
            for a in range(lo, hi, 4):
                f.write(f"M {a // 4} {ref.load(a, 4):08x}\n")


if __name__ == "__main__":
    main()
