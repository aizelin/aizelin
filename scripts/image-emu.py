#!/usr/bin/env python3
"""Exécute l'image système réelle (proofs/kernel/KImageWords.v) sur un interpréteur RV32IM + Zicsr écrit
indépendamment de Coq, de Kami et de Verilator, et contrôle les énoncés vérifiés sur la sortie :

  * C6 : les seules écritures d'entrée-sortie sont sur 0x1001200c, de valeurs msg[i] << 16 dans l'ordre,
    msg = « Hello from CompCert\\n » répété ;
  * C7 (observable) : le nombre de caractères écrits croît avec le nombre d'instructions ;
  * C4 : aucun accès hors de la RAM [0, 0x8000) ou du port ; aucune faute PMP (causes 1, 5, 7) ; les seules
    traps sont des ecall de mode U (cause 8) ; aucune interruption (mstatus.MIE reste 0).

Interpréteur : mode M/U, CSR mstatus/mtvec/mscratch/mepc/mcause/mtval + pmpcfg0 et pmpaddr0..3 (TOR), la PMP
ne contraint que le mode U (comme T-priv : pas de verrou), faute de fetch de cause 1 (C4b).  Aucune
confiance accordée au processeur Kami : c'est un contrôle croisé, pas une preuve.

Interruptions (ajout exec-invariants, voir docs/exec-invariants.md) : CSR mie (0x304) et mip (0x344), entrée en interruption
machine, minuteur CLINT (mtime, mtimecmp, msip).  Sémantique : proofs/priv/PrivPlatform.v l.279-313 (irq_pend, irq_takenR,
irq_code, irq_final) et CsrSpec.v l.705 (mip_word : seul MSIP est lisible, en lecture seule l.740).  Le fil MTIP est un oracle
dans la spécification : ici `timer_wire(pas)` (par défaut le comparateur mtime >= mtimecmp, mtime = nombre de pas).

Usage : image-emu.py [--instrs N] [KImageWords.v | DOSSIER_DE_program*.hex]"""
import os
import re
import sys

RAM = 1 << 16
OUT = 0x1001200C
CLINT_MSIP, CLINT_CMP, CLINT_TIME = 0x02000000, 0x02004000, 0x0200BFF8
MSG = b"Hello from CompCert\n"
M32 = 0xFFFFFFFF


def sx(v, b):
    v &= (1 << b) - 1
    return v - (1 << b) if v >> (b - 1) else v


def load_image(path):
    txt = open(path).read()
    m = re.search(r"img_words : list Z := \[(.*?)\]\.", txt, re.S)
    ws = [int(x, 16) for x in re.findall(r"0x[0-9a-fA-F]+", m.group(1))]
    assert len(ws) == RAM // 4, len(ws)
    ram = bytearray(RAM)
    for i, w in enumerate(ws):
        ram[4 * i:4 * i + 4] = w.to_bytes(4, "little")
    return ram


def load_hex(d):
    """Image au format de system.v : program0..3.hex (une ligne par octet, quatre voies)."""
    ram = bytearray(RAM)
    for k in range(4):
        lines = open("%s/program%d.hex" % (d, k)).read().split()
        assert len(lines) == RAM // 4
        for i, l in enumerate(lines):
            ram[4 * i + k] = int(l, 16)
    return ram


class Fault(Exception):
    def __init__(self, cause, tval=0):
        self.cause, self.tval = cause, tval


class Violation(Exception):
    pass


class Cpu:
    def __init__(self, ram):
        self.ram, self.x, self.pc, self.priv = ram, [0] * 32, 0, 3
        self.csr = {0x300: 0, 0x305: 0, 0x340: 0, 0x341: 0, 0x342: 0, 0x343: 0, 0x3A0: 0, 0x304: 0,
                    0x3B0: 0, 0x3B1: 0, 0x3B2: 0, 0x3B3: 0}
        self.out, self.traps = [], {}
        self.mmio_other = 0
        self.steps, self.msip, self.mtimecmp = 0, 0, (1 << 64) - 1
        self.timer_wire = None        # oracle MTIP : fonction pas -> bool ; None = comparateur CLINT seul
        self.irqs = {}
        self.fetch_log = None         # hook facultatif : appelé (pc, mot) avant exécution

    def mtip(self):
        w = bool(self.timer_wire(self.steps)) if self.timer_wire else False
        return w or self.steps >= self.mtimecmp

    def clint_read(self, a):
        if a == CLINT_MSIP:
            return self.msip
        if a in (CLINT_CMP, CLINT_CMP + 4):
            return (self.mtimecmp >> (32 * ((a - CLINT_CMP) // 4))) & M32
        if a in (CLINT_TIME, CLINT_TIME + 4):
            return (self.steps >> (32 * ((a - CLINT_TIME) // 4))) & M32
        return None

    def clint_write(self, a, v):
        if a == CLINT_MSIP:
            self.msip = v & 1
        elif a in (CLINT_CMP, CLINT_CMP + 4):
            sh = 32 * ((a - CLINT_CMP) // 4)
            self.mtimecmp = (self.mtimecmp & ~(M32 << sh)) | ((v & M32) << sh)
        else:
            return False
        return True

    def irq_cause(self):
        """irq_pend / irq_takenR / irq_code de PrivPlatform.v : MSI (3) l'emporte sur MTI (7) ; U toujours, M si MIE."""
        mie, ms = self.csr[0x304], self.csr[0x300]
        msi = bool(mie & 8) and self.msip == 1
        mti = bool(mie & 0x80) and self.mtip()
        if not (msi or mti):
            return None
        if self.priv == 3 and not (ms >> 3) & 1:
            return None
        return 3 if msi else 7

    # ---- PMP (TOR, quatre entrées, mode U seulement) ----
    def pmp_ok(self, addr, n, need):
        if self.priv == 3:
            return True
        cfg = self.csr[0x3A0]
        lo = 0
        for i in range(4):
            c = (cfg >> (8 * i)) & 0xFF
            hi = (self.csr[0x3B0 + i] << 2) & M32
            if (c >> 3) & 3 == 1 and lo <= addr and addr + n <= hi:       # A = TOR
                # accès partiellement dans la région : refus (non occurrent sur des accès alignés)
                return bool(c & need)
            lo = hi
        return False

    def read(self, a, n, kind):
        need = 4 if kind == "x" else 1
        if not self.pmp_ok(a, n, need):
            raise Fault(1 if kind == "x" else 5, a)
        if a % n:
            raise Fault(4, a)
        if self.priv == 3 and n == 4 and (a & ~7) in (CLINT_MSIP & ~7, CLINT_CMP, CLINT_TIME):
            v = self.clint_read(a)
            if v is not None:
                return v
        if a + n <= RAM:
            return int.from_bytes(self.ram[a:a + n], "little")
        raise Violation("lecture hors RAM à %#x (pc %#x)" % (a, self.pc))

    def write(self, a, n, v):
        if not self.pmp_ok(a, n, 2):
            raise Fault(7, a)
        if a % n:
            raise Fault(6, a)
        if a == OUT and n == 4:
            self.out.append(v & M32)
            return
        if n == 4 and self.clint_write(a, v):
            return
        if a + n <= RAM:
            self.ram[a:a + n] = (v & ((1 << (8 * n)) - 1)).to_bytes(n, "little")
            return
        raise Violation("écriture hors RAM/port à %#x (pc %#x)" % (a, self.pc))

    # ---- CSR ----
    def csr_rw(self, num, op, src, rd, imm_zero):
        if self.priv != 3 or (num not in self.csr and num != 0x344):
            raise Fault(2, 0)
        old = self.msip << 3 if num == 0x344 else self.csr[num]
        if num == 0x344:
            return old                                      # mip : MSIP en lecture seule (CsrSpec.v l.740), MTIP non lu
        if op == 1:
            new = src
        elif op == 2:
            new = old | src
        else:
            new = old & ~src
        write = op == 1 or not imm_zero
        if write:
            if num == 0x300:                       # mstatus : MIE, MPIE, MPP seuls (WARL)
                new &= 0x1888
            elif num == 0x304:                     # mie : MSIE, MTIE, MEIE (PrivPlatform.v l.14-15)
                new &= 0x888
            elif num == 0x305:
                new &= ~3
            elif num == 0x341:
                new &= ~1
            self.csr[num] = new & M32
        return old

    def trap(self, cause, tval):
        self.traps[cause] = self.traps.get(cause, 0) + 1
        self.csr[0x341], self.csr[0x342], self.csr[0x343] = self.pc, cause, tval
        mie = (self.csr[0x300] >> 3) & 1
        self.csr[0x300] = (self.csr[0x300] & ~0x1888) | (mie << 7) | (self.priv << 11)
        self.priv, self.pc = 3, self.csr[0x305] & ~3

    def take_irq(self, code):
        """irq_final : mepc = pc, mtval = 0, MPIE <- MIE, MIE <- 0, MPP <- mode, mode <- M, pc <- base de mtvec."""
        self.irqs[code] = self.irqs.get(code, 0) + 1
        self.csr[0x341], self.csr[0x342], self.csr[0x343] = self.pc & ~3, (1 << 31) | code, 0
        mie = (self.csr[0x300] >> 3) & 1
        self.csr[0x300] = (self.csr[0x300] & ~0x1888) | (mie << 7) | (self.priv << 11)
        self.priv, self.pc = 3, self.csr[0x305] & ~3

    def step(self):
        x = self.x
        code = self.irq_cause()
        self.steps += 1
        if code is not None:
            self.take_irq(code)
            return "irq"
        try:
            ins = self.read(self.pc, 4, "x")
            if self.fetch_log:
                self.fetch_log(self.pc, ins)
            op, rd, f3, rs1, rs2, f7 = ins & 0x7F, (ins >> 7) & 31, (ins >> 12) & 7, (ins >> 15) & 31, (ins >> 20) & 31, ins >> 25
            a, b = x[rs1], x[rs2]
            npc, val = (self.pc + 4) & M32, None
            if op == 0x37:
                val = ins & 0xFFFFF000
            elif op == 0x17:
                val = (self.pc + (ins & 0xFFFFF000)) & M32
            elif op == 0x6F:
                imm = sx(((ins >> 31) << 20) | (((ins >> 12) & 0xFF) << 12) | (((ins >> 20) & 1) << 11) | (((ins >> 21) & 0x3FF) << 1), 21)
                val, npc = npc, (self.pc + imm) & M32
                if npc & 3:
                    raise Fault(0, npc)
            elif op == 0x67:
                val, npc = npc, (a + sx(ins >> 20, 12)) & M32 & ~1
                if npc & 3:
                    raise Fault(0, npc)
            elif op == 0x63:
                imm = sx(((ins >> 31) << 12) | (((ins >> 7) & 1) << 11) | (((ins >> 25) & 0x3F) << 5) | (((ins >> 8) & 0xF) << 1), 13)
                sa, sb = sx(a, 32), sx(b, 32)
                t = {0: a == b, 1: a != b, 4: sa < sb, 5: sa >= sb, 6: a < b, 7: a >= b}[f3]
                if t:
                    npc = (self.pc + imm) & M32
                    if npc & 3:
                        raise Fault(0, npc)
            elif op == 0x03:
                ad = (a + sx(ins >> 20, 12)) & M32
                n = {0: 1, 1: 2, 2: 4, 4: 1, 5: 2}[f3]
                v = self.read(ad, n, "r")
                val = sx(v, 8 * n) & M32 if f3 < 4 else v
            elif op == 0x23:
                ad = (a + sx((f7 << 5) | rd, 12)) & M32
                self.write(ad, {0: 1, 1: 2, 2: 4}[f3], b)
            elif op in (0x13, 0x33):
                if op == 0x13:
                    b2, sh = sx(ins >> 20, 12) & M32, (ins >> 20) & 31
                    alt = f7 == 0x20 and f3 == 5
                    m_ext = False
                else:
                    b2, sh, alt, m_ext = b, b & 31, f7 == 0x20, f7 == 1
                sa, sb = sx(a, 32), sx(b2, 32)
                if m_ext:
                    val = self.muldiv(f3, a, b2)
                elif f3 == 0:
                    val = (a - b2) & M32 if (op == 0x33 and alt) else (a + b2) & M32
                elif f3 == 1:
                    val = (a << sh) & M32
                elif f3 == 2:
                    val = int(sa < sb)
                elif f3 == 3:
                    val = int(a < b2)
                elif f3 == 4:
                    val = a ^ b2
                elif f3 == 5:
                    val = (sa >> sh) & M32 if alt else a >> sh
                elif f3 == 6:
                    val = a | b2
                else:
                    val = a & b2
            elif op == 0x0F:
                pass
            elif op == 0x73:
                if f3 == 0:
                    n = ins >> 20
                    if n == 0:
                        raise Fault(8 if self.priv == 0 else 11, 0)
                    elif n == 1:
                        raise Fault(3, 0)
                    elif n == 0x302 and self.priv == 3:                      # mret
                        mpp = (self.csr[0x300] >> 11) & 3
                        mpie = (self.csr[0x300] >> 7) & 1
                        self.csr[0x300] = (self.csr[0x300] & ~0x1888) | (mpie << 3) | 0x80
                        npc, self.priv = self.csr[0x341] & ~3, mpp
                    elif n == 0x105 and self.priv == 3:                      # wfi
                        pass
                    else:
                        raise Fault(2, 0)
                else:
                    imm = f3 >= 4
                    src = rs1 if imm else a
                    val = self.csr_rw(ins >> 20, f3 & 3, src, rd, rs1 == 0)
            else:
                raise Fault(2, ins)
            if val is not None and rd:
                x[rd] = val & M32
            self.pc = npc
        except Fault as f:
            self.trap(f.cause, f.tval)
            return

    @staticmethod
    def muldiv(f3, a, b):
        sa, sb = sx(a, 32), sx(b, 32)
        if f3 == 0:
            return (a * b) & M32
        if f3 == 1:
            return ((sa * sb) >> 32) & M32
        if f3 == 2:
            return ((sa * b) >> 32) & M32
        if f3 == 3:
            return (a * b) >> 32
        if f3 in (4, 6) and b == 0:
            return M32 if f3 == 4 else a
        if f3 == 5 and b == 0:
            return M32
        if f3 == 7 and b == 0:
            return a
        if f3 == 4:
            if sa == -(1 << 31) and sb == -1:
                return a
            q = abs(sa) // abs(sb)
            return (q if (sa < 0) == (sb < 0) else -q) & M32
        if f3 == 5:
            return a // b
        if f3 == 6:
            if sa == -(1 << 31) and sb == -1:
                return 0
            r = abs(sa) % abs(sb)
            return (-r if sa < 0 else r) & M32
        return a % b


def main():
    args = sys.argv[1:]
    n = 3_000_000
    if args[:1] == ["--instrs"]:
        n, args = int(args[1]), args[2:]
    path = args[0] if args else os.path.dirname(os.path.dirname(os.path.abspath(__file__))) + "/proofs/kernel/KImageWords.v"
    cpu = Cpu(load_hex(path) if not path.endswith(".v") else load_image(path))
    marks = []
    try:
        for i in range(n):
            cpu.step()
            if (i + 1) % (n // 4) == 0:
                marks.append(len(cpu.out))
    except Violation as e:
        print("ÉCHEC (accès hors plan mémoire) :", e)
        return 1
    exp = [MSG[k % len(MSG)] << 16 for k in range(len(cpu.out))]
    ok = True
    if cpu.out != exp:
        k = next(i for i, (p, q) in enumerate(zip(cpu.out, exp)) if p != q)
        print("ÉCHEC C6 : écriture %d = %#x, attendu %#x" % (k, cpu.out[k], exp[k]))
        ok = False
    if any(c in cpu.traps for c in (1, 5, 7)) or set(cpu.traps) - {8}:
        print("ÉCHEC C4 : traps inattendues", cpu.traps)
        ok = False
    if (cpu.csr[0x300] >> 3) & 1:
        print("ÉCHEC : interruptions activées")
        ok = False
    if not (marks and marks[-1] > marks[0] > 0 or len(set(marks)) == len(marks) and marks[0] > 0):
        print("ÉCHEC C7 (observable) : la sortie n'avance pas", marks)
        ok = False
    print("%s : %d instructions, %d écritures sur le port 0x%x, traps %s, sortie aux quarts %s" % (
        "OK" if ok else "ÉCHEC", n, len(cpu.out), OUT, cpu.traps, marks))
    print("début de la sortie :", bytes(v >> 16 for v in cpu.out[:44]).decode().replace("\n", "\\n"))
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
