#!/usr/bin/env python3
"""Banc de la porte de demarrage (sw/boot-porte/, verifieur sw/sha512/ compile avec -DGATE) sur l'interpreteur de image-emu.py.
Image de test : verifieur a 0x0000, descripteur 0x3F00 (adresse, longueur), charge a 0x2000, empreinte epinglee = SHA-512 de la charge.
Porte : la charge n'est jamais executee si le hachage differe. Controle : charge valide -> 'Y' puis le message de la charge ;
charge alteree d'un bit (chaque octet, ou un echantillon) ou empreinte alteree -> 'N' seul, et AUCUN pc dans la charge a aucun pas.
Usage : boot-porte-emu.py sha512.elf sha512.bin payload.bin [DOSSIER_HEX : ecrit les images pour Verilator]"""
import hashlib
import importlib.util
import os
import random
import subprocess
import sys

here = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("image_emu", os.path.join(here, "image-emu.py"))
emu = importlib.util.module_from_spec(spec)
spec.loader.exec_module(emu)
DESC, PAY, PAYEND = 0x3F00, 0x2000, 0x3000
MSG = "Hello payload\n"


def symbol(elf, name):
    for l in subprocess.check_output(["riscv64-unknown-elf-nm", elf], text=True).splitlines():
        a, _, n = l.split()
        if n == name:
            return int(a, 16)
    raise SystemExit("symbole %s absent" % name)


def run(code, pin_addr, pinned, pay, limit):
    ram = bytearray(emu.RAM)
    ram[:len(code)] = code
    ram[pin_addr:pin_addr + 64] = pinned
    ram[PAY:PAY + len(pay)] = pay
    ram[DESC:DESC + 8] = PAY.to_bytes(4, "little") + len(pay).to_bytes(4, "little")
    cpu = emu.Cpu(ram)
    first_pay, steps = None, 0
    for steps in range(1, limit + 1):
        if PAY <= cpu.pc < PAYEND and first_pay is None:
            first_pay = steps          # instruction de la charge sur le point d'etre retiree
        cpu.step()
        if len(cpu.out) == 1 + len(MSG):
            break
    assert not cpu.traps, cpu.traps
    return cpu.out, first_pay, steps


def write_hex(top, code, pin, pinned, pay):
    """Images au format de system.v (program0..3.hex) : valide ($top/valide), charge alteree ($top/falsifiee)."""
    for name, p in (("valide", pay), ("falsifiee", bytes([pay[0] ^ 1]) + pay[1:])):
        ram = bytearray(emu.RAM)
        ram[:len(code)] = code
        ram[pin:pin + 64] = pinned
        ram[PAY:PAY + len(p)] = p
        ram[DESC:DESC + 8] = PAY.to_bytes(4, "little") + len(p).to_bytes(4, "little")
        os.makedirs("%s/%s" % (top, name), exist_ok=True)
        for k in range(4):
            open("%s/%s/program%d.hex" % (top, name, k), "w").write("".join("%02x\n" % ram[4 * i + k] for i in range(emu.RAM // 4)))


def main():
    elf, binf, payf = sys.argv[1:4]
    code, pay, pin = open(binf, "rb").read(), open(payf, "rb").read(), symbol(elf, "pinned")
    hexdir = sys.argv[4] if len(sys.argv) > 4 else None
    d = hashlib.sha512(pay).digest()
    want = [ord("Y") << 16] + [ord(c) << 16 for c in MSG]
    if hexdir:
        write_hex(hexdir, code, pin, d, pay)
        return
    out, fp, steps = run(code, pin, d, pay, 2_000_000)
    assert out == want, out
    print("VALIDE : sortie %r ; 1re instruction de la charge au pas %d (verifieur : %d instructions, borne 9x = %d cycles)" % ("".join(chr(v >> 16) for v in out), fp, fp - 1, 9 * (fp - 1)))
    n = 0
    random.seed(12)
    cases = [("empreinte", pay, bytes(d[:5]) + bytes([d[5] ^ 1]) + d[6:])]
    for i in range(len(pay)):
        b = bytearray(pay)
        b[i] ^= 1 << random.randrange(8)
        cases.append(("octet %d de la charge" % i, bytes(b), d))
    for what, p, dd in cases:
        out, fp, steps = run(code, pin, dd, p, 120_000 + 4 * len(pay) * 120)
        assert out == [ord("N") << 16], (what, out)
        assert fp is None, "charge executee (%s) au pas %d" % (what, fp)
        n += 1
    print("FALSIFIEE : %d cas (chaque octet de la charge altere d'un bit, empreinte alteree) : 'N' seul, aucune instruction de la charge" % n)
    print("PORTE OK")


if __name__ == "__main__":
    main()
