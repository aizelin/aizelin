#!/usr/bin/env python3
"""Banc de test du verificateur SHA-512 (sw/sha512/) sur l'interpreteur de scripts/image-emu.py (RV32IM, mode M).

Pour chaque vecteur : charge sha512.bin a l'adresse 0, ecrit le descripteur (0x3F00 : adresse, longueur) et la charge
a 0x4000, remplace l'empreinte epinglee (symbole `pinned`) par hashlib.sha512, execute jusqu'a l'ecriture sur le port,
puis controle : verdict OK, empreinte calculee = hashlib, un octet de la charge ou de l'empreinte altere => refus.
Vecteurs FIPS 180-4 : "abc", chaine vide, 112 octets ; puis longueurs autour des frontieres de bloc et aleatoires.
Sortie : instructions executees par vecteur (le cout en cycles s'en deduit avec la borne de 9 cycles par instruction).
Usage : sha512-emu.py sha512.elf sha512.bin"""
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

DESC, VERDICT, DIGEST, MSG = 0x3F00, 0x3FF0, 0x3F80, 0x4000
OK = 0x4F4B4F4B


def symbol(elf, name):
    for l in subprocess.check_output(["riscv64-unknown-elf-nm", elf], text=True).splitlines():
        a, _, n = l.split()
        if n == name:
            return int(a, 16)
    raise SystemExit("symbole %s absent" % name)


def run(code, pin_addr, msg, pinned, limit=20_000_000):
    ram = bytearray(emu.RAM)
    ram[:len(code)] = code
    ram[pin_addr:pin_addr + 64] = pinned
    ram[MSG:MSG + len(msg)] = msg
    ram[DESC:DESC + 8] = MSG.to_bytes(4, "little") + len(msg).to_bytes(4, "little")
    cpu = emu.Cpu(ram)
    for i in range(limit):
        cpu.step()
        if cpu.out:
            break
    else:
        raise SystemExit("pas de verdict en %d instructions" % limit)
    verdict = int.from_bytes(cpu.ram[VERDICT:VERDICT + 4], "little")
    dig = b"".join(int.from_bytes(cpu.ram[DIGEST + 4 * k:DIGEST + 4 * k + 4], "little").to_bytes(4, "big") for k in range(16))
    assert cpu.out == [(ord("Y") if verdict == OK else ord("N")) << 16], cpu.out
    assert not cpu.traps, cpu.traps
    return verdict, dig, i + 1


def main():
    elf, binf = sys.argv[1:3]
    code, pin = open(binf, "rb").read(), symbol(elf, "pinned")
    fips = [(b"abc", "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f"),
            (b"", "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e"),
            (b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu",
             "8e959b75dae313da8cf4f72814fc143f8f7779c6eb9f7fa17299aeadb6889018501d289e4900f7e4331b99dec4b5433ac7d329eeb6dd26545e96e55b874be909")]
    random.seed(512)
    cases = [(m, bytes.fromhex(h)) for m, h in fips]
    for m, h in fips:
        assert hashlib.sha512(m).hexdigest() == h
    for n in (1, 111, 112, 113, 127, 128, 129, 239, 240, 255, 256, 257, 1000, 4096):
        m = bytes(random.randrange(256) for _ in range(n))
        cases.append((m, hashlib.sha512(m).digest()))
    for m, d in cases:
        v, dig, ins = run(code, pin, m, d)
        assert dig == hashlib.sha512(m).digest(), "empreinte fausse pour n=%d" % len(m)
        assert v == OK, "verdict refuse pour n=%d" % len(m)
        # alterations : un bit de l'empreinte epinglee, un octet de la charge
        bad = bytearray(d)
        bad[random.randrange(64)] ^= 1 << random.randrange(8)
        assert run(code, pin, m, bytes(bad))[0] != OK, "empreinte alteree acceptee"
        if m:
            mm = bytearray(m)
            mm[random.randrange(len(m))] ^= 1 << random.randrange(8)
            assert run(code, pin, bytes(mm), d)[0] != OK, "charge alteree acceptee"
        print("n=%5d : OK, %9d instructions (%.0f / octet), borne cycles 9x = %d" % (len(m), ins, ins / max(len(m), 1), 9 * ins))
    print("TOUS LES VECTEURS PASSENT (%d cas, dont 3 FIPS 180-4, chacun avec empreinte et charge alterees refusees)" % len(cases))


if __name__ == "__main__":
    main()
