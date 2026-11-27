#!/usr/bin/env python3
"""Compare program0..3.hex (image réelle) aux valeurs de Coq : code (entry/exit/tramp/kernel) et données
initiales du noyau (cur, contextes, files, tables, arguments), telles que les modélise KImageEx.dynboot_img.
Usage : check-image.py DOSSIER   (DOSSIER contient program*.hex et les *.txt écrits par KImage.v, voir demo.sh)
Optionnel : BOOT=boot.bin PROD=producer.bin CONS=consumer.bin comparent aussi l'amorce et le code utilisateur."""
import os, re, sys

d = sys.argv[1]
ram = bytearray(1 << 15)
for k in range(4):
    lines = open("%s/program%d.hex" % (d, k)).read().split()
    assert len(lines) == len(ram) // 4, (k, len(lines))
    for i, l in enumerate(lines):
        ram[4 * i + k] = int(l, 16)

def words(name):
    txt = open("%s/%s.txt" % (d, name)).read()
    return [int(x) for x in re.findall(r"-?\d+", re.sub(r"^\s*:.*$", "", txt, flags=re.M))]

def at(addr, n):
    return [int.from_bytes(ram[addr + 4 * i: addr + 4 * i + 4], "little") for i in range(n)]

covered = []
def check(label, addr, expected):
    expected = [w & 0xFFFFFFFF for w in expected]
    got = at(addr, len(expected))
    if got != expected:
        bad = [i for i in range(len(expected)) if got[i] != expected[i]][:3]
        print("DIFFÉRENCE %s à %#x (mots %s)" % (label, addr, bad)); sys.exit(1)
    covered.append((addr, addr + 4 * len(expected)))
    print("ok  %-9s %#06x  %d mots" % (label, addr, len(expected)))

check("entry", 0x100, words("entry"))
check("exit", 0x1A8, words("exit"))
check("tramp", 0x250, words("tramp"))
check("kernel", 0x280, words("kernel"))
check("snip", 0x60, words("snip"))
check("cur", 0x800, words("cur"))
check("ctxs", 0x840, words("ctxs"))
check("files", 0xA00, [0] * 10)
t = re.findall(r"\[([^\]]*)\]", open(d + "/tabs.txt").read())
for name, a, s in zip(("doms", "srcs", "dsts"), (0xA40, 0xA50, 0xA60), t):
    check(name, a, [int(x) for x in s.split(";")])
check("args", 0x1800, words("args"))
for env, addr in (("BOOT", 0), ("BOOT2", 0xD8), ("PROD", 0x2000), ("CONS", 0x3000)):
    if os.environ.get(env):
        b = open(os.environ[env], "rb").read()
        assert bytes(ram[addr:addr + len(b)]) == b, "DIFFÉRENCE " + env
        covered.append((addr, addr + len(b)))
        print("ok  %-9s %#06x  %d octets" % (env.lower(), addr, len(b)))
# tout octet non couvert doit être nul
for i, v in enumerate(ram):
    if v and not any(a <= i < b for a, b in covered):
        print("DIFFÉRENCE : octet non nul hors régions connues à %#x" % i); sys.exit(1)
print("OK : l'image correspond aux valeurs de Coq")
