#!/usr/bin/env python3
"""Première divergence, pas à pas, entre l'interpréteur de verif/rv32i-random/gen.py (la référence, que le matériel
reproduit) et le modèle officiel Sail, sur un programme de gen.py (docs/spec-sail.md §3).

Usage : scripts/sail-diff.py GRAINE DOSSIER SAIL CONFIG [instructions=600]
  variantes du générateur dans l'environnement (GEN_CSR, GEN_TRAP, GEN_IRQ, GEN_PMP, GEN_SAIL) ; CONFIG : configuration
  du cœur produite par scripts/sail-config.py.  Écrit dans DOSSIER le programme, l'ELF et la trace de Sail
  (--trace-instr --trace-reg --trace-csr --trace-exception) ; sortie 1 et contexte de la divergence s'il y en a une.

Les deux traces sont alignées instruction par instruction (un trap compte comme le pas de l'instruction qui le lève ;
Sail rattache un fetch refusé au pas précédent, la référence en fait un pas à part) et les bancs de registres complets
sont comparés après chaque pas.
"""
import importlib.util
import os
import re
import subprocess
import sys

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
seed, d, sail, cfg = int(sys.argv[1]), sys.argv[2], sys.argv[3], sys.argv[4]
n = int(sys.argv[5]) if len(sys.argv) > 5 else 600
spec = importlib.util.spec_from_file_location("gen", os.path.join(root, "verif/rv32i-random/gen.py"))
gen = importlib.util.module_from_spec(spec)
spec.loader.exec_module(gen)
os.makedirs(d, exist_ok=True)
prog = gen.gen(seed, n, None)
open(d + "/prog.bin", "wb").write(b"".join(w.to_bytes(4, "little") for w in prog))
halt = 4 * max(i for i, w in enumerate(prog) if w == 0x6F)         # boucle de fin : dernier jal x0, 0
open(d + "/p.S", "w").write('.section .text.init,"ax"\n.globl rvtest_entry_point\nrvtest_entry_point:\n.incbin "prog.bin"\n')
subprocess.run(["riscv64-unknown-elf-gcc", "-march=rv32im", "-mabi=ilp32", "-nostdlib", "-nostartfiles", "-T",
                os.path.join(root, "verif/arch-test/link_hw.ld"), "p.S", "-o", "prog.elf"], cwd=d, check=True)
tr = subprocess.run([sail, "--config", cfg, "--stop-at-pc", hex(halt), "--inst-limit", "200000", "--trace-instr",
                     "--trace-reg", "--trace-csr", "--trace-exception", "prog.elf"], cwd=d, capture_output=True, text=True).stdout
open(d + "/sail.trace", "w").write(tr)

# trace de Sail : une entrée par instruction (pc, texte, écritures de registres, lignes de CSR et d'exceptions)
S = []
for line in tr.splitlines():
    m = re.match(r"\[\d+\] \[(\w)\]: 0x([0-9A-Fa-f]+) \(0x([0-9A-Fa-f]+)\) (.*)", line)
    if m:
        S.append({"pc": int(m.group(2), 16), "mode": m.group(1), "asm": m.group(4).strip(), "w": {}, "extra": []})
        continue
    m = re.match(r"x(\d+) <- 0x([0-9A-Fa-f]+)", line)
    if m and S:
        S[-1]["w"][int(m.group(1))] = int(m.group(2), 16)
    elif S and line.strip():
        S[-1]["extra"].append(line.strip())
S2 = []
for s in S:
    S2.append(s)
    for x in s["extra"]:
        m = re.search(r"exc#fetch-access-fault.*?tval=0x([0-9A-Fa-f]+)", x)
        if m:
            S2.append({"pc": int(m.group(1), 16), "mode": "U", "asm": "(fetch refusé)", "w": {}, "extra": []})
S = S2

# référence : un pas de Ref.step par instruction
ref = gen.Ref(prog)
R = []
for _ in range(200000):
    pc, x0 = ref.pc, ref.x[:]
    inst = ref.load(pc, 4)
    ref.step()
    if ref.pc == pc:
        break
    R.append({"pc": pc, "inst": inst, "w": {i: ref.x[i] for i in range(32) if ref.x[i] != x0[i]}, "npc": ref.pc,
              "cause": ref.csr.get(0x342)})

sregs, rregs = [0] * 32, [0] * 32
for k in range(min(len(S), len(R))):
    for i, v in S[k]["w"].items():
        if i:
            sregs[i] = v
    for i, v in R[k]["w"].items():
        rregs[i] = v
    if S[k]["pc"] != R[k]["pc"] or sregs != rregs:
        print("graine %d : première divergence au pas %d ; registres différents (Sail, référence) : %s" %
              (seed, k, {i: (hex(sregs[i]), hex(rregs[i])) for i in range(32) if sregs[i] != rregs[i]}))
        for j in range(max(0, k - 3), min(k + 2, len(S), len(R))):
            print("  %s pas %d  Sail pc %08x [%s] %-34s w=%s %s" % ("→" if j == k else " ", j, S[j]["pc"], S[j]["mode"],
                  S[j]["asm"][:34], {i: hex(v) for i, v in S[j]["w"].items()}, "; ".join(S[j]["extra"])[:160]))
            print("           réf  pc %08x inst %08x w=%s → pc %08x mcause %s" % (R[j]["pc"], R[j]["inst"],
                  {i: hex(v) for i, v in R[j]["w"].items()}, R[j]["npc"], hex(R[j]["cause"] or 0)))
        sys.exit(1)
print("graine %d : aucune divergence sur %d pas (Sail %d, référence %d)" % (seed, min(len(S), len(R)), len(S), len(R)))
