#!/usr/bin/env python3
"""Ajoute le fil d'interruption `mtip` à Top.bsv (J3b/A3.2).

Le module de tête extrait `mkProc` reçoit une fonction `irqIn` de plus (appel d'une méthode
externe booléenne : c'est ainsi que l'imprimeur Bluespec traduit le `Nondet` de la règle
`irqSample`, voir patches/kami/0009). Cette fonction lit un fil alimenté par une méthode
`setMtip` de `mkTop` ; le CLINT de system.v l'appelle à chaque cycle (scripts/add-clint.py).

Écart de confiance T3/T6 : ce fil est la seule entrée du coeur hors mémoire ; la plateforme le
traite comme un oracle.

Usage : patch-top-bsv.py <Top.bsv (modifié sur place)> <Proc.bsv (lu)>
"""
import re
import sys

top_path, proc_path = sys.argv[1], sys.argv[2]
top = open(top_path, encoding="utf-8").read()
proc = open(proc_path, encoding="utf-8").read()

# ordre des paramètres de mkProc, relevé dans le fichier extrait
m = re.search(r"module mkProc#\((.*?)\)\s*\(", proc, re.S)
assert m, "en-tête de mkProc introuvable"
names = re.findall(r"function\s+(?:ActionValue#\(.*?\)|Action)\s+(\w+)\s*\(", m.group(1))
assert "irqIn" in names, f"paramètre irqIn absent de mkProc : {names}"
actual = {"irqIn": "irqIn", "deq_rsToProc": "procRs", "enq_rqFromProc": "procRq"}
assert set(names) == set(actual), f"paramètres inattendus : {names}"
call = ", ".join(actual[n] for n in names)

def once(old, new):
    global top
    assert top.count(old) == 1, f"motif introuvable ou multiple : {old[:50]!r}"
    top = top.replace(old, new)

once("interface ForDRAM;\n    interface Get#(MemRq) obtain_rq;\n    interface Put#(MemRs) send_rs;\n",
     "interface ForDRAM;\n    interface Get#(MemRq) obtain_rq;\n    interface Put#(MemRs) send_rs;\n"
     "    // J3b/A3.2 : fil d'interruption de timer, alimenté par le CLINT de system.v\n"
     "    (* always_ready *) method Action setMtip(Bool v);\n")
once("    FIFO#(MemRs) rss <- mkFIFO();\n",
     "    FIFO#(MemRs) rss <- mkFIFO();\n"
     "    Wire#(Bool) mtipW <- mkDWire(False);\n\n"
     "    function ActionValue#(Bool) irqIn ();\n"
     "        return (actionvalue\n"
     "                    return mtipW;\n"
     "                endactionvalue);\n"
     "    endfunction\n")
once("    Empty proc <- mkProc (procRs, procRq);\n",
     f"    Empty proc <- mkProc ({call});\n")
# la méthode, juste avant « endmodule: mkTop »
once("endmodule: mkTop\n",
     "    method Action setMtip(Bool v);\n        mtipW <= v;\n    endmethod\n\nendmodule: mkTop\n")
open(top_path, "w", encoding="utf-8", newline="\n").write(top)
print(f"Top.bsv : fil mtip ajouté, mkProc ({call})")
