#!/usr/bin/env python3
"""Branche le CLINT (hw/rtl/clint.v) dans system.v (bedrock2, processor/integration), J3b/A3.2.

  - une instance `clint` voit les requêtes mémoire du coeur ; elle répond « instantanément »
    (comme les périphériques GPIO/SPI déjà présents) pour ses quatre registres ;
  - son fil `mtip` est relié aux entrées `EN_setMtip`/`setMtip_v` de `mkTop` (méthode ajoutée à
    Top.bsv par scripts/patch-top-bsv.py) ;
  - le texte du module `clint` est ajouté à la fin de system.v, de sorte que tous les scripts de
    simulation et de synthèse qui lisent system.v n'ont pas de fichier de plus à connaître.

Appelé par fix-system-ram.py (qui produit déjà le system.v utilisé partout) ; utilisable seul :
Usage : add-clint.py <system.v d'entrée> <system.v de sortie>
"""
import os
import sys


def add_clint(s, clint_src):
    def once(old, new):
        nonlocal s
        assert s.count(old) == 1, f"motif introuvable ou multiple : {old[:50]!r}"
        s = s.replace(old, new)

    once("  wire [31:0] instant_rs;\n",
         "  wire [31:0] instant_rs;\n"
         "  wire clint_hit, clint_mtip;\n"
         "  wire [31:0] clint_rdata;\n"
         "  clint clint(.clk(clk), .resetn(resetn), .en(en_obtain_rq_get), .iswrite(mem_rq_iswrite),\n"
         "              .addr(mem_rq_addr), .wdata(mem_rq_data), .hit(clint_hit), .rdata(clint_rdata),\n"
         "              .mtip(clint_mtip));\n")
    once("  mkTop mkTop(.CLK(clk),\n",
         "  mkTop mkTop(.CLK(clk),\n              .EN_setMtip(1'b1),\n              .setMtip_v(clint_mtip),\n")
    once("  assign instant_rs_en = en_obtain_rq_get && (",
         "  assign instant_rs_en = clint_hit || en_obtain_rq_get && (")
    once("    : mem_rq_addr == 32'h10012038 ? 0\n",
         "    : clint_hit ? clint_rdata\n    : mem_rq_addr == 32'h10012038 ? 0\n")
    return s.rstrip("\n") + "\n\n" + clint_src


def default_clint_path():
    here = os.path.dirname(os.path.abspath(__file__))
    return os.path.join(here, "..", "hw", "rtl", "clint.v")


if __name__ == "__main__":
    src = open(sys.argv[1], encoding="utf-8").read()
    clint = open(default_clint_path(), encoding="utf-8").read()
    open(sys.argv[2], "w", encoding="utf-8", newline="\n").write(add_clint(src, clint))
    print("CLINT branché")
