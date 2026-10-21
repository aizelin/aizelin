#!/usr/bin/env python3
"""Branche un émetteur série (hw/rtl/uart_tx.v) sur le port de sortie 0x1001200c de system.v.

Chaque écriture du consommateur sur ce registre émet l'octet 23:16 de la donnée sur la broche `uart_tx`
(en plus de l'affichage sur les LED).  Appelé par fix-system-ram.py ; utilisable seul :
Usage : add-uart.py <system.v d'entrée> <system.v de sortie> [DIV]
"""
import os
import sys


def add_uart(s, uart_src, div=27):
    def once(old, new):
        nonlocal s
        assert s.count(old) == 1, f"motif introuvable ou multiple : {old[:50]!r}"
        s = s.replace(old, new)

    once("  output reg lightbulb = 0\n);", "  output reg lightbulb = 0,\n  output wire uart_tx\n);")
    once("  reg [5:0] cnt = 0;\n",
         "  uart_tx #(.DIV(%d)) uart(.clk(clk),\n"
         "    .wr(en_obtain_rq_get && mem_rq_iswrite && mem_rq_addr == 32'h1001200c),\n"
         "    .data(mem_rq_data[23:16]), .tx(uart_tx));\n"
         "  reg [5:0] cnt = 0;\n" % div)
    return s.rstrip("\n") + "\n\n" + uart_src


def default_uart_path():
    return os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "hw", "rtl", "uart_tx.v")


if __name__ == "__main__":
    src = open(sys.argv[1], encoding="utf-8").read()
    div = int(sys.argv[3]) if len(sys.argv) > 3 else 27
    out = add_uart(src, open(default_uart_path(), encoding="utf-8").read(), div)
    open(sys.argv[2], "w", encoding="utf-8", newline="\n").write(out)
