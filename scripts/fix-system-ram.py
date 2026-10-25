#!/usr/bin/env python3
"""Corrige la RAM de system.v (bedrock2, processor/integration) pour les écritures partielles.

Sémantique de la mémoire de Kami (Kami/Ex/SC.v, `memStoreBytes`) : pour j = 0..3, si byteEn[j]
alors l'octet j de la donnée est écrit à l'adresse addr + j (addr quelconque, non alignée).
Dans system.v, la voie i (i-ième octet du mot) reçoit l'octet (i - addr[1:0]) mod 4 de la donnée
(c'est correct), mais son autorisation d'écriture est `write_byte_enable[i]` au lieu de
`write_byte_enable[(i - addr[1:0]) mod 4]`. Les écritures de mot (byteEn = 1111) ne sont pas
touchées ; `sb` à un décalage 1, 2, 3 et `sh` à un décalage 2 écrivent dans le mauvais octet.

Depuis T13 (2026-10-25), le patch patches/bedrock2/0008 (appliqué par scripts/j0-build.sh) corrige
system.v à la source ; sur un arbre ainsi patché, ce script ne change plus la RAM et ajoute seulement
le CLINT (et l'émetteur série si UART=1). Il corrige encore un system.v d'origine.

Usage : fix-system-ram.py <system.v> <system.v du système>
"""
import re
import sys

s = open(sys.argv[1], encoding="utf-8").read()
n = 0
for i in range(4):
    old = f"if (write_byte_enable[{i}]) begin"
    new = f"if (write_byte_enable[2'd{i} - rq_align]) begin"
    if s.count(new) == 1 and s.count(old) == 0:
        continue  # déjà corrigé (patch bedrock2 0008)
    assert s.count(old) == 1, f"motif introuvable pour la voie {i}"
    s = s.replace(old, new)
    n += 1
# J3b/A3.2 : le CLINT (hw/rtl/clint.v) est branché dans le même system.v ; NO_CLINT=1 pour l'omettre
# (comparaison avec l'ancien Verilog de la démo ampoule, qui n'a pas d'entrée mtip).
import importlib.util
import os
if os.environ.get("NO_CLINT") != "1":
    here = os.path.dirname(os.path.abspath(__file__))
    spec = importlib.util.spec_from_file_location("add_clint", os.path.join(here, "add-clint.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    s = mod.add_clint(s, open(mod.default_clint_path(), encoding="utf-8").read())
# Démo sur carte (J7) : émetteur série sur le port de sortie ; UART=1 pour l'inclure (DIV = cycles par bit)
if os.environ.get("UART", "0") == "1":
    here = os.path.dirname(os.path.abspath(__file__))
    spec = importlib.util.spec_from_file_location("add_uart", os.path.join(here, "add-uart.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    s = mod.add_uart(s, open(mod.default_uart_path(), encoding="utf-8").read(), int(os.environ.get("UART_DIV", "27")))
open(sys.argv[2], "w", encoding="utf-8", newline="\n").write(s)
print(f"{n} autorisations corrigées" + (" (RAM déjà corrigée à la source, patch bedrock2 0008)" if n == 0 else ""))
