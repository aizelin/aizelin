#!/usr/bin/env python3
"""Corrige le modèle de simulation de Yosys 0.33 pour la netlist placée-routée de nextpnr (cells_beh.v modifié sur place).

1. TRELLIS_COMB, mode CCU2 : « wire FCO = ... » déclarait un fil local qui masquait la sortie FCO (retenues coupées) -> « assign FCO = ... ».
2. TRELLIS_FF : le paramètre SD (absent du modèle) choisit la source de la donnée : SD = "1" -> broche DI, SD = "0" -> broche M
   (constat sur la netlist : les 2 030 bascules à SD = 0 n'ont que M de connectée, les 1 877 à SD = 1 n'ont que DI).
3. TRELLIS_IO de Yosys (inout B toujours piloté) renommé : io_model.v fournit TRELLIS_IO_IN / TRELLIS_IO_OUT.

Corrections faites ailleurs : fix_z1.py (IS_Z1 ; entrées A..D non connectées = 1), fix_dp16kd.py (broches de commande des DP16KD portées par les paramètres *MUX),
strip_params.py (paramètres de nextpnr que les modèles ne déclarent pas).
"""
import re, sys
p = sys.argv[1]
s = open(p, encoding="utf-8").read()
n1 = s.count("wire FCO = (~l4o")
s = s.replace("wire FCO = (~l4o", "assign FCO = (~l4o")
m = re.search(r"module TRELLIS_FF\(.*?\nendmodule", s, re.S)
ff = m.group(0)
ff2 = ff.replace("\tparameter GSR = \"ENABLED\";", "\tparameter GSR = \"ENABLED\";\n\tparameter SD = \"1\";", 1)
n2 = ff2.count("Q <= DI;")
ff2 = ff2.replace("Q <= DI;", "Q <= (SD == \"0\") ? M : DI;")
s = s.replace(ff, ff2, 1)
m2 = re.search(r"end else if \(MODE == \"CCU2\"\) begin: mode_ccu2.*?end else if \(MODE == \"DPRAM\"\)", s, re.S)
blk = m2.group(0)
n4 = blk.count(".C(C), .D(D)")   # sentinelle : la branche CCU2 existe
n3 = s.count("module TRELLIS_IO(")
s = s.replace("module TRELLIS_IO(", "module TRELLIS_IO_YOSYS(")
print(f"FCO corrigé : {n1} ; Q <= DI remplacés : {n2} ; TRELLIS_IO renommé : {n3}")
assert n1 == 1 and n2 == 2 and n3 == 1 and n4 == 1, (n1, n2, n3, n4)  # n4 : branche CCU2 trouvée (le patch C=0/D=1 est abandonné)
open(p, "w", encoding="utf-8").write(s)
