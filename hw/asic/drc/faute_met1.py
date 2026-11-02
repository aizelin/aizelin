# J9 : contrôle du contrôle de scripts/asic-drc.sh (macro KLayout : klayout -b -r faute_met1.py -rd output=...).
# Écrit un GDS d'une seule cellule « mkTop » contenant deux rectangles de met1 (couche 68/20) espacés de
# 0,05 µm, sous l'espacement minimal de sky130 (0,14 µm) : la DRC doit le signaler.
import pya

ly = pya.Layout()
ly.dbu = 0.001
top = ly.create_cell("mkTop")
met1 = ly.layer(68, 20)
top.shapes(met1).insert(pya.Box(0, 0, 1000, 1000))
top.shapes(met1).insert(pya.Box(1050, 0, 2050, 1000))
ly.write(output)  # noqa: F821
