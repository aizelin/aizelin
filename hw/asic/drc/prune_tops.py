# J9 : macro KLayout (klayout -b -r prune_tops.py -rd input=... -rd output=... -rd topcell=mkTop).
# Le GDS du cœur contient, à côté de la cellule de tête, des sous-cellules orphelines apportées par le GDS
# des macros SRAM OpenRAM (aucune référence vers elles) ; le jeu de règles KLayout de sky130 refuse un GDS à
# plusieurs cellules de tête. On les retire (prune_cell : la cellule et ses enfants que rien d'autre
# n'utilise), sans toucher à la hiérarchie de la cellule de tête.
import pya

ly = pya.Layout()
ly.read(input)  # noqa: F821
keep = topcell  # noqa: F821
others = [c.cell_index() for c in ly.top_cells() if c.name != keep]
for ci in others:
    ly.prune_cell(ci, -1)
print("cellules de tête retirées :", len(others), "; restantes :", [c.name for c in ly.top_cells()])
ly.write(output)  # noqa: F821
