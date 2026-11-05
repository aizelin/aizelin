# J9 : retire du GDS des instances de cellules de la cellule de tête, pour le LVS allégé (scripts/asic-lvs.sh avec NOFILL=1) :
# les cellules de découplage et de remplissage (`sky130_fd_sc_hd__decap_*`, `fill_*`), les cellules à constante et les diodes
# d'antenne (`conb_*`, `diode_*`), dont des composants ne sont pas extraits du dessin (résistances de polysilicium, diode),
# et les cellules nommées dans `extra` (liste séparée par des virgules, noms complets) dont le dessin ne s'extrait pas comme
# leur schéma. Ces cellules (746 969 sur 846 072 instances du cœur) ne portent aucun autre signal que l'alimentation.
# Le caisson N est conservé : chaque instance retirée est remplacée, dans la cellule de tête, par le polygone de caisson N
# (couche 64/20) de sa cellule, sans quoi le caisson N se coupe en milliers d'îlots flottants (13 568 constatés : `VPB` des
# cellules restantes sans lien avec `VPWR`) et la comparaison échoue sur ce seul point. Les rails d'alimentation en métal 1
# restent d'un seul tenant sans ces cellules (un seul réseau `VPWR`, un seul `VGND`, contrôlé). Les prises de substrat
# (`tapvpwrvgnd`) restent.
# klayout -b -r drop_fill.py -rd input=<gds> -rd output=<gds> -rd topcell=mkTop [-rd extra=<cellule>,<cellule>]
import pya

PREFIXES = ("sky130_fd_sc_hd__decap_", "sky130_fd_sc_hd__fill_", "sky130_fd_sc_hd__conb_", "sky130_fd_sc_hd__diode_")
extra_names = tuple(c.strip() for c in (globals().get("extra") or "").split(",") if c.strip())

ly = pya.Layout()
ly.read(input)
top = ly.cell(topcell)
nwell = ly.layer(64, 20)
# Le métal des diodes d'antenne est conservé aussi (polysilicium de contact `li1`, `mcon`, métal 1) : la forme de leur broche relie
# deux tronçons de fil d'un même réseau, et sans elle 205 réseaux du cœur se coupent en deux (constaté au cinquième essai :
# 322 diodes sur ces réseaux). Sans diffusion ni `licon1`, il ne reste aucun composant.
KEEP = {"diode_": [ly.layer(67, 20), ly.layer(67, 44), ly.layer(68, 20)]}
drop = [i for i in top.each_inst() if i.cell.name.startswith(PREFIXES) or i.cell.name in extra_names]
n = len(drop)
wells = {}
placed = 0
for i in drop:
    c = i.cell
    if c.cell_index() not in wells:
        keep = [l for k, ls in KEEP.items() if c.name.startswith("sky130_fd_sc_hd__" + k) for l in ls]
        wells[c.cell_index()] = [(nwell, list(pya.Region(c.begin_shapes_rec(nwell)).each()))] + \
            [(l, list(pya.Region(c.begin_shapes_rec(l)).each())) for l in keep]
    for t in i.cell_inst.each_cplx_trans():
        for (l, polys) in wells[c.cell_index()]:
            for p in polys:
                top.shapes(l).insert(p.transformed(t))
                placed += 1
for i in drop:
    i.delete()
ly.write(output)
print(f"instances retirées : {n} ; polygones de caisson N reportés : {placed} ; restantes dans {topcell} : {top.child_instances()}")
