# J9 : découpe un GDS en tuiles recouvrantes (cœur + halo) pour la DRC de Magic par morceaux (docs/j9-asic.md §7).
# klayout -b -r tile_gds.py -rd input=<gds> -rd outdir=<dossier> -rd topcell=mkTop [-rd core=100] [-rd halo=4] [-rd only=i,j;i,j]
# Une tuile t_<i>_<j>.gds contient la cellule « win » : le dessin clippé à [i*core-halo, (i+1)*core+halo] × [j*core-halo, ...] (µm).
import pya, os
core = float(globals().get("core", 100)); halo = float(globals().get("halo", 4))
ly = pya.Layout(); ly.read(input)
top = ly.cell(topcell)
if globals().get("blank"):  # retire les instances de la macro (SRAM) de la cellule de tête
    for ins in [i for i in top.each_inst() if i.cell.name == blank]:
        ins.delete()
bb = top.dbbox()
ni = int(bb.right // core) + 1; nj = int(bb.top // core) + 1
only = None
if "only" in globals() and only:
    only = {tuple(int(v) for v in p.split(",")) for p in only.split(";")}
os.makedirs(outdir, exist_ok=True)
n = 0
for i in range(ni):
    for j in range(nj):
        if only and (i, j) not in only: continue
        box = pya.DBox(i*core-halo, j*core-halo, (i+1)*core+halo, (j+1)*core+halo)
        # tuile sans forme : ignorée
        new = ly.clip(top.cell_index(), box.to_itype(ly.dbu))
        if new is None or ly.cell(new).bbox().empty():
            continue
        ly.cell(new).name = "win"
        opt = pya.SaveLayoutOptions(); opt.format = "GDS2"; opt.add_cell(new)
        ly.write(f"{outdir}/t_{i}_{j}.gds", opt)
        ly.prune_cell(new, -1)
        n += 1
print(f"{n} tuiles ({ni}x{nj}) dans {outdir}")
