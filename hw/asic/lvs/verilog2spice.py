#!/usr/bin/env python3
"""J9 : netlist Verilog routée (mkTop.pnl.v de LibreLane, avec broches d'alimentation) -> SPICE pour le LVS de KLayout.

Chaque instance de cellule devient une ligne `X<n> <réseaux dans l'ordre des broches du sous-circuit> <cellule>` ; l'ordre des
broches vient de la bibliothèque SPICE des cellules (`.subckt` de sky130_fd_sc_hd.spice) et, pour le macro SRAM, de son SPICE
(le macro est écrit comme sous-circuit sans autre contenu qu'un condensateur factice : le LVS le traite en boîte noire,
blank_circuit dans sky130_macro.lvs ; ses broches laissées en l'air dans toutes les instances sont retirées, le dessin du
macro ne les a pas).
Les bus sont développés bit à bit (`nom[i]`, comme les étiquettes du GDS) ; les concaténations `{a, b}` se lisent du poids fort
au poids faible. Les noms échappés de Verilog (`\\nom[3] `) perdent leur barre inverse. Deux réseaux dont les noms ne diffèrent que
par la casse sont refusés (le lecteur SPICE de KLayout ne distingue pas la casse).

Usage : verilog2spice.py <mkTop.pnl.v> <sky130_fd_sc_hd.spice> <macro.spice> <sortie.spice>
"""
import re
import sys


def read_subckt_pins(path):
    """nom du sous-circuit -> liste ordonnée des broches (.subckt, avec les lignes de suite « + »)"""
    pins = {}
    cur = None
    with open(path, encoding="utf-8", errors="replace") as f:
        for line in f:
            line = line.rstrip("\n")
            low = line.lower()
            if low.startswith(".subckt"):
                parts = line.split()
                cur = parts[1]
                pins[cur] = parts[2:]
            elif cur and line.startswith("+") and not low.startswith(".ends"):
                if cur in pins and "=" not in line:
                    pins[cur] += line[1:].split()
            elif low.startswith(".ends"):
                cur = None
    return pins


def expand_decl(text):
    """liste de déclarations Verilog `[h:l] a, b` -> noms de bits"""
    m = re.match(r"\s*(?:\[\s*(\d+)\s*:\s*(\d+)\s*\])?\s*(.*)", text, re.S)
    hi, lo, names = m.group(1), m.group(2), m.group(3)
    out = []
    for n in re.split(r"\s*,\s*", names.strip()):
        if not n:
            continue
        n = n.strip().lstrip("\\").strip()
        if hi is None:
            out.append(n)
        else:
            h, l = int(hi), int(lo)
            out += [f"{n}[{i}]" for i in (range(h, l - 1, -1) if h >= l else range(h, l + 1))]
    return out


def split_concat(expr):
    """`{a, b, c}` -> [a, b, c] ; sinon [expr]"""
    expr = expr.strip()
    if expr.startswith("{"):
        inner = expr[1:expr.rindex("}")]
        return [x.strip() for x in inner.split(",") if x.strip()]
    return [expr]


def clean(net):
    return net.strip().lstrip("\\").strip()


def main():
    pnl, cells_spice, macro_spice, out = sys.argv[1:5]
    cell_pins = read_subckt_pins(cells_spice)
    macro_pins = read_subckt_pins(macro_spice)
    text = open(pnl, encoding="utf-8").read()
    text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
    text = re.sub(r"//[^\n]*", "", text)
    m = re.search(r"\bmodule\s+(\S+)\s*\((.*?)\)\s*;", text, re.S)
    top = m.group(1)
    body = text[m.end():text.rindex("endmodule")]
    port_order = [clean(p) for p in m.group(2).split(",")]
    ports = {}      # nom de port Verilog -> liste des bits
    decl_re = re.compile(r"^\s*(input|output|inout|wire)\b(.*)$", re.S)
    insts = []
    for stmt in body.split(";"):
        stmt = stmt.strip()
        if not stmt:
            continue
        d = decl_re.match(stmt)
        if d:
            kind, rest = d.groups()
            bits = expand_decl(rest)
            if kind != "wire":
                m2 = re.match(r"\s*(?:\[[^\]]*\])?\s*(.*)", rest, re.S)
                for n in re.split(r"\s*,\s*", m2.group(1).strip()):
                    ports[clean(n)] = [b for b in bits if b == clean(n) or b.startswith(clean(n) + "[")]
            continue
        assert not stmt.startswith("assign"), "assign non géré : " + stmt[:60]
        mi = re.match(r"(\S+)\s+(\\\S+\s|\S+)\s*\((.*)\)\s*$", stmt, re.S)
        assert mi, "instance illisible : " + stmt[:120]
        insts.append((mi.group(1), mi.group(3)))
    top_pins = []
    for p in port_order:
        top_pins += ports[p]
    # développer les connexions
    lines, used = [], set()
    case_seen = {}
    nc = 0
    nc_nets = set()
    usage = {}          # nombre de branchements de chaque réseau (hors ports de tête)
    macro_insts = []    # (indice dans lines, cellule, arguments) des instances de macro
    def net(n):
        n = clean(n)
        assert "'" not in n, "constante non gérée : " + n
        low = n.lower()
        prev = case_seen.setdefault(low, n)
        assert prev == n, f"réseaux qui ne diffèrent que par la casse : {prev} / {n}"
        return n
    pin_re = re.compile(r"\.(\w+)\s*\(((?:[^()]|\([^)]*\))*)\)")
    for k, (cell, conns) in enumerate(insts):
        if cell in cell_pins:
            order = cell_pins[cell]
        elif cell in macro_pins:
            order = macro_pins[cell]
        else:
            raise SystemExit("cellule inconnue : " + cell)
        used.add(cell)
        by = {}
        for pm in pin_re.finditer(conns):
            name, expr = pm.group(1), pm.group(2)
            by[name] = split_concat(expr)
        # broches du sous-circuit : scalaires `A` ou bits `addr0[3]` d'un bus Verilog `addr0` (poids fort d'abord)
        args = []
        for sp in order:
            mb = re.match(r"^(\w+)\[(\d+)\]$", sp)
            if mb and mb.group(1) in by:
                vec = by[mb.group(1)]
                idx = int(mb.group(2))
                args.append(net(vec[len(vec) - 1 - idx]))
            elif sp not in by or by[sp] == [""]:
                # broche non connectée (sortie d'une cellule de charge `clkload`) : réseau isolé propre à cette broche
                nc += 1
                nc_nets.add(f"NC{nc}")
                args.append(f"NC{nc}")
            else:
                assert len(by[sp]) == 1, f"bus inattendu sur {cell}.{sp}"
                args.append(net(by[sp][0]))
        for a in args:
            usage[a] = usage.get(a, 0) + 1
        if cell in macro_pins:
            macro_insts.append((len(lines), k, cell, args))
        lines.append(f"X{k} " + " ".join(args) + " " + cell)
    # Broches d'un macro laissées en l'air dans toutes ses instances (les sorties du port 0 de la RAM d'instructions) : le
    # dessin du macro n'a pas de broche pour un réseau qui ne sort pas du macro, le schéma n'en garde donc pas non plus.
    kept = {}
    for c in used & set(macro_pins):
        mine = [a for (_, _, cc, a) in macro_insts if cc == c]
        def floating(a):    # réseau qui n'a que ce branchement et n'est pas un port de tête
            return a in nc_nets or (usage[a] == 1 and a not in top_pins)
        kept[c] = [i for i in range(len(macro_pins[c])) if any(not floating(a[i]) for a in mine)]
    for (pos, k, c, args) in macro_insts:
        lines[pos] = f"X{k} " + " ".join(args[i] for i in kept[c]) + " " + c
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        f.write(f"* mkTop.pnl.v -> SPICE (verilog2spice.py) : {len(insts)} instances\n")
        f.write(f'.include "{cells_spice}"\n')   # entre guillemets : le lecteur de KLayout coupe un chemin au tiret
        for c in sorted(used & set(macro_pins)):
            pins = [macro_pins[c][i] for i in kept[c]]
            # un condensateur factice entre les alimentations : un sous-circuit sans composant est supprimé du schéma par la
            # simplification du jeu de règles (avec ses instances) avant que blank_circuit ne le vide
            f.write(f".subckt {c} " + " ".join(pins) + "\n")
            # un condensateur par broche (vers la masse) : la simplification du schéma retire les broches dont le réseau n'a
            # aucun composant, et le macro n'aurait plus que ses deux alimentations ; blank_circuit retire ensuite ces composants
            # et garde les broches
            if "vssd1" in pins:
                for j, p in enumerate(q for q in pins if q != "vssd1"):
                    f.write(f"Cfactice{j} {p} vssd1 2e-16\n")
            f.write(".ends\n")
        f.write(f".subckt {top} " + " ".join(top_pins) + "\n")
        f.write("\n".join(lines) + "\n")
        f.write(f".ends {top}\n")
    print(f"{out} : {len(insts)} instances, {len(top_pins)} broches de tête, {len(used)} cellules distinctes")


if __name__ == "__main__":
    main()
