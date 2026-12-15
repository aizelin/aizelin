#!/usr/bin/env python3
"""Vérification formelle de l'ordonnanceur de bsc sur le Verilog engendré (écart T3, docs/t3-ordonnanceur.md).

Kami exécute une règle par pas (Semantics.CanCombineLabel : deux annotations de règle ne se combinent pas) ; bsc fait tirer
plusieurs règles le même cycle et garantit que le cycle équivaut à leur exécution une à une, dans l'ordre logique de son
ordonnancement (mkTop.sched, « Logical execution order »), chaque règle lisant l'état laissé par les précédentes et ne
tirant que si sa garde y tient. Ce script construit, à partir de mkTop.v :

  mkTop_ns.v   — la fonction d'état suivant de mkTop : même logique, mais les registres d'état sont des entrées, leurs
                 X$D_IN / X$EN des sorties, les décisions WILL_FIRE_RL_r coupées (sortie WILL_FIRE_RL_r$o = l'expression
                 de bsc, entrée WILL_FIRE_RL_r$i = ce que les consommateurs voient), les files FIFO2 et la BRAM remplacées
                 par leurs fonctions d'état suivant (fifo2_ns.v, bram_ns.v, état en ports), le banc RegFile de la BRAM en
                 ports, et les opérateurs *, /, % de l'extension M coupés (entrée NAME$cut, opérandes en sorties) ;
  sched_miter.v — le miter : pour tout état S et toute entrée, le matériel H = mkTop_ns bouclé sur ses propres décisions
                 donne l'état suivant N ; la chaîne applique les méthodes puis, dans l'ordre logique, une copie de mkTop_ns
                 par règle, forcée à n'exécuter que cette règle, si H l'a fait tirer, chacune sur l'état laissé par la
                 précédente. Assertions : la garde de chaque règle tirée tient dans l'état intermédiaire (A) ; l'état final
                 de la chaîne est N (B) ; les appels au banc RegFile (lecture, écriture) sont les mêmes (C) ; les opérandes
                 des opérateurs coupés sont les mêmes entre H et la copie qui les utilise (D), ce qui rend sûr le partage
                 de leurs résultats comme entrées libres.

Usage : formal-sched.py [--mute-sched] <mkTop.v> <mkTop.sched | mkTop.order> <dossier de sortie>
        formal-sched.py --order <mkTop.sched>        (imprime l'ordre logique, à conserver dans verif/formal/gen/mkTop.order)
  --mute-sched : contre-épreuve, la requête d'instruction (instFetchRq) adresse la mémoire avec le pc écrit le même cycle
                 par modifyPc ou instFetchRs (lecture après écriture : l'ordre logique est violé).
"""
import os
import re
import sys

KEYWORDS = {"if", "else", "begin", "end", "case", "default", "endcase", "assign", "wire", "reg", "input", "output"}


def read_order(path):
    s = open(path, encoding="utf-8").read()
    if "Logical execution order" in s:
        m = re.search(r"Logical execution order:(.*?)\n\s*\n", s, re.S)
        assert m, "ordre logique introuvable dans " + path
        return [n.strip() for n in m.group(1).replace("\n", " ").split(",") if n.strip()]
    return [l.strip() for l in s.split("\n") if l.strip() and not l.startswith("#")]


def decls(text):
    """largeur de chaque fil ou registre déclaré (nom -> largeur)"""
    w = {}
    for m in re.finditer(r"^\s*(?:reg|wire)\s*(\[\s*(\d+)\s*:\s*(\d+)\s*\])?\s*([^;]*?);", text, re.M | re.S):
        width = int(m.group(2)) - int(m.group(3)) + 1 if m.group(1) else 1
        for n in m.group(4).replace("\n", " ").split(","):
            n = n.strip()
            if n:
                w[n] = width
    return w


def rng(width):
    return f"[{width - 1}:0] " if width > 1 else ""


def main():
    args = sys.argv[1:]
    if args and args[0] == "--order":
        print("# ordre logique d'exécution des règles de mkTop (bsc -show-schedule, mkTop.sched)")
        print("\n".join(read_order(args[1])))
        return
    mute = "--mute-sched" in args
    list_parts = "--list-parts" in args
    only = None
    for a in args:
        if a.startswith("--only="):
            only = a[len("--only="):]
    args = [a for a in args if not a.startswith("--")]
    src, sched, out = args
    text = open(src, encoding="utf-8").read().replace("\r\n", "\n")
    order = read_order(sched)
    if mute:
        # instFetchRq adresse la mémoire d'instructions avec le pc écrit le même cycle par modifyPc ou instFetchRs
        # (lecture après écriture : l'ordre logique instFetchRq < instFetchRs < modifyPc est violé)
        old = "  assign proc_m1_bram$readRq_idx = proc_m10_pc[15:2] ;"
        assert text.count(old) == 1, "requête d'instruction introuvable"
        text = text.replace(old, "  assign proc_m1_bram$readRq_idx = proc_m10_pc$EN ? proc_m10_pc$D_IN[15:2] : proc_m10_pc[15:2] ;")
    width = decls(text)
    state = re.findall(r"^  assign ([A-Za-z0-9_]+)\$EN =", text, re.M)
    rules = re.findall(r"^  assign WILL_FIRE_RL_([A-Za-z0-9_]+) =", text, re.M)
    assert state and rules
    for x in state:
        assert x in width, "largeur inconnue : " + x
    edits = []  # (start, end, remplacement)
    ports = []  # nouveaux ports (noms)
    pdecl = []  # déclarations des nouveaux ports

    # 1. registres d'état -> entrées ; X$D_IN, X$EN -> sorties
    for x in state:
        m = re.search(r"^  reg(\s*\[[^\]]*\])?\s+" + re.escape(x) + r";\n", text, re.M)
        assert m, "déclaration du registre introuvable : " + x
        edits.append((m.start(), m.end(), ""))
        ports += [x, x + "$D_IN", x + "$EN"]
        pdecl += [f"  input {rng(width[x])}{x};", f"  output {rng(width[x])}{x}$D_IN;", f"  output {x}$EN;"]
    # 2. décisions WILL_FIRE coupées
    for r in rules:
        m = re.search(r"^  assign WILL_FIRE_RL_" + re.escape(r) + r" =", text, re.M)
        edits.append((m.start(), m.end(), f"  assign WILL_FIRE_RL_{r} = WILL_FIRE_RL_{r}$i ;\n  assign WILL_FIRE_RL_{r}$o ="))
        ports += [f"WILL_FIRE_RL_{r}$i", f"WILL_FIRE_RL_{r}$o"]
        pdecl += [f"  input WILL_FIRE_RL_{r}$i;", f"  output WILL_FIRE_RL_{r}$o;", f"  wire WILL_FIRE_RL_{r}$o;"]
    # 3. le bloc d'horloge des registres (un seul chez bsc) disparaît
    m = re.search(r"^  always@\(posedge CLK\)\n  begin\n.*?\n  end\n", text, re.M | re.S)
    assert m and "RST_N" in m.group(0), "bloc always des registres introuvable"
    edits.append((m.start(), m.end(), ""))
    # 4. files FIFO2 -> FIFO2_ns, BRAM -> mkBramInst_ns, état en ports
    fifos = []
    for m in re.finditer(r"^  FIFO2 #\(\.width\(32'd(\d+)\), \.guarded\(1'd1\)\) (\w+)\(.*?\);\n", text, re.M | re.S):
        w, n = int(m.group(1)), m.group(2)
        fifos.append((n, w))
        inst = (f"  FIFO2_ns #(.width({w})) {n}(.D_IN({n}$D_IN), .ENQ({n}$ENQ), .DEQ({n}$DEQ), .CLR({n}$CLR), .D_OUT({n}$D_OUT), "
                f".FULL_N({n}$FULL_N), .EMPTY_N({n}$EMPTY_N), .s_full({n}_s_full), .s_empty({n}_s_empty), .s_data0({n}_s_data0), "
                f".s_data1({n}_s_data1), .n_full({n}_n_full), .n_empty({n}_n_empty), .n_data0({n}_n_data0), .n_data1({n}_n_data1));\n")
        edits.append((m.start(), m.end(), inst))
        ports += [f"{n}_s_full", f"{n}_s_empty", f"{n}_s_data0", f"{n}_s_data1", f"{n}_n_full", f"{n}_n_empty", f"{n}_n_data0", f"{n}_n_data1"]
        pdecl += [f"  input {n}_s_full, {n}_s_empty;", f"  input {rng(w)}{n}_s_data0, {n}_s_data1;",
                  f"  output {n}_n_full, {n}_n_empty;", f"  output {rng(w)}{n}_n_data0, {n}_n_data1;"]
    assert len(fifos) == 2, "deux files FIFO2 attendues"
    m = re.search(r"^  mkBramInst proc_m1_bram\(.*?\);\n", text, re.M | re.S)
    assert m, "instance mkBramInst introuvable"
    edits.append((m.start(), m.end(),
                  "  mkBramInst_ns proc_m1_bram(.readRq_idx(proc_m1_bram$readRq_idx), .write_d(proc_m1_bram$write_d), "
                  ".write_idx(proc_m1_bram$write_idx), .EN_readRq(proc_m1_bram$EN_readRq), .EN_write(proc_m1_bram$EN_write), "
                  ".readRs(proc_m1_bram$readRs), .s_data(bram_s_data), .n_data(bram_n_data), .rf_ADDR_1(bram_rf_ADDR_1), "
                  ".rf_D_OUT_1(bram_rf_D_OUT_1), .rf_ADDR_IN(bram_rf_ADDR_IN), .rf_D_IN(bram_rf_D_IN), .rf_WE(bram_rf_WE));\n"))
    ports += ["bram_s_data", "bram_n_data", "bram_rf_ADDR_1", "bram_rf_D_OUT_1", "bram_rf_ADDR_IN", "bram_rf_D_IN", "bram_rf_WE", "proc_m1_bram$EN_readRq"]
    pdecl += ["  input [31:0] bram_s_data, bram_rf_D_OUT_1;", "  output [31:0] bram_n_data, bram_rf_D_IN;",
              "  output [13:0] bram_rf_ADDR_1, bram_rf_ADDR_IN;", "  output bram_rf_WE;", "  output proc_m1_bram$EN_readRq;"]
    # 5. opérateurs arithmétiques coupés (extension M)
    cuts, operands = [], []
    for m in re.finditer(r"^  assign ([A-Za-z0-9_$]+) =(.*?);", text, re.M | re.S):
        name, rhs = m.group(1), m.group(2)
        rhs_nc = re.sub(r"/\*.*?\*/", "", rhs)
        if not re.search(r"(?<![/*])[*/%](?![/*])", rhs_nc):
            continue
        assert name in width, "largeur inconnue : " + name
        cuts.append((name, width[name]))
        edits.append((m.start(2), m.end(2), f" {name}$cut "))
        ports.append(name + "$cut"); pdecl.append(f"  input {rng(width[name])}{name}$cut;")
        for ident in re.findall(r"[A-Za-z_][A-Za-z0-9_$]*", rhs_nc):
            if ident in width and ident not in KEYWORDS and ident not in operands and not ident.startswith("WILL_FIRE"):
                operands.append(ident)
    assert cuts, "aucun opérateur arithmétique trouvé (extension M)"
    for o in operands:
        ports.append(o); pdecl.append(f"  output {rng(width[o])}{o};")
    # 6. en-tête du module et déclarations
    m = re.search(r"^module mkTop\((.*?)\);", text, re.M | re.S)
    hdr = "module mkTop_ns(" + m.group(1) + ",\n             " + ",\n             ".join(ports) + ");"
    edits.append((m.start(), m.end(), hdr))
    m = re.search(r"^  input  EN_setMtip;\n", text, re.M)
    assert m, "dernier port d'origine introuvable"
    edits.append((m.end(), m.end(), "\n  // ---- fonction d'état suivant (formal-sched.py) ----\n" + "\n".join(pdecl) + "\n"))
    for s, e, rep in sorted(edits, key=lambda t: -t[0]):
        text = text[:s] + rep + text[e:]
    os.makedirs(out, exist_ok=True)
    open(os.path.join(out, "mkTop_ns.v"), "w", encoding="utf-8", newline="\n").write("`default_nettype none\n" + text)

    # ---- le miter ----
    methods = [n for n in order if n not in rules and n != "proc_m13_irqSample"]
    chain = [("methods", None)] + [(r, r) for r in order if r in rules]
    assert set(r for _, r in chain[1:]) == set(rules), "règles de l'ordre ≠ règles du Verilog : " + str(set(rules) ^ set(r for _, r in chain[1:]))
    elems = [(x, width[x]) for x in state]          # registres de mkTop (mtip traité à part)
    for n, w in fifos:
        elems += [(f"{n}_s_full", 1), (f"{n}_s_empty", 1), (f"{n}_s_data0", w), (f"{n}_s_data1", w)]
    elems.append(("bram_s_data", 32))
    L = []
    L.append("// Miter de l'ordonnanceur de bsc (engendré par scripts/formal-sched.py) : voir l'en-tête du script.")
    L.append("`default_nettype none")
    L.append("module sched_miter(")
    ins = ["input wire CLK", "input wire e_deq", "input wire e_enq", "input wire [31:0] e_rs", "input wire e_mt", "input wire e_mtv", "input wire [31:0] bram_rf_D_OUT_1"]
    ins += [f"input wire {rng(w)}S_{x}" for x, w in elems]
    ins += [f"input wire {rng(w)}C_{n}" for n, w in cuts]
    L.append("  " + ",\n  ".join(ins) + ");")
    # connexion d'une instance
    def inst(name, st, wf, en_methods):
        c = [".CLK(CLK)", ".RST_N(1'b1)", ".obtain_rq_get()", ".RDY_obtain_rq_get()", ".RDY_send_rs_put()", f".send_rs_put(e_rs)", f".setMtip_v(e_mtv)"]
        z = "1'b0"
        c += [".EN_obtain_rq_get(" + ("e_deq" if en_methods else z) + ")", ".EN_send_rs_put(" + ("e_enq" if en_methods else z) + ")", ".EN_setMtip(" + ("e_mt" if en_methods else z) + ")"]
        for x, w in elems:
            c.append(f".{x}({st}_{x})")
        for x in state:
            c += [f".{x}$D_IN({name}_{x}_din)", f".{x}$EN({name}_{x}_en)"]
        for r in rules:
            c += [f".WILL_FIRE_RL_{r}$i({wf(r)})", f".WILL_FIRE_RL_{r}$o({name}_wf_{r})"]
        for n, w in fifos:
            c += [f".{n}_n_full({name}_{n}_n_full)", f".{n}_n_empty({name}_{n}_n_empty)", f".{n}_n_data0({name}_{n}_n_data0)", f".{n}_n_data1({name}_{n}_n_data1)"]
        c += [f".bram_n_data({name}_bram_n_data)", f".bram_rf_ADDR_1({name}_rf_ADDR_1)", ".bram_rf_D_OUT_1(bram_rf_D_OUT_1)",
              f".bram_rf_ADDR_IN({name}_rf_ADDR_IN)", f".bram_rf_D_IN({name}_rf_D_IN)", f".bram_rf_WE({name}_rf_WE)", f".proc_m1_bram$EN_readRq({name}_rf_RD)"]
        for n, w in cuts:
            c.append(f".{n}$cut(C_{n})")
        for o in operands:
            c.append(f".{o}({name}_op_{o})")
        return f"  mkTop_ns {name}(" + ", ".join(c) + ");"
    def decl_outputs(name):
        d = []
        for x in state:
            d += [f"  wire {rng(width[x])}{name}_{x}_din;", f"  wire {name}_{x}_en;"]
        for r in rules:
            d.append(f"  wire {name}_wf_{r};")
        for n, w in fifos:
            d += [f"  wire {name}_{n}_n_full, {name}_{n}_n_empty;", f"  wire {rng(w)}{name}_{n}_n_data0, {name}_{n}_n_data1;"]
        d += [f"  wire [31:0] {name}_bram_n_data, {name}_rf_D_IN;", f"  wire [13:0] {name}_rf_ADDR_1, {name}_rf_ADDR_IN;", f"  wire {name}_rf_WE, {name}_rf_RD;"]
        for o in operands:
            d.append(f"  wire {rng(width[o])}{name}_op_{o};")
        return d
    # H : le matériel, bouclé sur ses décisions
    L += decl_outputs("h")
    L.append(inst("h", "S", lambda r: f"h_wf_{r}", True))
    # état suivant du matériel
    for x in state:
        L.append(f"  wire {rng(width[x])}N_{x} = h_{x}_en ? h_{x}_din : S_{x};")
    for n, w in fifos:
        L += [f"  wire N_{n}_s_full = h_{n}_n_full, N_{n}_s_empty = h_{n}_n_empty;", f"  wire {rng(w)}N_{n}_s_data0 = h_{n}_n_data0, N_{n}_s_data1 = h_{n}_n_data1;"]
    L.append("  wire [31:0] N_bram_s_data = h_bram_n_data;")
    # la chaîne
    prev = "S"
    for i, (name, r) in enumerate(chain):
        cn = f"c{i}"
        L += decl_outputs(cn)
        L.append(inst(cn, prev, (lambda rr: (lambda q: "1'b1" if q == rr else "1'b0"))(r), r is None))
        fire = "1'b1" if r is None else f"h_wf_{r}"
        L.append(f"  wire {cn}_fire = {fire};")
        nxt = f"T{i}"
        for x, w in elems:
            if x == "proc_m13_mtip":
                L.append(f"  wire {rng(w)}{nxt}_{x} = {prev}_{x};")   # irqSample : échantillonné en fin de cycle
            elif x in state:
                L.append(f"  wire {rng(w)}{nxt}_{x} = ({cn}_fire && {cn}_{x}_en) ? {cn}_{x}_din : {prev}_{x};")
            elif x == "bram_s_data":
                L.append(f"  wire {rng(w)}{nxt}_{x} = {cn}_fire ? {cn}_bram_n_data : {prev}_{x};")
            else:
                fn = x.replace("_s_", "_n_")
                L.append(f"  wire {rng(w)}{nxt}_{x} = {cn}_fire ? {cn}_{fn} : {prev}_{x};")
        prev = nxt
    last = prev
    L.append("  // irqSample, dernière de l'ordre logique : mtip <- la valeur posée par setMtip")
    L.append(f"  wire F_proc_m13_mtip = e_mt && e_mtv;")
    for x, w in elems:
        if x != "proc_m13_mtip":
            L.append(f"  wire {rng(w)}F_{x} = {last}_{x};")
    # appels au banc RegFile par la chaîne
    L.append("  wire ch_rf_WE = " + " | ".join(f"(c{i}_fire && c{i}_rf_WE)" for i in range(len(chain))) + ";")
    L.append("  wire ch_rf_RD = " + " | ".join(f"(c{i}_fire && c{i}_rf_RD)" for i in range(len(chain))) + ";")
    L.append("  wire [31:0] ch_rf_WE_n = " + " + ".join(f"{{31'd0, (c{i}_fire && c{i}_rf_WE)}}" for i in range(len(chain))) + ";")
    L.append("  wire [31:0] ch_rf_RD_n = " + " + ".join(f"{{31'd0, (c{i}_fire && c{i}_rf_RD)}}" for i in range(len(chain))) + ";")
    L.append("  // un registre factice : ABC (bmc3) refuse un réseau purement combinatoire")
    L.append("  (* keep *) reg f_tick = 1'b0;")
    L.append("  always @(posedge CLK) f_tick <= 1'b1;")
    L.append("`ifdef FORMAL")
    L.append("  always @(*) begin")
    L.append("    // l'environnement n'appelle une méthode que si elle est prête (gardes de Kami ; system.v le respecte, t6-system-formel §1.6) :")
    L.append("    // retrait d'une requête seulement si rqs n'est pas vide (EMPTY_N), dépôt d'une réponse seulement si rss n'est pas pleine (FULL_N)")
    L.append("    assume (!e_deq || S_rqs_s_empty);")
    L.append("    assume (!e_enq || S_rss_s_full);")
    # --only ID : ne garder qu'une assertion (A:<règle>, B:<élément>, C, D) ; le cône d'influence de chaque tâche est alors petit
    parts = []
    def want(pid):
        parts.append(pid)
        return only is None or only == pid
    L.append("    // (A) la garde de chaque règle tirée par le matériel tient dans l'état que la chaîne lui présente")
    for i, (name, r) in enumerate(chain):
        if r is not None and want("A:" + r):
            L.append(f"    if (h_wf_{r}) assert (c{i}_wf_{r});")
    L.append("    // (B) l'état final de la chaîne est l'état suivant du matériel")
    fifo_names = [n for n, _ in fifos]
    for x, w in elems:
        n = x.split("_s_")[0]
        if not want("B:" + x):
            continue
        if n in fifo_names and x.endswith("_s_data0"):
            L.append(f"    if (N_{n}_s_empty) assert (F_{x} == N_{x});    // place de tête : observable si la file n'est pas vide (EMPTY_N)")
        elif n in fifo_names and x.endswith("_s_data1"):
            L.append(f"    if (!N_{n}_s_full) assert (F_{x} == N_{x});    // seconde place : observable si la file est pleine (!FULL_N) ; sinon FIFO2 y écrit D_IN au vol")
        else:
            L.append(f"    assert (F_{x} == N_{x});")
    L.append("    // (C) mêmes appels au banc de la BRAM : au plus une lecture et une écriture, les mêmes")
    if want("C:compte"):
        L.append("    assert (ch_rf_WE_n <= 32'd1 && ch_rf_RD_n <= 32'd1);")
    if want("C:drapeaux"):
        L.append("    assert (h_rf_WE == ch_rf_WE && h_rf_RD == ch_rf_RD);")
    for i, (name, r) in enumerate(chain):
        if want(f"C:copie{i}"):
            L.append(f"    if (c{i}_fire && c{i}_rf_WE) assert (h_rf_WE && c{i}_rf_ADDR_IN == h_rf_ADDR_IN && c{i}_rf_D_IN == h_rf_D_IN);")
            L.append(f"    if (c{i}_fire && c{i}_rf_RD) assert (h_rf_RD && c{i}_rf_ADDR_1 == h_rf_ADDR_1);")
    L.append("    // (D) les opérandes des opérateurs coupés sont ceux du matériel dans la copie qui les emploie (execNm)")
    ex = [i for i, (_, r) in enumerate(chain) if r == "proc_m12_execNm"]
    assert ex, "execNm absent de l'ordre"
    for o in operands:
        if want("D:" + o):
            L.append(f"    if (h_wf_proc_m12_execNm) assert (c{ex[0]}_op_{o} == h_op_{o});")
    if list_parts:
        print("\n".join(parts))
        return
    assert only is None or only in parts, "assertion inconnue : " + str(only)
    L.append("  end")
    L.append("`endif")
    L.append("endmodule")
    open(os.path.join(out, "sched_miter.v"), "w", encoding="utf-8", newline="\n").write("\n".join(L) + "\n")
    print(f"{out}/mkTop_ns.v et sched_miter.v : {len(state)} registres, {len(rules)} règles, chaîne de {len(chain)} copies "
          f"(méthodes {', '.join(methods)} puis {', '.join(r for _, r in chain[1:])}), {len(cuts)} opérateurs coupés, "
          f"{len(operands)} opérandes" + (" ; MUTANT : instFetchRq lit le pc après écriture" if mute else ""))


if __name__ == "__main__":
    main()
