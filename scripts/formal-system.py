#!/usr/bin/env python3
"""Prépare system.v pour la vérification formelle (T6, scripts/formal-system.sh).

Lit le system.v composé (sortie de fix-system-ram.py : RAM corrigée, CLINT, émetteur série) et écrit une copie
dans laquelle :
  - le bloc `initial $readmemh(...)` de la RAM est retiré (contenu initial quelconque : la propriété vaut pour
    toute image) ;
  - les propriétés de verif/formal/{ram,system,clint,uart}_props.v sont insérées à la fin des modules `ram`,
    `system`, `clint` et `uart_tx` (blocs `ifdef FORMAL`, que seul `read_verilog -formal` active).
Contre-épreuves (la propriété doit alors échouer) : --ancienne-ram remet la RAM dans l'état d'avant T13 (autorisation
d'écriture indexée par la voie et non par l'octet de donnée, patches/bedrock2/0008 à l'envers) ; --clint-mute fait
compter mtime par deux ; --uart-mute inverse les bits de départ et d'arrêt de la trame.

Usage : formal-system.py [--ancienne-ram | --clint-mute | --uart-mute] <system.v composé> <system_formal.v>
        formal-system.py --fifo2 [--fifo2-mute] <FIFO2.v de bsc> <FIFO2_formal.v>
            (fifo2_props.v inséré dans FIFO2 ; --fifo2-mute : la deuxième place ne glisse plus vers la tête)
        formal-system.py [--compose] <system.v composé> <system_formal.v>
            (--compose : l'hypothèse sur le cœur de system_props.v devient une assertion, pour la composition avec le
            vrai mkTop)
        formal-system.py --m <mkMCheck.v compilé par bsc> <mkMCheck_formal.v>     (m_props.v inséré dans mkMCheck, T3)
        formal-system.py --mktop --epoch-inline [--mute-epoch] <mkTop.v engendré> <mkTop_epoch.v>
            (top_props.v + top_epoch_props.v : invariant des époques par induction, T3)
        formal-system.py --mktop --gap-inline [--compose] <mkTop.v engendré> <mkTop_gap.v>
            (top_props.v + top_epoch_props.v + top_gap_props.v : borne en cycles entre deux retraits, T14)
        formal-system.py --mktop --csr-inline [--mute-csr] <mkTop.v engendré> <mkTop_csr.v>
            (top_csr_props.v inséré dans mkTop : instructions CSR ≡ spécification privilégiée, T3 ; --mute-csr : misa faux)
        formal-system.py --mktop --trap-inline [--mute-trap] <mkTop.v engendré> <mkTop_trap.v>
            (top_trap_props.v inséré dans mkTop : entrée en trap au retrait ≡ spécification privilégiée, T3 ; --mute-trap :
            le bloc privilégié n'est plus écrit)
        formal-system.py --mktop --wb-inline [--mute-wb] <mkTop.v engendré> <mkTop_wb.v>
            (top_wb_props.v inséré dans mkTop : retrait sans trap ≡ ISA, T3 ; --mute-wb : le retrait n'écrit plus rd)
        formal-system.py --mktop --ctl-inline [--mute-ctl] <mkTop.v engendré> <mkTop_ctl.v>
            (top_ctl_props.v inséré dans mkTop : contrôle du pipeline ≡ règles de Kami, T3 ; --mute-ctl : garde d'execBypass)
        formal-system.py --mktop --fetch-inline [--mute-fetch] <mkTop.v engendré> <mkTop_fetch.v>
            (top_fetch_props.v inséré dans mkTop : l'étage de fetch inliné ≡ règles de Kami, T3 ; --mute-fetch : adresse
            de la requête d'instruction décalée)
        formal-system.py --mktop --pmpd-inline [--mute-pmpd] <mkTop.v engendré> <mkTop_pmpd.v>
            (top_pmpd_props.v inséré dans mkTop : la PMP des données inlinée ≡ PmpSpec.pmp_ok, T3 ; --mute-pmpd : MPRV
            ignoré, le mode des données redevient umode seul)
        formal-system.py --mktop --mem-inline [--mute-mem] <mkTop.v engendré> <mkTop_mem.v>
            (top_mem_props.v inséré dans mkTop : l'étage mémoire inliné ≡ ISA, T3 ; --mute-mem : lb sans extension de signe)
        formal-system.py --mktop --dec-inline [--mute-dec] <mkTop.v engendré> <mkTop_dec.v>
            (top_dec_props.v inséré dans mkTop : le décodage inliné ≡ ISA, T3 ; --mute-dec : rs1 lu au registre rs2)
        formal-system.py --mktop --exec-inline [--mute-exec] <mkTop.v engendré> <mkTop_exec.v>
            (top_exec_props.v inséré dans mkTop : l'étage d'exécution inliné ≡ ISA, T3 ; --mute-exec : un reste devient
            une division)
        formal-system.py --mktop [--cover | --mute-rs | --mute-stall] [--compose] <mkTop.v engendré> <mkTop_formal.v>
            (top_props.v inséré dans mkTop ; --cover : les assertions du chargement initial deviennent des `cover` ; contre-épreuves :
            --mute-rs, le cœur ne consomme plus les réponses du chargement ; --mute-stall, il oublie qu'une requête
            est en vol ; --compose : les hypothèses sur system.v deviennent des assertions et les files sont supposées
            vides à la mise sous tension, pour la composition avec le vrai system.v)
"""
import os
import re
import sys

PROPS = {"ram": "ram_props.v", "system": "system_props.v", "clint": "clint_props.v", "uart_tx": "uart_props.v"}


def insert_props(s, module, props):
    m = re.search(r"^module %s\b" % re.escape(module), s, re.M)
    assert m, f"module {module} introuvable"
    e = s.index("\nendmodule", m.start())
    s = s[:e] + "\n" + props.rstrip("\n") + "\n" + s[e:]
    # un identifiant non déclaré dans une propriété serait un fil implicite libre (assertion vide ou fausse) : interdit
    if "`default_nettype none" not in s:
        s = "`default_nettype none\n" + s
    return s


def props_file(name):
    here = os.path.dirname(os.path.abspath(__file__))
    return open(os.path.join(here, "..", "verif", "formal", name), encoding="utf-8").read()


def compose_props(props):
    """Les hypothèses de top_props.v sur system.v, remplacées par le branchement de la composition."""
    old = """  always @(*) begin
    assume (EN_obtain_rq_get == RDY_obtain_rq_get);
    assume (!EN_send_rs_put || f_pend != 2'd0 || rqs$DEQ);
    assume (f_pend == 2'd0 || EN_send_rs_put);
  end
"""
    assert props.count(old) == 1, "hypothèses sur system.v introuvables dans top_props.v"
    return props.replace(old, props_file("top_compose.v"))


def fifo2(args):
    mut = "--fifo2-mute" in args
    src, dst = [a for a in args if not a.startswith("--")]
    s = open(src, encoding="utf-8").read()
    if mut:
        old = "wire                   d0d1 = DEQ && ! full_reg ;"
        assert s.count(old) == 1, "motif d0d1 de FIFO2 introuvable"
        s = s.replace(old, "wire                   d0d1 = 1'b0 ;")
    s = insert_props(s, "FIFO2", props_file("fifo2_props.v"))
    open(dst, "w", encoding="utf-8", newline="\n").write(s)
    print(f"{dst} : propriétés insérées dans FIFO2" + (" ; FIFO2 mutée" if mut else ""))


def mktop(args):
    cover = "--cover" in args
    src, dst = [a for a in args if not a.startswith("--")]
    s = open(src, encoding="utf-8").read()
    if "--mute-rs" in args:
        old = "assign WILL_FIRE_RL_proc_m10_pgmInitRs =\n\t     !proc_m10_pinit &&"
        assert s.count(old) == 1, "motif de la règle pgmInitRs introuvable"
        s = s.replace(old, "assign WILL_FIRE_RL_proc_m10_pgmInitRs =\n\t     1'b0 && !proc_m10_pinit &&")
    if "--mute-stall" in args:
        old = "assign proc_m13_stall$D_IN = !MUX_proc_m7_pff_rv$port0__write_1__PSEL_2 ;"
        assert s.count(old) == 1, "motif du registre stall introuvable"
        s = s.replace(old, "assign proc_m13_stall$D_IN = 1'b0 ;")
    if "--mute-exec" in args:
        # le premier reste (`%` en fin de ligne) devient une division : rem ou remu faux
        assert s.count(" %\n") >= 1, "aucun opérateur % en fin de ligne"
        s = s.replace(" %\n", " /\n", 1)
    if "--mute-dec" in args:
        # le premier opérande d'un décodage est lu au registre rs2 au lieu de rs1
        old = "always@(proc_m3_pff_rv or proc_m4_rf)\n  begin\n    case (proc_m3_pff_rv[84:80])"
        assert s.count(old) == 1, "sélection de rs1 dans le banc de registres introuvable"
        s = s.replace(old, "always@(proc_m3_pff_rv or proc_m4_rf)\n  begin\n    case (proc_m3_pff_rv[89:85])")
    if "--mute-csr" in args:
        # misa se lit avec un bit de plus (0x40101101) ; faute de littéral, le bloc privilégié n'est plus écrit
        if s.count("32'h40101100") >= 1:
            s = s.replace("32'h40101100", "32'h40101101", 1)
        else:
            s2 = re.sub(r"assign proc_m13_priv\$EN =\n(.*?) ;", "assign proc_m13_priv$EN = 1'b0 ;", s, count=1, flags=re.S)
            assert s2 != s, "ni misa ni autorisation d'écriture du bloc privilégié"
            s = s2
    if "--epoch-inline" in args:
        if "--mute-epoch" in args:
            # la correction du pc ne bascule plus l'époque du fetch : les époques se désaccordent
            old = "assign proc_m10_fEpoch$EN = WILL_FIRE_RL_proc_m10_modifyPc ;"
            assert s.count(old) == 1, "bascule de fEpoch introuvable"
            s = s.replace(old, "assign proc_m10_fEpoch$EN = 1'b0 ;")
        s = insert_props(s, "mkTop", props_file("top_props.v") + "\n" + props_file("top_epoch_props.v"))
        open(dst, "w", encoding="utf-8", newline="\n").write(s)
        return print(f"{dst} : propriétés du protocole et des époques insérées dans mkTop")
    if "--gap-inline" in args:
        # borne en cycles entre deux retraits (T14) : protocole + époques + top_gap_props.v ; avec --compose, les
        # hypothèses sur system.v deviennent des assertions (le sommet est alors le vrai system.v)
        props = props_file("top_props.v")
        if "--compose" in args:
            props = compose_props(props)
        s = insert_props(s, "mkTop", props + "\n" + props_file("top_epoch_props.v") + "\n" + props_file("top_gap_props.v"))
        open(dst, "w", encoding="utf-8", newline="\n").write(s)
        return print(f"{dst} : propriétés du protocole, des époques et de la borne entre retraits insérées dans mkTop"
                     + (" (composition)" if "--compose" in args else ""))
    if "--csr-inline" in args:
        s = insert_props(s, "mkTop", props_file("top_csr_props.v"))
        open(dst, "w", encoding="utf-8", newline="\n").write(s)
        return print(f"{dst} : propriétés des instructions CSR insérées dans mkTop" + (" ; muté" if "--mute-csr" in args else ""))
    if "--mute-trap" in args:
        # le bloc privilégié n'est plus écrit : l'entrée en trap ne laisse aucune trace
        s2 = re.sub(r"assign proc_m13_priv\$EN =\n(.*?) ;", "assign proc_m13_priv$EN = 1'b0 ;", s, count=1, flags=re.S)
        assert s2 != s, "autorisation d'écriture du bloc privilégié introuvable"
        s = s2
    if "--trap-inline" in args:
        s = insert_props(s, "mkTop", props_file("top_trap_props.v"))
        open(dst, "w", encoding="utf-8", newline="\n").write(s)
        return print(f"{dst} : propriétés de l'entrée en trap insérées dans mkTop" + (" ; priv muté" if "--mute-trap" in args else ""))
    if "--mute-wb" in args:
        # le retrait n'écrit plus le registre de destination
        old = "assign proc_m4_rf$EN =\n\t     WILL_FIRE_RL_proc_m13_repLd || WILL_FIRE_RL_proc_m13_wbNm ;"
        assert s.count(old) == 1, "autorisation d'écriture du banc de registres introuvable"
        s = s.replace(old, "assign proc_m4_rf$EN =\n\t     WILL_FIRE_RL_proc_m13_repLd ;")
    if "--wb-inline" in args:
        s = insert_props(s, "mkTop", props_file("top_wb_props.v"))
        open(dst, "w", encoding="utf-8", newline="\n").write(s)
        return print(f"{dst} : propriétés du retrait sans trap insérées dans mkTop" + (" ; écriture mutée" if "--mute-wb" in args else ""))
    if "--mute-ctl" in args:
        # le passage direct de l'exécution accepte aussi les instructions ordinaires (deux règles pour un même élément)
        old = "proc_m6_pff_rv[204] && proc_m6_pff_rv[203:202] != 2'h3 &&"
        assert s.count(old) == 1, "garde d'execBypass introuvable"
        s = s.replace(old, "proc_m6_pff_rv[204] && proc_m6_pff_rv[203:202] != 2'h2 &&")
    if "--ctl-inline" in args:
        s = insert_props(s, "mkTop", props_file("top_ctl_props.v"))
        open(dst, "w", encoding="utf-8", newline="\n").write(s)
        return print(f"{dst} : propriétés du contrôle du pipeline insérées dans mkTop" + (" ; garde mutée" if "--mute-ctl" in args else ""))
    if "--mute-fetch" in args:
        # la requête d'instruction porte pc[IADDR+2:3] au lieu de pc[IADDR+1:2]
        m = re.findall(r"assign proc_m1_bram\$readRq_idx = proc_m10_pc\[(\d+):2\] ;", s)   # pc[IADDR+1:2] (IADDR = 14 depuis le jalon 6b)
        assert len(m) == 1, "adresse de la requête d'instruction introuvable"
        old = "assign proc_m1_bram$readRq_idx = proc_m10_pc[%s:2] ;" % m[0]
        s = s.replace(old, "assign proc_m1_bram$readRq_idx = proc_m10_pc[%d:3] ;" % (int(m[0]) + 1))
    if "--fetch-inline" in args:
        s = insert_props(s, "mkTop", props_file("top_fetch_props.v"))
        open(dst, "w", encoding="utf-8", newline="\n").write(s)
        return print(f"{dst} : propriétés de l'étage de fetch insérées dans mkTop" + (" ; adresse mutée" if "--mute-fetch" in args else ""))
    if "--mute-mem" in args:
        # lb perd son extension de signe (devient lbu)
        s2 = re.sub(r"\{24\{(\w+)\[7\]\}\}", "24'd0", s, count=1)
        assert s2 != s, "extension de signe de lb introuvable"
        s = s2
    if "--mem-inline" in args:
        s = insert_props(s, "mkTop", props_file("top_mem_props.v"))
        open(dst, "w", encoding="utf-8", newline="\n").write(s)
        return print(f"{dst} : propriétés de l'étage mémoire insérées dans mkTop" + (" ; lb muté" if "--mute-mem" in args else ""))
    if "--mute-pmpd" in args:
        # le mode des données ignore MPRV : rv32PmpUm = umode || (mprv && !mppm) redevient umode (isa-conf2 lot C défait)
        s2 = re.sub(r"\(!proc_m13_priv\[0\] \|\| proc_m13_priv\[167\]\)", "1'b1", s)
        s2 = re.sub(r"proc_m13_priv\[0\] && !proc_m13_priv\[167\]", "1'b0", s2)
        assert s2 != s, "mode des données (mprv && !mppm) introuvable"
        s = s2
    if "--pmpd-inline" in args:
        s = insert_props(s, "mkTop", props_file("top_pmpd_props.v"))
        open(dst, "w", encoding="utf-8", newline="\n").write(s)
        return print(f"{dst} : propriétés de la PMP des données insérées dans mkTop" + (" ; MPRV ignoré" if "--mute-pmpd" in args else ""))
    if "--dec-inline" in args:
        s = insert_props(s, "mkTop", props_file("top_dec_props.v"))
        open(dst, "w", encoding="utf-8", newline="\n").write(s)
        return print(f"{dst} : propriétés du décodage insérées dans mkTop" + (" ; rs1 muté" if "--mute-dec" in args else ""))
    if "--exec-inline" in args:
        # étage d'exécution dans mkTop.v (T3) : propriété combinatoire seule, sans hypothèses sur l'environnement
        s = insert_props(s, "mkTop", props_file("top_exec_props.v"))
        open(dst, "w", encoding="utf-8", newline="\n").write(s)
        return print(f"{dst} : propriétés de l'étage d'exécution insérées dans mkTop" + (" ; % muté" if "--mute-exec" in args else ""))
    props = props_file("top_props.v")
    if "--compose" in args:
        props = compose_props(props)
    if cover:
        # les assertions du chargement initial deviennent des `cover` ; celles de l'exécution (après `end else begin`)
        # sont hors de portée d'un parcours borné (le chargement dure plus de 1 024 cycles) et sont retirées
        props = re.sub(r"    end else begin\n      // exécution.*?\n    end\n", "    end\n", props, count=1, flags=re.S)
        assert "f_deq_prev))" not in props, "branche d'exécution non retirée"
        props = props.replace("assert (", "cover (")
    s = insert_props(s, "mkTop", props)
    open(dst, "w", encoding="utf-8", newline="\n").write(s)
    print(f"{dst} : propriétés insérées dans mkTop" + (" (cover)" if cover else "") + (" (composition)" if "--compose" in args else "")
          + (" ; réponses du chargement non consommées" if "--mute-rs" in args else "")
          + (" ; stall oublié" if "--mute-stall" in args else ""))


def main():
    args = sys.argv[1:]
    if "--fifo2" in args:
        return fifo2([a for a in args if a != "--fifo2"])
    if "--mktop" in args:
        return mktop([a for a in args if a != "--mktop"])
    if "--m" in args:
        src, dst = [a for a in args if not a.startswith("--")]
        s = insert_props(open(src, encoding="utf-8").read(), "mkMCheck", props_file("m_props.v"))
        open(dst, "w", encoding="utf-8", newline="\n").write(s)
        return print(f"{dst} : propriétés insérées dans mkMCheck")
    old_ram = "--ancienne-ram" in args
    compose = "--compose" in args
    clint_mut = "--clint-mute" in args
    uart_mut = "--uart-mute" in args
    args = [a for a in args if not a.startswith("--")]
    src, dst = args
    here = os.path.dirname(os.path.abspath(__file__))
    fdir = os.path.join(here, "..", "verif", "formal")
    s = open(src, encoding="utf-8").read()
    # contenu initial de la RAM quelconque
    s2 = re.sub(r"  initial begin\n(?:    \$readmemh\([^\n]*\n)+  end\n", "", s)
    assert s2 != s, "bloc $readmemh introuvable"
    s = s2
    if old_ram:
        for i in range(4):
            new = f"if (write_byte_enable[2'd{i} - rq_align]) begin"
            assert s.count(new) == 1, f"motif de la voie {i} introuvable"
            s = s.replace(new, f"if (write_byte_enable[{i}]) begin")
    if clint_mut:
        old = "      else                        mtime <= mtime + 64'h1;"
        assert s.count(old) == 1, "motif du tick du CLINT introuvable"
        s = s.replace(old, "      else                        mtime <= mtime + 64'h2;")
    if uart_mut:
        old = "if (wr) begin sh <= {1'b1, data, 1'b0}; n <= 4'd10; c <= DIV - 1; end"
        assert s.count(old) == 1, "motif de la trame de l'UART introuvable"
        s = s.replace(old, "if (wr) begin sh <= {1'b0, data, 1'b1}; n <= 4'd10; c <= DIV - 1; end")
    for module, fname in PROPS.items():
        props = open(os.path.join(fdir, fname), encoding="utf-8").read()
        if compose and module == "system":
            old = "always @(*) if (f_ram_req_prev && f_req) assume (rq_addr_is_bram);"
            assert props.count(old) == 1, "hypothèse sur le cœur introuvable dans system_props.v"
            props = props.replace(old, "always @(*) if (f_ram_req_prev && f_req) assert (rq_addr_is_bram);  // prouvée du vrai mkTop")
        s = insert_props(s, module, props)
    open(dst, "w", encoding="utf-8", newline="\n").write(s)
    print(f"{dst} : propriétés insérées dans {', '.join(PROPS)}" + (" ; RAM d'avant T13" if old_ram else "")
          + (" ; CLINT muté" if clint_mut else "") + (" ; UART muté" if uart_mut else "")
          + (" ; composition (hypothèse sur le cœur en assertion)" if compose else ""))


if __name__ == "__main__":
    main()
