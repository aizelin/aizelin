#!/usr/bin/env python3
"""Projet 11 (H) : temps constant du cœur engendré, restreint aux données, deux copies de mkTop (contrôle sur mkTop.v).

Usage : formal-tc.py [--class=alu|alum|alumf] [--mut-div] [--mut-div-zero] [--no-contract] <mkTop_ns.v> <tc_miter.v>

`mkTop_ns.v` est la fonction d'état suivant de mkTop (scripts/formal-sched.py). Le miter en instancie deux copies A et B,
chacune bouclée sur ses propres décisions de règles, mêmes entrées de contrôle (EN_*, setMtip, mémoire d'instructions),
mêmes états de contrôle, sauf les champs de DONNÉE (registres entiers, opérandes, valeur et adresse des étages, donnée des
files de requêtes/réponses), qui sont libres et différents. Hypothèses :
  - classe d'instructions : tout mot d'instruction du pipeline et de la mémoire d'instructions est dans la classe visée ;
  - contrat de fuite : la correction de pc (file w2d : validité et {pc, pc suivant réel}) est la même dans A et B ;
  - la donnée d'une réponse n'est libre qu'après le chargement initial (pinit).
Assertions : à chaque cycle, mêmes règles tirées, mêmes requêtes (hors donnée écrite), mêmes gardes, et le prochain état
est de nouveau égal hors champs de donnée (relation inductive). Les contre-épreuves retirent le contrat ou rendent une règle
dépendante de la donnée.
"""
import re
import sys

flags = [a for a in sys.argv[1:] if a.startswith("--")]
src, dst = [a for a in sys.argv[1:] if not a.startswith("--")]
cls = "alu"
for f in flags:
    if f.startswith("--class="):
        cls = f.split("=", 1)[1]
mut_div = "--mut-div" in flags
no_contract = "--no-contract" in flags
no_addr = "--no-addr" in flags
no_priv = "--no-priv" in flags
t = open(src, encoding="utf-8").read()
if mut_div:
    # contre-épreuve : le tirage de execNm dépend de l'opérande val2 (diviseur nul = un cycle de plus)
    old = "proc_m6_pff_rv[204] && proc_m6_pff_rv[203:202] == 2'h3 &&"
    assert t.count(old) == 1
    t = t.replace(old, "proc_m6_pff_rv[204] && proc_m6_pff_rv[203:202] == 2'h3 && proc_m6_pff_rv[128:97] != 32'd0 &&")

# signaux internes exposés : la correction de pc déposée dans la file w2d ce cycle (port 0 du registre m7)
t = t.replace("module mkTop_ns(CLK,", "module mkTop_ns(tc_need, tc_npc, CLK,", 1)
t = t.replace("  // signals for module outputs", "  output tc_need;\n  output [31:0] tc_npc;\n  assign tc_need = !IF_IF_proc_m13_priv_66_BIT_133_67_AND_NOT_proc_ETC___d1572;\n  assign tc_npc = MUX_proc_m7_pff_rv$port0__write_1__VAL_3[31:0];\n  // signals for module outputs", 1)
m = re.search(r"^module mkTop_ns\((.*?)\);", t, re.M | re.S)
assert m
inputs, outputs, widths = [], [], {}
for mm in re.finditer(r"^\s*(input|output)\s+(\[(\d+)\s*:\s*0\]\s*)?([^;]+);", t, re.M):
    kind, w, names = mm.group(1), mm.group(3), mm.group(4)
    for n in [x.strip() for x in names.split(",")]:
        widths[n] = int(w) + 1 if w else 1
        (inputs if kind == "input" else outputs).append(n)
loops = {n: n[:-2] + "$o" for n in inputs if n.startswith("WILL_FIRE_RL_") and n.endswith("$i")}


def bits(*ranges):
    """masque à 1 sur les plages [hi, lo] données"""
    v = 0
    for hi, lo in ranges:
        v |= ((1 << (hi - lo + 1)) - 1) << lo
    return v


# champs de DONNÉE (libres, différents entre A et B) ; tout le reste d'un état est égal
FULL = lambda n: (1 << widths[n]) - 1
DATA = {
    "proc_m4_rf": FULL("proc_m4_rf"),
    "proc_m6_pff_rv": bits((196, 165), (160, 97)),       # adresse, val1, val2 du d2e
    "proc_m13_priv": bits((201, 170)),                   # mtval : cible désalignée d'un saut (donnée, sans effet sur le contrôle)
    "proc_m13_stalled": bits((196, 165), (160, 97)),     # même disposition (sans le bit de validité)
    "proc_m9_pff_rv": bits((228, 197), (192, 129), (31, 0)),   # adresse, val1, val2, val de l'e2w
    "rqs_s_data0": bits((31, 0)), "rqs_s_data1": bits((31, 0)),   # donnée écrite d'une requête
    "rss_s_data0": FULL("rss_s_data0"), "rss_s_data1": FULL("rss_s_data1"),   # donnée lue d'une réponse
}
if cls == "csr":   # mscratch, mcause, mtval : pur stockage, jamais lus par le contrôle
    DATA["proc_m13_priv"] = bits((329, 298), (233, 170))
states = [n for n in inputs if (n.startswith("proc_") or n.startswith("rqs_s_") or n.startswith("rss_s_") or n == "bram_s_data")
          and not n.endswith("$cut")]
cuts = [n for n in inputs if n.endswith("$cut")]
special = {"send_rs_put"}
free = [n for n in inputs if n not in loops and n not in states and n not in cuts and n not in special
        and n not in ("CLK", "RST_N")]


def esc(n):
    return "\\" + n + " " if "$" in n else n


def rg(w):
    return "[%d:0] " % (w - 1) if w > 1 else ""


def decl(p, n, w):
    return "  wire %s%s;\n" % (rg(w), esc(p + n))


# ---- ports du miter : entrées de contrôle partagées, états de contrôle partagés, états de donnée par copie
ports = []
for n in free:
    ports.append("input wire %s%s" % (rg(widths[n]), esc(n)))
for n in states:
    if n in DATA:
        ports.append("input wire %s%s" % (rg(widths[n]), esc(n + "_a")))
        ports.append("input wire %s%s" % (rg(widths[n]), esc(n + "_b")))
    else:
        ports.append("input wire %s%s" % (rg(widths[n]), esc(n)))
for n in cuts:   # résultats des opérateurs coupés (*, /, %) : libres, propres à chaque copie
    ports.append("input wire %s%s" % (rg(widths[n]), esc(n + "_a")))
    ports.append("input wire %s%s" % (rg(widths[n]), esc(n + "_b")))
ports.append("input wire [31:0] send_rs_put_a")
ports.append("input wire [31:0] send_rs_put_b")
s = "`default_nettype none\nmodule tc_miter(\n  " + ",\n  ".join(ports) + "\n);\n"
for c in "ab":
    for n in outputs:
        s += decl(c + "_", n, widths[n])
    for n in loops:
        s += decl(c + "_", n, widths[n])
    conn = [".CLK(1'b0)", ".RST_N(1'b1)"]
    for n in free:
        conn.append(".%s(%s)" % (esc(n), esc(n)))
    for n in states:
        conn.append(".%s(%s)" % (esc(n), esc(n + "_" + c) if n in DATA else esc(n)))
    for n in cuts:
        conn.append(".%s(%s)" % (esc(n), esc(n + "_" + c)))
    conn.append(".send_rs_put(send_rs_put_%s)" % c)
    for n, o in loops.items():
        conn.append(".%s(%s)" % (esc(n), esc(c + "_" + o)))
    for n in outputs:
        conn.append(".%s(%s)" % (esc(n), esc(c + "_" + n)))
    s += "  mkTop_ns tc_%s(\n    " % c + ",\n    ".join(conn) + ");\n"


def st(c, n):
    """état courant de la copie c"""
    return esc(n + "_" + c) if n in DATA else esc(n)


# état suivant des registres : X$EN ? X$D_IN : X
regs = [n for n in states if n.startswith("proc_")]
for c in "ab":
    for r in regs:
        s += "  wire %s%s = %s ? %s : %s;\n" % (rg(widths[r]), esc("n%s_" % c + r), esc(c + "_" + r + "$EN"), esc(c + "_" + r + "$D_IN"), st(c, r))


# classe d'instructions
def class_body(inst):
    op, f7 = "%s[6:0]" % inst, "%s[31:25]" % inst
    alu = "(%s == 7'h37 || %s == 7'h17 || %s == 7'h6f || %s == 7'h67 || %s == 7'h63 || %s == 7'h13)" % ((op,) * 6)
    rr_nom = "(%s == 7'h33 && %s != 7'h01)" % (op, f7)
    rr_m = "(%s == 7'h33)" % op
    if cls == "alu":
        return "(%s || %s)" % (alu, rr_nom)
    if cls == "alum":
        return "(%s || %s)" % (alu, rr_m)
    if cls == "mem":
        return "(%s || %s || %s == 7'h03 || %s == 7'h23)" % (alu, rr_m, op, op)
    if cls == "csr":   # + Zicsr, ecall/ebreak/mret/wfi (opcode système 0x73), fence (0x0f)
        return "(%s || %s || %s == 7'h03 || %s == 7'h23 || %s == 7'h73 || %s == 7'h0f)" % (alu, rr_m, op, op, op, op)
    raise SystemExit("classe inconnue " + cls)


s += "  function in_cls(input [31:0] w);\n    in_cls = %s;\n  endfunction\n" % class_body("w")


s += "  function [1:0] op_of(input [31:0] w);\n    op_of = w[6:0] == 7'h03 ? 2'd0 : w[6:0] == 7'h23 ? 2'd1 : 2'd3;\n  endfunction\n"
MEM = cls in ("mem", "csr")


def in_class(inst):
    return "in_cls(%s)" % inst


# légalité fine des codages : les instructions de la classe sont supposées légales (RV32I/M), sinon wbNm trappe selon le mot,
# ce qui est public (même mot dans A et B) : aucune hypothèse de plus n'est nécessaire.
s += "  always @(*) begin\n"
# 1. mêmes mots d'instruction en mémoire d'instructions
s += "    assume (%s);\n" % in_class("bram_rf_D_OUT_1")
s += "    assume (!proc_m1_readRq || %s);\n" % in_class("bram_s_data")
s += "    assume (!proc_m3_pff_rv[97] || %s);\n" % in_class("proc_m3_pff_rv[96:65]")
s += "    assume (!proc_m6_pff_rv_a[204] || %s);\n" % in_class("proc_m6_pff_rv_a[96:65]")
s += "    assume (!proc_m9_pff_rv_a[236] || %s);\n" % in_class("proc_m9_pff_rv_a[128:97]")
s += "    assume (!proc_m13_stall || %s);\n" % in_class("proc_m13_stalled_a[96:65]")
s += "    assume (!proc_m6_pff_rv_a[204] || proc_m6_pff_rv_a[203:202] == op_of(proc_m6_pff_rv_a[96:65]));\n    assume (!proc_m9_pff_rv_a[236] || proc_m9_pff_rv_a[235:234] == op_of(proc_m9_pff_rv_a[128:97]));\n"
if MEM:
    s += "    assume (!proc_m13_stall || proc_m13_stalled_a[203:202] == op_of(proc_m13_stalled_a[96:65]));\n    assume (!proc_m13_stall || proc_m13_stalled_a[203:202] != 2'd3);\n"
else:
    s += "    assume (!proc_m13_stall);\n"
# les états de contrôle se retrouvent à l'identique dans les deux copies : les champs de contrôle des états partagés par
# construction ; pour les états à champs de donnée, masque explicite
for n in DATA:
    if n.startswith("rss_s"):
        continue
    mask = DATA[n]
    s += "    assume (((%s ^ %s) & %d'h%x) == %d'h0);\n" % (st("a", n), st("b", n), widths[n], (1 << widths[n]) - 1 - mask, widths[n])
# 2. la donnée d'une réponse n'est libre qu'après le chargement initial
s += "    assume (proc_m10_pinit || (rss_s_data0_a == rss_s_data0_b && rss_s_data1_a == rss_s_data1_b && send_rs_put_a == send_rs_put_b));\n"
s += "    assume (rss_s_empty || rss_s_full);   // codage de FIFO2 (EMPTY_N, FULL_N)\n"
# 3. contrat de fuite : la correction de pc est la même
if not no_contract:
    # pour l'instruction de tête de l'étage e2w, d'époque courante : la prédiction est juste dans A ssi dans B, et le pc suivant
    # réel est le même (suite des pc identique) ; un trap (cible désalignée) fait aussi changer de mode sans modifier la suite
    # des pc (cible = mtvec) : même issue de trap
    cur = "(proc_m9_pff_rv_a[236] && proc_m9_pff_rv_a[32] == proc_m8_eEpoch)"
    if not no_addr:
      s += "    assume (!(%s && proc_m9_pff_rv_a[235:234] != 2'd3) || proc_m9_pff_rv_a[228:197] == proc_m9_pff_rv_b[228:197]);\n" % cur
    s += "    assume (!%s || (a_tc_need == b_tc_need && a_tc_npc == b_tc_npc));\n" % cur
    if not no_priv:
      s += ("    assume (!(%s && (%s || %s)) || ((na_proc_m13_priv ^ nb_proc_m13_priv) & %d'h%x) == %d'h0);\n"
          % (cur, esc("a_WILL_FIRE_RL_proc_m13_wbNm$o"), esc("a_WILL_FIRE_RL_proc_m13_wbNmZ$o"), 330, (1 << 330) - 1 - DATA["proc_m13_priv"], 330))
s += "  end\n  always @(*) begin\n"
# ---- assertions : tout ce qui est observable par le temps ou par le contrat est égal
cmp_skip = set()
for n in outputs:
    if n.endswith("$D_IN") and n[:-5] in DATA:
        pass
for n in outputs:
    if n.startswith("WILL_FIRE_RL_") or n.startswith("RDY_") or n.endswith("$EN") or n.startswith("proc_m1_bram") \
            or n in ("rqs_n_full", "rqs_n_empty", "rss_n_full", "rss_n_empty", "bram_rf_ADDR_1", "bram_rf_ADDR_IN", "bram_rf_WE", "bram_n_data"):
        s += "    assert (%s == %s);\n" % (esc("a_" + n), esc("b_" + n))
# adresse d'une requête sortante : le contrat la rend égale ; sa donnée (bits 31:0) est libre
s += "    assert (a_obtain_rq_get[68:32] == b_obtain_rq_get[68:32]);\n"
s += "    assert (!a_bram_rf_WE || a_bram_rf_D_IN == b_bram_rf_D_IN);\n"
# prochain état : égal hors champs de donnée
for r in regs:
    mask = DATA.get(r, 0)
    s += "    assert (((%s ^ %s) & %d'h%x) == %d'h0);\n" % (esc("na_" + r), esc("nb_" + r), widths[r], (1 << widths[r]) - 1 - mask, widths[r])
for r, cnt in (("rqs", 69), ("rss", 32)):
    for k in ("0", "1"):
        n = "%s_n_data%s" % (r, k)
        mask = DATA.get("%s_s_data%s" % (r, k), 0)
        s += "    assert (((%s ^ %s) & %d'h%x) == %d'h0);\n" % (esc("a_" + n), esc("b_" + n), cnt, (1 << cnt) - 1 - mask, cnt)
# la classe se conserve (les instructions déposées sont dans la classe) : sinon l'hypothèse de classe ne serait pas inductive
s += "    assert (!%s || %s);\n" % (esc("na_proc_m6_pff_rv") + "[204]", in_class(esc("na_proc_m6_pff_rv") + "[96:65]"))
s += "    assert (!%s || %s);\n" % (esc("na_proc_m3_pff_rv") + "[97]", in_class(esc("na_proc_m3_pff_rv") + "[96:65]"))
s += "    assert (!%s || %s);\n" % (esc("na_proc_m9_pff_rv") + "[236]", in_class(esc("na_proc_m9_pff_rv") + "[128:97]"))
s += "    assert (!%s || %s);\n" % (esc("na_proc_m13_stall"), in_class(esc("na_proc_m13_stalled") + "[96:65]"))
s += "    assert (!%s[204] || %s[203:202] == op_of(%s[96:65]));\n    assert (!%s[236] || %s[235:234] == op_of(%s[128:97]));\n" % ((esc("na_proc_m6_pff_rv"),) * 2 + (esc("na_proc_m6_pff_rv"),) + (esc("na_proc_m9_pff_rv"),) * 2 + (esc("na_proc_m9_pff_rv"),))
if MEM:
    s += "    assert (!%s || %s[203:202] == op_of(%s[96:65]));\n" % (esc("na_proc_m13_stall"), esc("na_proc_m13_stalled"), esc("na_proc_m13_stalled"))
else:
    s += "    assert (!%s);\n" % esc("na_proc_m13_stall")
s += "  end\n"
# non-vacuité (tâche cover) : exécution d'une instruction réelle dont les opérandes diffèrent, avec ou sans correction de pc
s += "  wire cv_w = %s || %s;\n" % (esc("a_WILL_FIRE_RL_proc_m13_wbNm$o"), esc("a_WILL_FIRE_RL_proc_m13_wbNmZ$o"))
s += "  wire cv_cur = proc_m9_pff_rv_a[236] && proc_m9_pff_rv_a[32] == proc_m8_eEpoch;\n"
s += "  always @(*) begin\n"
s += "    cover (cv_w && cv_cur && proc_m9_pff_rv_a[192:161] != proc_m9_pff_rv_b[192:161] && a_tc_need);   // retrait avec correction, opérandes différents\n"
s += "    cover (cv_w && cv_cur && proc_m9_pff_rv_a[192:161] != proc_m9_pff_rv_b[192:161] && !a_tc_need);  // retrait sans correction\n"
s += "    cover (%s && proc_m6_pff_rv_a[128:97] != proc_m6_pff_rv_b[128:97] && proc_m6_pff_rv_a[96:65] != 32'd0);   // exécution, opérandes différents\n" % esc("a_WILL_FIRE_RL_proc_m12_execNm$o")
s += "    cover (%s && proc_m4_rf_a != proc_m4_rf_b);   // décodage, registres différents\n" % ("a_WILL_FIRE_RL_proc_m11_decodeNm$o".replace("a_W", "\\a_W") + "  " if False else esc("a_WILL_FIRE_RL_proc_m11_decodeNm$o"))
s += "  end\n"
if cls == "csr":   # non-vacuité du système : chaque forme retire, opérandes différents
    dif = "proc_m9_pff_rv_a[192:161] != proc_m9_pff_rv_b[192:161]"
    s += "  wire [31:0] cv_i = proc_m9_pff_rv_a[128:97];\n"
    s += "  always @(*) begin\n"
    s += "    cover (cv_w && cv_cur && cv_i[6:0] == 7'h73 && cv_i[14:12] == 3'd1 && %s && %s);   // csrrw, opérandes différents, CSR modifiée\n" % (dif, esc("a_proc_m13_priv$EN"))
    s += "    cover (cv_w && cv_cur && cv_i[6:0] == 7'h73 && (cv_i[14:12] == 3'd2 || cv_i[14:12] == 3'd3) && %s);   // csrrs/csrrc\n" % dif
    s += "    cover (cv_w && cv_cur && cv_i == 32'h30200073);   // mret\n"
    s += "    cover (cv_w && cv_cur && cv_i == 32'h00000073);   // ecall\n"
    s += "    cover (cv_w && cv_cur && cv_i == 32'h10500073);   // wfi\n"
    s += "    cover (cv_w && cv_cur && cv_i[6:0] == 7'h0f);   // fence\n"
    s += "  end\n"
s += "endmodule\n"
open(dst, "w", encoding="utf-8", newline="\n").write(s)
print("%s : classe %s, %d états, %d entrées de contrôle, %d décisions bouclées" % (dst, cls, len(states), len(free), len(loops)))
open(dst + ".ns.v", "w", encoding="utf-8", newline="\n").write(t)
