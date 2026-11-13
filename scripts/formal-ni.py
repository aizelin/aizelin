#!/usr/bin/env python3
"""T6 : le cœur engendré ignore la donnée de la réponse à un rangement (non-interférence), contrôle sur mkTop.v.

Usage : formal-ni.py [--mute] <mkTop_ns.v> <ni_miter.v>

`mkTop_ns.v` est la fonction d'état suivant de mkTop (scripts/formal-sched.py). Le miter en instancie deux copies, A et B,
bouclées sur leurs propres décisions de règles, mêmes entrées, mêmes registres, sauf la tête de la file `rss`
(`rss_s_data0`) qui diffère. La tête de `rss` ne peut différer que si `rss` est vide, ou si le cœur attend la réponse d'un
rangement (`pinit`, `stall`, genre de l'opération en attente = rangement, `rss` non pleine). Faits d'état supposés par le
contrôle, chacun justifié par une assertion prouvée du Verilog engendré :
  H1  `pinit` => `f_inflight == stall`           verif/formal/top_props.v:65 (assert, branche `pinit`)
  H2  `rss$EMPTY_N == (f_rs_occ != 0)`, `rss$FULL_N == (f_rs_occ != 2)`   top_props.v:48-49 (assert)
  H3  `!EN_send_rs_put || f_pend != 0 || rqs$DEQ`   top_props.v:28 (hypothèse de `top_prove`), assertion de la composition
      avec le vrai `system.v` : verif/formal/top_compose.v:23
De H1 et H2, quand le cœur attend un rangement (`stall`) et que `rss` n'est pas vide : `f_rs_occ == 1`, `f_rq_occ == 0`,
`f_pend == 0`; H3 donne alors `!EN_send_rs_put` (hypothèse du miter). Non mécanisé : que l'unique élément de `rss` soit la
réponse de la requête en attente (une seule requête en vol, files en ordre).
Assertions : toutes les sorties de A et B sont égales (donc les états suivants, les requêtes émises, les gardes),
sauf la tête de `rss`, qui ne peut différer à l'état suivant que dans les mêmes cas : la relation est inductive.
Contre-épreuve (--mute) : le bit d'arrêt du cœur dépend de la donnée quand `repSt` tire (le cœur lit la donnée de la réponse à un
rangement).
"""
import re
import sys

mute = "--mute" in sys.argv
src, dst = [a for a in sys.argv[1:] if not a.startswith("--")]
t = open(src, encoding="utf-8").read()
if mute:
    # le bit d'arrêt dépend de la donnée de la réponse quand repSt tire : le cœur lit la donnée d'un rangement
    mm0 = re.search(r"^  assign proc_m13_stall\$D_IN =(.*?);", t, re.M | re.S)
    assert mm0, "proc_m13_stall$D_IN introuvable"
    t = t.replace(mm0.group(0), "  assign proc_m13_stall$D_IN =" + mm0.group(1) + " ^ (WILL_FIRE_RL_proc_m13_repSt && rss_s_data0[0]) ;")
m = re.search(r"^module mkTop_ns\((.*?)\);", t, re.M | re.S)
assert m
ports = [p.strip() for p in m.group(1).split(",")]
inputs, outputs, widths = [], [], {}
for mm in re.finditer(r"^\s*(input|output)\s+(\[(\d+)\s*:\s*0\]\s*)?([^;]+);", t, re.M):
    kind, w, names = mm.group(1), mm.group(3), mm.group(4)
    for n in [x.strip() for x in names.split(",")]:
        widths[n] = int(w) + 1 if w else 1
        (inputs if kind == "input" else outputs).append(n)
# les entrées de décision `WILL_FIRE_RL_r$i` sont bouclées sur la sortie `WILL_FIRE_RL_r$o` de la même copie
loops = {n: n[:-2] + "$o" for n in inputs if n.startswith("WILL_FIRE_RL_") and n.endswith("$i")}
free = [n for n in inputs if n not in loops and n not in ("CLK", "RST_N")]


def esc(n):
    return "\\" + n + " " if "$" in n else n


def decl(prefix, n, w):
    return "  wire %s%s;\n" % ("[%d:0] " % (w - 1) if w > 1 else "", esc(prefix + n))


s = "`default_nettype none\nmodule ni_miter(\n  " + ",\n  ".join(
    ("input wire %s%s" % ("[%d:0] " % (widths[n] - 1) if widths[n] > 1 else "", esc(n))) for n in free if n != "rss_s_data0") \
    + ",\n  input wire [%d:0] rss_s_data0_a,\n  input wire [%d:0] rss_s_data0_b\n);\n" % (widths["rss_s_data0"] - 1, widths["rss_s_data0"] - 1)
for c in "ab":
    for n in outputs:
        s += decl(c + "_", n, widths[n])
    for n in loops:
        s += decl(c + "_", n, widths[n])
    inst = ["  mkTop_ns ni_%s(" % c]
    conn = [".CLK(1'b0)", ".RST_N(1'b1)"]
    for n in free:
        if n == "rss_s_data0":
            conn.append(".rss_s_data0(rss_s_data0_%s)" % c)
        else:
            conn.append(".%s(%s)" % (esc(n), esc(n)))
    for n, o in loops.items():
        conn.append(".%s(%s)" % (esc(n), esc(c + "_" + o)))
    for n in outputs:
        conn.append(".%s(%s)" % (esc(n), esc(c + "_" + n)))
    s += inst[0] + ",\n    ".join(conn) + ");\n"
# hypothèses et assertions
S = lambda n: n  # état courant (entrée)
cdiff = ("(!rss_s_empty || (proc_m10_pinit && proc_m13_stall && proc_m13_stalled[203:202] == 2'h1 && rss_s_full))")
cdiff_next = ("(!a_rss_n_empty || (proc_m10_pinit_n && proc_m13_stall_n && proc_m13_stalled_n[203:202] == 2'h1 && a_rss_n_full))")
for r in ("proc_m10_pinit", "proc_m13_stall", "proc_m13_stalled"):
    assert r in widths, r
s += "  // état suivant des registres touchés par la relation (X$EN ? X$D_IN : X, copie A)\n"
for r in ("proc_m10_pinit", "proc_m13_stall", "proc_m13_stalled"):
    s += "  wire %s%s_n = %s ? %s : %s;\n" % ("[%d:0] " % (widths[r] - 1) if widths[r] > 1 else "", r, esc("a_" + r + "$EN"), esc("a_" + r + "$D_IN"), r)
s += "  always @(*) begin\n"
s += "    assume (rss_s_data0_a == rss_s_data0_b || %s);\n" % cdiff
s += "    assume (rss_s_empty || rss_s_full);   // codage de FIFO2 (EMPTY_N, FULL_N) : non vide ou non pleine\n"
s += ("    // une seule requête en vol quand le cœur attend un rangement (top_props.v : f_inflight == stall) : la réponse est dans\n"
      "    // rss, rien n'est en route, system.v ne dépose rien\n"
      "    assume (!(proc_m10_pinit && proc_m13_stall && proc_m13_stalled[203:202] == 2'h1 && rss_s_empty && EN_send_rs_put));\n")
s += "  end\n  always @(*) begin\n"
for n in outputs:
    if n in ("rss_n_data0", "bram_rf_D_IN"):
        continue
    s += "    assert (%s == %s);\n" % (esc("a_" + n), esc("b_" + n))
s += "    assert (!a_bram_rf_WE || a_bram_rf_D_IN == b_bram_rf_D_IN);   // la donnée du banc ne compte que si l'écriture est validée\n"
s += "    assert (a_rss_n_data0 == b_rss_n_data0 || %s);\n" % cdiff_next
s += "  end\nendmodule\n"
open(dst, "w", encoding="utf-8", newline="\n").write(s)
print("%s : %d entrées libres, %d sorties comparées, %d décisions bouclées" % (dst, len(free), len(outputs), len(loops)))
open(dst + ".ns.v", "w", encoding="utf-8", newline="\n").write(t)   # la fonction d'état suivant lue (mutée avec --mute)
