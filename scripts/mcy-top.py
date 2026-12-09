#!/usr/bin/env python3
"""Mutation du Verilog engendré (variante maison de mcy) pour la tâche top_exec_prove.
usage : mcy-top.py gen  mkTop_<étage>.v DIR [exec|dec|fetch]      écrit DIR/m0001.v … et DIR/list.txt
Domaine : les `assign` dans le cône combinatoire de x_6__h38590 (la valeur d'execNm que la propriété compare)
et dans le texte de la propriété exclu (le bloc de propriétés est après `// ---`/le module ajouté)."""
import re, sys, os
src = open(sys.argv[2], encoding="utf-8").read()
# bloc de propriétés inséré : tout ce qui contient fe_ref ; on ne mute que les assign hors propriétés
asg = list(re.finditer(r"^[ \t]*assign\s+([\w$\.]+)\s*=(.*?);\s*$", src, re.S | re.M))
body = {}
for m in asg: body[m.group(1)] = m
class B:  # bloc `always@(...) begin ... end` : sa région d'expressions, vue comme un assign de chaque fil qu'il pilote
    def __init__(s, a, b): s.a, s.b = a, b
    def start(s): return s.a
    def group(s, i): return src[s.a:s.b]
    def span(s): return (s.a, s.b)
for m in re.finditer(r"^  always@\([^)]*\)\n(?:.*\n)*?  end\n", src, re.M):
    if "fe_" in m.group(0): continue
    for n in set(re.findall(r"^\s*(?:\w+\s*:\s*)?([\w$]+)\s*=[^=]", m.group(0), re.M)):
        if n not in body: body[n] = B(m.start(), m.end())
ids = lambda t: set(re.findall(r"[A-Za-z_][\w$]*", t))
ROOTS = {"exec": ["x_6__h38590"],
         "dec": ["MUX_proc_m6_pff_rv$port1__write_1__VAL_1", "MUX_proc_m6_pff_rv$port1__write_1__VAL_2", "MUX_proc_m6_pff_rv$port1__write_1__VAL_3"],
         "fetch": ["proc_m10_pc$D_IN", "proc_m10_pcUpdated$D_IN"]}
root = "x_6__h38590"   # valeur de execNm déposée dans e2w (MUX_proc_m9_pff_rv$port1__write_1__VAL_1, bits 31:0)
cone, todo = set(), list(ROOTS[sys.argv[4] if len(sys.argv) > 4 else 'exec'])
while todo:
    n = todo.pop()
    if n in cone or n not in body: continue
    cone.add(n)
    todo += [i for i in ids(body[n].group(2 if not isinstance(body[n], B) else 0)) if i in body]
OPS = [(r"(?<![+\-])\+(?![+])", "-"), (r"(?<![\-])\-(?![\-])", "+"), (r"(?<!&)&(?!&)", "|"), (r"(?<!\|)\|(?!\|)", "&"),
       (r"\^", "&"), (r"==", "!="), (r"!=", "=="), (r"<<", ">>"), (r">>>", ">>"), (r"(?<![<>])>>(?!>)", "<<"),
       (r"(?<![<>=!])<(?![<=])", ">="), (r"(?<![<>=!-])>(?![>=])", "<="), (r"1'b1", "1'b0"), (r"1'b0", "1'b1"),
       (r"\*", "+"), (r"\?", "?")]
# entrées de la propriété (lues comme registres/valeurs données, pas vérifiées ici) : leur cône est exclu
STOPS = {"fetch": ["proc_m7_pff_rv$port1__read"]}
def fanin(rs):
    c, t = set(), list(rs)
    while t:
        n = t.pop()
        if n in c or n not in body: continue
        c.add(n); t += [i for i in ids(body[n].group(2 if not isinstance(body[n], B) else 0)) if i in body]
    return c
cone -= fanin(STOPS.get(sys.argv[4] if len(sys.argv) > 4 else 'exec', []))
out = sys.argv[3]; os.makedirs(out, exist_ok=True)
k = 0; lst = []; seen = set()
for n in sorted(cone, key=lambda n: body[n].start()):
    m = body[n]; e0, e1 = (m.span() if isinstance(m, B) else (m.start(2), m.end(2)))
    expr = src[e0:e1]
    if "fe_" in expr or "$past" in expr: continue
    if isinstance(m, B) and (e0, e1) in seen: continue
    seen.add((e0, e1))
    for pat, rep in OPS:
        if rep == "?": continue
        for mm in re.finditer(pat, expr):
            if pat in (r"\^",) and expr[mm.start()-1:mm.start()] == "~": continue
            k += 1
            mut = src[:e0] + expr[:mm.start()] + rep + expr[mm.end():] + src[e1:]
            open(f"{out}/m{k:04d}.v", "w", encoding="utf-8").write(mut)
            lst.append(f"m{k:04d} {n} {pat}->{rep} @{mm.start()}")
open(f"{out}/list.txt", "w").write("\n".join(lst) + "\n")
print(len(cone), "assign dans le cône,", k, "mutants")
