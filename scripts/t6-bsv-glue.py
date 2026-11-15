#!/usr/bin/env python3
"""T6 : du Bluespec imprimé par Kami pour `sysMem` au module `mkG` que `bsc` sait compiler.

Entrée : SysMem.bsv, sortie de l'imprimeur de Kami (scripts/t6-gen.sh).  Sortie : SysMemG.bsv.
Retouches de présentation (aucune ne change une expression imprimée), sauf l'option `--shift` décrite plus bas :
  - le type `void` de largeur nulle des chargements est retiré (bsc ne sait pas le dimensionner) ;
  - les extractions d'octets emboîtées `((x_8)[31:8])[23:8]...` deviennent `(x_8)[23:16]` etc. ;
  - `truncate(i)` des index de la mémoire devient `trIdx(i)`, de largeur explicite (le type de l'index) ;
  - les deux règles du relais (`processLd`, `processSt`) deviennent des méthodes `relayLd`/`relaySt` du module de
    tête, pour que `bsc` ne les ordonnance pas avec les méthodes des files : le miter décide de l'ordre des pas ;
  - le module de tête `mkG` habille le tout : méthodes `enq_rq`, `deq_rs`, `relayLd`, `relaySt`, et l'appel externe
    `mmioExec` rendu par les fils `mmio_arg`/`mmio_en` (argument) et `mmio_ret` (résultat).
Option `--shift` : réécrit les accès au vecteur mémoire (`update`, lecture d'un élément) en décalages et masques du
vecteur empaqueté, et l'initialisation énumérée en `replicate` : cela change des expressions imprimées ; l'équivalence
des deux formes est contrôlée par `scripts/t6-equiv.sh` (ABC), à la première taille de `formal-t6.sh` seulement.
"""
import math
import re
import sys

src, dst = sys.argv[1], sys.argv[2]
s = open(src, encoding="utf-8").read()
cut = s.index("module mkSysMem")
s = s[:cut]

# imports inutiles (bibliothèques de Kami absentes de ce dossier)
for imp in ["RegFile", "RegFileZero", "SimpleBRAM", "MulDiv", "SpecialFIFOs"]:
    s = s.replace("import %s::*;\n" % imp, "")

s = s.replace("((void)'(0'h0)),", "")
for old, new in [("((((x_8)[31:8])[23:8])[15:8])[7:0]", "(x_8)[31:24]"),
                 ("(((x_8)[31:8])[23:8])[7:0]", "(x_8)[23:16]"),
                 ("((x_8)[31:8])[7:0]", "(x_8)[15:8]")]:
    s = s.replace(old, new)
nv = int(re.search(r"Vector#\((\d+), Bit#\(8\)\)", s).group(1))
w = int(math.log2(nv))
assert 1 << w == nv
s = s.replace("truncate(", "trIdx(")
s = s.replace("interface Module3;", "function Bit#(%d) trIdx(Bit#(32) a) = truncate(a);\n\ninterface Module3;" % w, 1)

if "--shift" in sys.argv:
    # Forme « décalage » des accès au vecteur mémoire : `update(v, i, x)` et `v[i]` deviennent des décalages et masques
    # du vecteur empaqueté (même sémantique : l'élément 0 est à poids faible). `bsc` déplie sinon chaque accès en un
    # `case` de N branches, et le temps croît plus vite que N.
    nb = nv * 8
    s = re.sub(r"vec\((?:\s*8'h0,?)+\s*\)", "replicate(8'h0)", s)   # initialisation à zéro, sans énumérer N éléments
    helpers = """function Vector#(%(n)d, Bit#(8)) updB(Vector#(%(n)d, Bit#(8)) v, Bit#(%(w)d) i, Bit#(8) x);
    Bit#(%(nb)d) p = pack(v);
    Bit#(%(w3)d) sh = {i, 3'b000};
    Bit#(%(nb)d) m = 'hFF << sh;
    return unpack((p & ~m) | (zeroExtend(x) << sh));
endfunction

function Bit#(8) rdB(Vector#(%(n)d, Bit#(8)) v, Bit#(%(w)d) i);
    Bit#(%(w3)d) sh = {i, 3'b000};
    return truncate(pack(v) >> sh);
endfunction

""" % {"n": nv, "w": w, "nb": nb, "w3": w + 3}
    s = s.replace("interface Module3;", helpers + "interface Module3;", 1)
    k = s.index("interface Module3;")      # seul le module mémoire est réécrit (les files ont des vecteurs de structures)
    head, mem = s[:k], s[k:]
    assert mem.count("update (") + mem.count("update(") >= 1
    s = head + mem.replace("update (", "updB (").replace("update(", "updB(")
    out, pos = "", 0
    pat = re.compile(r"\((x_\d+)\)\[trIdx\(")
    while True:
        m = pat.search(s, pos)
        if not m:
            out += s[pos:]
            break
        out += s[pos:m.start()]
        depth, j = 1, m.end()
        while depth:
            depth += {"(": 1, ")": -1}.get(s[j], 0)
            j += 1
        assert s[j] == "]", s[j - 20:j + 5]
        out += "rdB(%s, trIdx(%s)" % (m.group(1), s[m.end():j])
        pos = j + 1
    s = out

# les deux règles du relais -> méthodes
rules = re.findall(r"rule (process\w+);(.*?)endrule", s, re.S)
assert len(rules) == 2, rules
i4 = s.index("interface Module4;")
s = s[:i4]
methods = ""
for name, body in rules:
    body = body.replace("deq_rqFromProc()", "m1.deq_rqFromProc()")
    body = body.replace("memOp(", "m3.memOp(").replace("enq_rsToProc(", "m2.enq_rsToProc(")
    methods += "    method Action relay%s ();%s    endmethod\n" % (name[len("process"):], body)

s += """
interface GIfc;
    method Action enq_rq (Struct1 x_0);
    method ActionValue#(Struct2) deq_rs ();
    method Action relayLd ();
    method Action relaySt ();
    method Struct1 mmio_arg ();
    method Bool mmio_en ();
    (* always_ready, always_enabled *)
    method Action mmio_ret (Struct2 r);
endinterface

(* synthesize *)
module mkG (GIfc);
    Wire#(Struct2) mmioRet <- mkBypassWire;
    RWire#(Struct1) mmioArg <- mkRWire;
    function ActionValue#(Struct2) mmio(Struct1 x) = actionvalue mmioArg.wset(x); return mmioRet; endactionvalue;
    Module1 m1 <- mkModule1 ();
    Module2 m2 <- mkModule2 ();
    Module3 m3 <- mkModule3 (mmio);
    method enq_rq = m1.enq_rqFromProc;
    method deq_rs = m2.deq_rsToProc;
""" + methods + """    method mmio_arg = fromMaybe(?, mmioArg.wget);
    method mmio_en = isValid(mmioArg.wget);
    method Action mmio_ret (Struct2 r); mmioRet <= r; endmethod
endmodule
"""
open(dst, "w", encoding="utf-8", newline="\n").write(s)
print("%s : mémoire de %d octets" % (dst, nv))
