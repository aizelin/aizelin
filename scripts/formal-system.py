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
"""
import os
import re
import sys

PROPS = {"ram": "ram_props.v", "system": "system_props.v", "clint": "clint_props.v", "uart_tx": "uart_props.v"}


def insert_props(s, module, props):
    m = re.search(r"^module %s\b" % re.escape(module), s, re.M)
    assert m, f"module {module} introuvable"
    e = s.index("\nendmodule", m.start())
    return s[:e] + "\n" + props.rstrip("\n") + "\n" + s[e:]


def main():
    args = sys.argv[1:]
    old_ram = "--ancienne-ram" in args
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
        s = insert_props(s, module, props)
    open(dst, "w", encoding="utf-8", newline="\n").write(s)
    print(f"{dst} : propriétés insérées dans {', '.join(PROPS)}" + (" ; RAM d'avant T13" if old_ram else "")
          + (" ; CLINT muté" if clint_mut else "") + (" ; UART muté" if uart_mut else ""))


if __name__ == "__main__":
    main()
