#!/usr/bin/env python3
"""Aizelin Lab : exporte la page en un seul fichier HTML, qui s'ouvre sans serveur ni installation (double clic,
file://) et se partage tel quel : feuille de style et scripts en ligne, traces intégrées (LAB_TRACES, que lab.js lit
à la place de fetch) et simulateur WebAssembly intégré (LAB_SIM : sim.js, sim.wasm en base64 et lib.s, pour simuler
dans la page un programme qu'on y écrit).  Seules les polices viennent d'Internet (Google Fonts, avec repli).

Usage : scripts/lab-export.py SORTIE.html [TRACE...]
  TRACE : chemins relatifs à lab/ (par exemple traces/demo.trace) ; défaut : toutes les traces de lab/traces.
  La visite guidée demande traces/demo.trace.  Sans lab/sim (scripts/lab-wasm.sh), la page n'a pas le simulateur.
"""
import base64
import json
import os
import re
import sys

LAB = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lab"))


def read(name, mode="r"):
    with open(os.path.join(LAB, name), mode, **({} if "b" in mode else {"encoding": "utf-8"})) as f:
        return f.read()


def js_value(v):
    # littéral JavaScript sûr dans un élément <script> : JSON, « </ » échappé
    return json.dumps(v, ensure_ascii=False).replace("</", "<\\/")


def main():
    if len(sys.argv) < 2:
        sys.exit(__doc__)
    out, names = sys.argv[1], sys.argv[2:]
    if not names:
        names = ["traces/" + t for t in sorted(os.listdir(os.path.join(LAB, "traces"))) if t.endswith(".trace")]
    traces = {n: read(n) for n in names}
    data = "window.LAB_TRACES = %s;\n" % js_value(traces)
    if os.path.exists(os.path.join(LAB, "sim", "sim.wasm")):
        data += "window.LAB_SIM = %s;\n" % js_value({"js": read("sim/sim.js"), "lib": read("sim/lib.s"),
                                                     "wasm": base64.b64encode(read("sim/sim.wasm", "rb")).decode()})
    html = read("index.html")
    link = '<link rel="stylesheet" href="lab.css">'
    assert html.count(link) == 1
    html = html.replace(link, "<style>\n" + read("lab.css") + "\n</style>")
    scripts = re.findall(r'<script src="([^"]+)"></script>', html)
    assert scripts and scripts[0] == "i18n.js", scripts
    for i, s in enumerate(scripts):
        src = read(s)
        assert "</script" not in src.lower(), s
        inline = "<script>\n" + src + "\n</script>"
        if i == 0:   # les données avant tout script
            inline = "<!-- page exportée par scripts/lab-export.py : %s -->\n<script>\n%s</script>\n%s" % (
                ", ".join(names), data, inline)
        html = html.replace('<script src="%s"></script>' % s, inline, 1)
    with open(out, "w", encoding="utf-8", newline="\n") as f:
        f.write(html)
    print("%s : %d trace%s%s, %s octets" % (out, len(traces), "s" if len(traces) > 1 else "",
                                            ", simulateur intégré" if "LAB_SIM" in data else ", sans simulateur",
                                            format(len(html.encode("utf-8")), ",").replace(",", " ")))


if __name__ == "__main__":
    main()
