#!/usr/bin/env python3
"""Aizelin Lab, service local : sert lab/ et simule sur le Verilog les programmes écrits dans la page.

Usage : scripts/lab-serve.py [PORT]      (défaut 8780 ; n'écoute que sur 127.0.0.1)
Variables : CLONE, GEN (Verilog, comme scripts/lab-trace.sh) ; OUT (dossier de travail, défaut ~/lab-serve) ;
SPEC (facultatif : binaire spec-check construit par scripts/spec-check.sh ; la trace est alors rejouée contre la
spécification des théorèmes et porte la ligne « # spec » si elle concorde) ; SAIL et SAIL_CONFIG (facultatifs :
sail_riscv_sim et la configuration du cœur de scripts/sail-config.py ; la trace est alors confrontée au modèle
officiel Sail par scripts/sail-lab.py et porte la ligne « # sail » s'il n'y a aucun écart).

GET /api/ping et POST /api/run demandent l'en-tête « X-Aizelin: 1 ».  POST /api/run reçoit {"source", "cycles"} en
JSON : la source est assemblée avec verif/lab/prog/lib.s (putc, puts, putu, puthex) et link.ld, simulée par
scripts/lab-prog.sh (simulateur construit une fois), contrôlée par scripts/lab-trace.py ; la réponse est
{"trace", "log"} ou {"error"}.  Les directives .include et .incbin sont refusées (le service ne lit que lib.s).
L'en-tête X-Aizelin oblige le navigateur à une requête préalable CORS, que le service ne satisfait pas : une autre
page ouverte dans le navigateur ne peut donc pas lancer de simulation.  Les requêtes passent une à une.
"""
import http.server
import json
import os
import re
import shutil
import subprocess
import sys
import threading

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
LAB = os.path.join(ROOT, "lab")
PROG = os.path.join(ROOT, "verif", "lab", "prog")
OUT = os.environ.get("OUT", os.path.expanduser("~/lab-serve"))
SPEC = os.environ.get("SPEC", "")
SAIL, SAIL_CONFIG = os.environ.get("SAIL", ""), os.environ.get("SAIL_CONFIG", "")
LOCK = threading.Lock()
MIN_CYCLES, MAX_CYCLES = 5000, 200000


def simulate(source, cycles):
    if re.search(r"^\s*(\w+:\s*)?\.(include|incbin)\b", source, re.M | re.I):
        raise ValueError(".include et .incbin ne sont pas permis : lib.s est ajouté d'office")
    cycles = max(MIN_CYCLES, min(MAX_CYCLES, int(cycles)))
    with LOCK:
        src = os.path.join(OUT, "src")
        shutil.rmtree(src, ignore_errors=True)
        os.makedirs(src)
        for f in ("lib.s", "link.ld"):
            shutil.copy(os.path.join(PROG, f), src)
        head = ("#@ programme votre programme|programme écrit dans la page, assemblé et simulé sur le Verilog "
                "par scripts/lab-serve.py.\n#@ cycles %d\n" % cycles)
        # l'en-tête vient après la source, pour que les numéros de ligne de l'assembleur soient ceux de la page
        with open(os.path.join(src, "votre.s"), "w", encoding="utf-8") as f:
            f.write(source.replace("\r", "") + "\n" + head + '    .text\n    .include "lib.s"\n')
        env = dict(os.environ, PROGDIR=src, TRACEDIR=os.path.join(OUT, "traces"), OUT=os.path.join(OUT, "build"),
                   PROGS="votre")
        p = subprocess.run(["bash", os.path.join(ROOT, "scripts", "lab-prog.sh")], env=env, capture_output=True,
                           text=True, timeout=900)
        log = p.stdout + p.stderr
        if p.returncode != 0:
            raise RuntimeError(log)
        path = os.path.join(OUT, "traces", "prog-votre.trace")
        lines = open(path, encoding="utf-8").read().split("\n")
        if SPEC:
            s = subprocess.run([SPEC, path], env=dict(os.environ, SPEC_STAMP="1"), capture_output=True, text=True,
                               timeout=900)
            log += "\n" + "\n".join(l for l in s.stdout.splitlines() if not l.startswith("STAMP "))
            stamp = [l[6:] for l in s.stdout.splitlines() if l.startswith("STAMP ")]
            if stamp:
                lines = [lines[0], "# spec " + stamp[0]] + [l for l in lines[1:] if not l.startswith("# spec ")]
        if SAIL and SAIL_CONFIG:
            # confrontation au modèle officiel Sail sur le même ELF (scripts/sail-lab.py)
            s = subprocess.run([sys.executable, os.path.join(ROOT, "scripts", "sail-lab.py"), path,
                                os.path.join(OUT, "build", "votre", "prog.elf"), SAIL, SAIL_CONFIG],
                               env=dict(os.environ, SAIL_STAMP="1"), capture_output=True, text=True, timeout=900)
            log += "\n" + "\n".join(l for l in (s.stdout + s.stderr).splitlines() if not l.startswith("STAMP "))
            stamp = [l[6:] for l in s.stdout.splitlines() if l.startswith("STAMP ")]
            if stamp:
                lines = [lines[0], "# sail " + stamp[0]] + [l for l in lines[1:] if not l.startswith("# sail ")]
            elif s.stdout.startswith("première divergence"):
                # écart avec le modèle officiel : affiché en tête de la page (écarts connus : docs/spec-sail.md §4)
                lines = [lines[0], "# note Le modèle officiel Sail s'écarte de cette exécution : " +
                         s.stdout.splitlines()[0] + " (écarts connus du cœur à l'ISA : docs/spec-sail.md §4)."] + lines[1:]
        return "\n".join(lines), log


class Handler(http.server.SimpleHTTPRequestHandler):
    def __init__(self, *a, **k):
        super().__init__(*a, directory=LAB, **k)

    def reply(self, code, obj):
        body = json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", "application/json; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        if self.path in ("/", "/index.html"):
            # la page servie ici sait que le service existe (sinon elle ne le sonde pas : pas d'erreur 404 ailleurs)
            page = open(os.path.join(LAB, "index.html"), encoding="utf-8").read()
            page = page.replace("</head>", "<script>window.AIZELIN_SERVE = true;</script>\n</head>", 1).encode("utf-8")
            self.send_response(200)
            self.send_header("Content-Type", "text/html; charset=utf-8")
            self.send_header("Content-Length", str(len(page)))
            self.end_headers()
            return self.wfile.write(page)
        if self.path.startswith("/api/"):
            if self.headers.get("X-Aizelin") != "1":
                return self.reply(403, {"error": "en-tête X-Aizelin absent"})
            if self.path == "/api/ping":
                return self.reply(200, {"ok": True, "spec": bool(SPEC), "sail": bool(SAIL and SAIL_CONFIG), "max_cycles": MAX_CYCLES})
            return self.reply(404, {"error": "inconnu"})
        return super().do_GET()

    def do_POST(self):
        if self.path != "/api/run" or self.headers.get("X-Aizelin") != "1":
            return self.reply(403, {"error": "requête refusée"})
        try:
            n = int(self.headers.get("Content-Length", "0"))
            req = json.loads(self.rfile.read(min(n, 200000)).decode("utf-8"))
            trace, log = simulate(str(req.get("source", "")), req.get("cycles", 20000))
            self.reply(200, {"trace": trace, "log": log})
        except (ValueError, RuntimeError, subprocess.TimeoutExpired) as e:
            self.reply(400, {"error": str(e)})


if __name__ == "__main__":
    port = int(sys.argv[1]) if len(sys.argv) > 1 else 8780
    os.makedirs(OUT, exist_ok=True)
    print("Aizelin Lab : http://localhost:%d (spécification : %s)" % (port, SPEC or "non"), flush=True)
    http.server.ThreadingHTTPServer(("127.0.0.1", port), Handler).serve_forever()
