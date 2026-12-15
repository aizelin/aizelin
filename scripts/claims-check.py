#!/usr/bin/env python3
"""claims-check : vérifie que chaque chiffre de bilan de docs/claims.toml
correspond à une commande rejouable (liste blanche : grep, wc, git, python -c).
Jamais de rebuild Rocq. Code de sortie 1 si un écart ; 0 sinon (SKIP = ressource absente).
Variable CLAIMS_KB : fichier kernel-build.summary d'un clone neuf construit.
Délègue à doc-claims (outil autonome, $OUTILS/doc-claims/doc_claims.py, OUTILS défaut ../outils à côté du
dépôt) s'il est présent ; sinon, ou avec OUTILS=interne, contrôle interne ci-dessous (même verdict)."""
import os, re, shlex, subprocess, sys, shutil
try:
    import tomllib
except ImportError:
    sys.exit("python >= 3.11 requis")

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
WHITE = {"grep", "wc", "git", "python", "python3", "tr", "sort", "uniq", "head", "tail", "cut"}
KB = os.environ.get("CLAIMS_KB", os.path.expanduser("~/irq-neuf-r-out/kb/kernel-build.summary"))

def check_cmd(cmd):
    QRE = r'''\'[^\']*\'|"(?:\\.|[^"\\])*"'''.replace("\\'", "'")
    nq = re.sub(QRE, "", cmd.replace("{kb}", ""))
    if re.search(r"[;&><`]|\$\(", nq):
        return "métacaractère interdit"
    lx = shlex.shlex(cmd, posix=True, punctuation_chars="|")
    lx.whitespace_split = True
    segs, cur = [], []
    for t in lx:
        if t == "|":
            segs.append(cur); cur = []
        else:
            cur.append(t)
    segs.append(cur)
    for w in segs:
        if not w or w[0] not in WHITE:
            return "commande hors liste blanche : " + (w[0] if w else "")
        if w[0] in ("python", "python3") and (len(w) < 3 or w[1] != "-c"):
            return "python : seulement -c"
        if w[0] == "git" and (len(w) < 2 or w[1] not in ("ls-files", "log", "rev-list", "grep", "show", "cat-file")):
            return "git : sous-commande interdite"
    return None

def run(cmd):
    cmd = cmd.replace("{kb}", KB.replace("\\", "/"))
    bash = shutil.which("bash")
    p = subprocess.run([bash, "-c", cmd], cwd=ROOT, capture_output=True, text=True, timeout=120)
    return p.returncode, p.stdout.strip(), p.stderr.strip()

def outil():
    o = os.environ.get("OUTILS", os.path.join(os.path.dirname(ROOT), "outils"))
    f = os.path.join(o, "doc-claims", "doc_claims.py")
    return None if o == "interne" or not os.path.isfile(f) else f

def main():
    sys.stdout.reconfigure(encoding="utf-8")
    f = outil()
    if f:
        print("(doc-claims : " + f + ")", flush=True)
        env = dict(os.environ, CLAIMS_KB=KB)
        return subprocess.run([sys.executable, "-I", f, os.path.join(ROOT, "docs", "claims.toml"), "--root", ROOT],
                              env=env).returncode
    with open(os.path.join(ROOT, "docs", "claims.toml"), "rb") as f:
        claims = tomllib.load(f)["claim"]
    rows, bad = [], 0
    for c in claims:
        if "{kb}" in c["cmd"] and not os.path.exists(KB):
            rows.append((c["id"], c["expected"], "-", "SKIP")); continue
        err = check_cmd(c["cmd"])
        if err:
            rows.append((c["id"], c["expected"], err, "REFUS")); bad += 1; continue
        rc, out, _ = run(c["cmd"])
        m = re.search(r"-?\d+(?:\.\d+)?", out.replace(" ", ""))
        if rc != 0 and not m or not m:
            rows.append((c["id"], c["expected"], "(rien)", "ERREUR")); bad += 1; continue
        got = float(m.group())
        tol = c.get("tol", 0)
        ok = abs(got - c["expected"]) <= tol
        rows.append((c["id"], c["expected"], int(got) if got == int(got) else got, "OK" if ok else "ECART"))
        bad += not ok
    w = max(len(r[0]) for r in rows)
    print(f"{'id':<{w}}  attendu  obtenu  état")
    for r in rows:
        print(f"{r[0]:<{w}}  {str(r[1]):>7}  {str(r[2]):>6}  {r[3]}")
    print(f"{len(rows)} affirmations, {bad} écart(s)")
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main())
