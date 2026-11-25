#!/usr/bin/env python3
"""Contrôle du bedrock2 (BED) utilisé par les preuves proofs/sail.

Usage : sail-bed-check.py BED [--ecrire]
  - parcourt les « Require » de proofs/sail/*.v, suit en fermeture transitive les modules de BED
    (coqutil, riscv, Kami, processor) et hache leurs sources .v (chemin relatif + contenu) ;
  - imprime le commit de BED, le nombre de fichiers et l'empreinte ;
  - les compare à env/bed-attendu.txt (lignes « commit ... », « fichiers ... », « sha256 ... ») : code 1 si l'un diffère
    (une copie de bedrock2 patchée autrement, ou plus ancienne, est refusée) ;
  - --ecrire : écrit env/bed-attendu.txt avec les valeurs mesurées (à faire exprès, une fois, puis relire le diff).
Le commit seul ne suffit pas (le BED porte des fichiers engendrés ou patchés par scripts/mk-priv-bridge.sh) : l'empreinte porte sur les sources.
"""
import hashlib, os, re, subprocess, sys
from pathlib import Path

root = Path(__file__).resolve().parent.parent
bed = Path(sys.argv[1]).resolve()
ecrire = "--ecrire" in sys.argv
MAP = {"coqutil": "deps/coqutil/src/coqutil", "riscv": "deps/riscv-coq/src/riscv",
       "Kami": "deps/kami/Kami", "processor": "processor/src/processor"}

def modules_de(texte):
    texte = re.sub(r"\(\*.*?\*\)", " ", texte, flags=re.S)
    out = []
    for m in re.finditer(r"(?:From\s+(\S+)\s+)?\bRequire\b(.*?)\.(?=\s|$)", texte, flags=re.S):
        pre, corps = m.group(1), m.group(2)
        for t in corps.split():
            if t in ("Import", "Export"):
                continue
            out.append((pre + "." + t) if pre else t)
    return out

def fichiers_de(mod):
    """Fichiers de BED désignés par le module ; chemin partiel accepté comme Rocq (suffixe, tous les candidats)."""
    tete, _, reste = mod.partition(".")
    if tete not in MAP or not reste:
        return []
    rel = reste.replace(".", "/") + ".v"
    p = bed / MAP[tete] / rel
    if p.is_file():
        return [p]
    return sorted(q for q in (bed / MAP[tete]).rglob("*.v") if q.as_posix().endswith("/" + rel))

vus, pile = {}, []
for f in sorted((root / "proofs/sail").glob("*.v")):
    pile += modules_de(f.read_text(encoding="utf-8", errors="replace"))
while pile:
    mod = pile.pop()
    if mod in vus:
        continue
    ps = fichiers_de(mod)
    vus[mod] = ps
    for p in ps:
        pile += modules_de(p.read_text(encoding="utf-8", errors="replace"))
manquants = sorted(m for m, ps in vus.items() if not ps and m.split(".")[0] in MAP)
if manquants:
    print("ERREUR : modules de BED introuvables :", " ".join(manquants[:10]), file=sys.stderr)
    sys.exit(1)
h = hashlib.sha256()
fichiers = sorted({(p.relative_to(bed).as_posix(), p) for ps in vus.values() for p in ps})
for rel, p in fichiers:
    h.update(rel.encode() + b"\0" + hashlib.sha256(p.read_bytes()).digest())
try:
    commit = subprocess.run(["git", "-C", str(bed), "rev-parse", "HEAD"], capture_output=True, text=True, check=True).stdout.strip()
except Exception:
    commit = "inconnu"
mesure = {"commit": commit, "fichiers": str(len(fichiers)), "sha256": h.hexdigest()}
for k, v in mesure.items():
    print(f"BED {k} {v}")
att = root / "env/bed-attendu.txt"
if ecrire:
    att.write_text("".join(f"{k} {v}\n" for k, v in mesure.items()), encoding="utf-8")
    print("écrit", att)
    sys.exit(0)
attendu = dict(l.split(None, 1) for l in att.read_text(encoding="utf-8").splitlines() if l.strip() and not l.startswith("#"))
attendu = {k: v.strip() for k, v in attendu.items()}
mal = [k for k in mesure if attendu.get(k) != mesure[k]]
if mal:
    print("ERREUR : BED différent de env/bed-attendu.txt sur :", " ".join(mal), file=sys.stderr)
    for k in mal:
        print(f"  {k} : attendu {attendu.get(k)} ; mesuré {mesure[k]}", file=sys.stderr)
    sys.exit(1)
print("OK : BED conforme à env/bed-attendu.txt")
