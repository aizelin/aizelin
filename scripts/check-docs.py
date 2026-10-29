#!/usr/bin/env python3
"""Contrôle de la documentation bilingue (règle de CLAUDE.md, depuis le 2026-10-29).

Pour chaque document suivi par git (`*.md`, hors `deps/` et `CLAUDE.md`) :
  - le document français `X.md` a sa traduction `X.en.md` (pour `docs/tcb.md` : `tcb.en.md`, résumé, et
    `tcb-full.en.md`, traduction complète), et toute version anglaise a son document français ;
  - lien de langue dans les 12 premières lignes : « **Français** · [English](X.en.md) » côté français,
    « [Français](X.md) · **English** » côté anglais ;
  - aucun lien relatif cassé (fichier absent), aucun lien d'un document anglais vers lui-même ;
  - un document anglais qui cite un autre document renvoie à sa version anglaise (`Y.en.md`, pour `tcb.md` :
    `tcb-full.en.md` ou `tcb.en.md`), sauf dans l'en-tête de langue ou quand le texte qui précède le lien dit
    « French » (renvoi voulu à l'original).
Avec `--depuis REV` : de plus, tout document français modifié entre REV et l'arbre de travail doit avoir sa
version anglaise modifiée aussi (pour `tcb.md` : `tcb-full.en.md`).
Usage : scripts/check-docs.py [--depuis REV]      (depuis la racine du dépôt ; code 0 si tout est conforme)
"""
import os
import re
import subprocess
import sys

LINK = re.compile(r"\]\(([^)\s#]+)(#[^)]*)?\)")
HEAD = 12


def git(*a):
    return subprocess.check_output(["git", *a], text=True, encoding="utf-8")


def french_of(en):
    """Document français d'une version anglaise (`X.en.md` → `X.md`, `X-full.en.md` → `X.md`)."""
    fr = en[: -len(".en.md")] + ".md"
    if not os.path.exists(fr) and en.endswith("-full.en.md"):
        fr = en[: -len("-full.en.md")] + ".md"
    return fr


def english_of(fr):
    """Versions anglaises attendues d'un document français ; la première est la traduction complète."""
    base = fr[: -len(".md")]
    return [base + "-full.en.md", base + ".en.md"] if os.path.exists(base + "-full.en.md") else [base + ".en.md"]


def main():
    since = None
    if len(sys.argv) == 3 and sys.argv[1] == "--depuis":
        since = sys.argv[2]
    elif len(sys.argv) != 1:
        sys.exit(__doc__)
    if since and subprocess.run(["git", "rev-parse", "-q", "--verify", since + "^{commit}"], capture_output=True).returncode:
        sys.exit("révision inconnue : %s (clone d'une seule branche ou trop peu profond ?)" % since)
    files = sorted(f for f in git("ls-files", "-co", "--exclude-standard", "*.md").split("\n")
                   if f.endswith(".md") and not f.startswith("deps/") and os.path.exists(f))
    errs = []
    for f in files:
        if f == "CLAUDE.md":
            continue
        lines = open(f, encoding="utf-8").read().split("\n")
        d = os.path.dirname(f)
        head = "\n".join(lines[:HEAD])
        en = f.endswith(".en.md")
        if en:
            fr = french_of(f)
            if not os.path.exists(fr):
                errs.append("%s : pas de document français (%s)" % (f, fr))
            elif "[Français](%s)" % os.path.basename(fr) not in head or "**English" not in head:
                errs.append("%s : en-tête de langue absent (« [Français](%s) · **English** »)" % (f, os.path.basename(fr)))
        else:
            for e in english_of(f):
                if not os.path.exists(e):
                    errs.append("%s : pas de version anglaise (%s)" % (f, e))
                elif "(%s)" % os.path.basename(e) not in head or "**Français**" not in head:
                    errs.append("%s : en-tête de langue absent (« **Français** · [English](%s) »)" % (f, os.path.basename(e)))
        for i, l in enumerate(lines):
            for m in LINK.finditer(l):
                t = m.group(1)
                if t.startswith(("http:", "https:", "mailto:")):
                    continue
                p = os.path.normpath(os.path.join(d, t))
                where = "%s:%d" % (f, i + 1)
                if not os.path.exists(p):
                    errs.append("%s : lien cassé %s" % (where, t))
                    continue
                if not en or i < HEAD:
                    continue
                if p == os.path.normpath(f) and not m.group(2):
                    errs.append("%s : lien du document vers lui-même (%s)" % (where, t))
                elif p.endswith(".md") and not p.endswith(".en.md") and os.path.basename(p) != "CLAUDE.md" \
                        and "French" not in l[max(0, m.start() - 60): m.start()]:
                    alt = [os.path.relpath(e, d).replace(os.sep, "/") for e in english_of(p) if os.path.exists(e)]
                    if alt:
                        errs.append("%s : renvoi au français %s (version anglaise : %s)" % (where, t, " ou ".join(alt)))
    if since:
        changed = set(git("diff", "--name-only", since, "--").split()) | set(git("ls-files", "-o", "--exclude-standard").split())
        for f in sorted(changed):
            if f.endswith(".md") and not f.endswith(".en.md") and f != "CLAUDE.md" and not f.startswith("deps/") \
                    and os.path.exists(f) and english_of(f)[0] not in changed:
                errs.append("%s : modifié depuis %s sans sa version anglaise (%s)" % (f, since, english_of(f)[0]))
    for e in errs:
        print(e)
    print("%d fichiers Markdown contrôlés, %d écart%s" % (len(files), len(errs), "s" if len(errs) > 1 else ""))
    sys.exit(1 if errs else 0)


if __name__ == "__main__":
    main()
