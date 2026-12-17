#!/usr/bin/env python3
"""Lint des scripts shell d'Aizelin : repère ce qui fait mentir un code de sortie ou casse hors d'une machine.

Règles (identifiant : sens) :
  pipe     un tube `a | b` dans un script sans `set -o pipefail` (le code de sortie est celui du dernier maillon)
  crlf     fin de ligne CRLF (bash lit « \r » dans les noms et les mots)
  ulimit-v `ulimit -v` (abort sous limite virtuelle : vidages WSL, voir docs/scripts-robustes.md)
  hardpath chemin en dur /home/<nom> ou D:/aizelin
  sigpipe  `| grep -q` ou `| head` dans un script avec pipefail (le producteur meurt par SIGPIPE, le tube rend 141)
  pgrep    `pgrep` sur « rocq c » sans « rocqworker » (rocqworker --kind=compile échappe au motif)

Exceptions : scripts/lint-scripts.allow, une par ligne « chemin-ou-glob:règle  # motif » (le motif est obligatoire).
Usage : python3 scripts/lint-scripts.py [--compte] [fichier...]   (défaut : tous les *.sh suivis par git)
Code de sortie 1 s'il reste une trouvaille non excusée.
"""
import fnmatch, os, re, subprocess, sys

BS = chr(92)
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PIPEFAIL = re.compile(r'^\s*set\s+(-[A-Za-z]*\s+)*-[A-Za-z]*o\s+pipefail|^\s*set\s+-[A-Za-z]*o\s*pipefail', re.M)
HEREDOC = re.compile(r'<<-?\s*([\'"]?)([A-Za-z_][\w]*)\1')


def logical_lines(text):
    """(numéro, ligne logique sans commentaires ni corps de here-document ni littéraux), continuations jointes."""
    out, buf, start, hd = [], '', 0, None
    for n, raw in enumerate(text.split('\n'), 1):
        line = raw.rstrip('\r')
        if hd is not None:
            if line.strip() == hd:
                hd = None
            continue
        if not buf:
            start = n
        buf += line
        if line.endswith(BS):
            buf = buf[:-1] + ' '
            continue
        m = HEREDOC.search(buf)
        if m:
            hd = m.group(2)
        out.append((start, buf))
        buf = ''
    if buf:
        out.append((start, buf))
    res = []
    for n, l in out:
        res.append((n, strip_code(l)))
    return res


def strip_code(l):
    """Retire commentaires, chaînes entre apostrophes/guillemets, ${...}, $(( )), puis reste du code nu."""
    o, i, q = [], 0, None
    while i < len(l):
        c = l[i]
        if q:
            if c == BS and q == '"':
                i += 2; continue
            if c == q:
                q = None
            i += 1; continue
        if c in '\'"':
            q = c; o.append(' '); i += 1; continue
        if c == BS:
            i += 2; continue
        if c == '#' and (i == 0 or l[i - 1] in ' \t;(|&'):
            break
        o.append(c); i += 1
    s = ''.join(o)
    return s


def has_pipe(code):
    s = code.replace('||', '  ').replace('|&', ' | ')
    if re.match(r'^\s*[^\s()|]+(\|[^\s()|]*)+\)', s):      # motif de case : a|b)
        return False
    if re.match(r'^\s*\(?\s*[^\s()|]*\|[^\s()|]*\)', s):
        return False
    s = re.sub(r'\[\[.*?\]\]', ' ', s)
    return '|' in s


def load_allow():
    allow = []
    p = os.path.join(ROOT, 'scripts', 'lint-scripts.allow')
    if not os.path.exists(p):
        return allow
    for n, l in enumerate(open(p, encoding='utf-8'), 1):
        l = l.rstrip('\n')
        if not l.strip() or l.lstrip().startswith('#'):
            continue
        spec, _, why = l.partition('#')
        if not why.strip():
            print(f'lint-scripts.allow:{n}: exception sans motif', file=sys.stderr); sys.exit(2)
        g, _, rule = spec.strip().rpartition(':')
        allow.append((g.strip(), rule.strip()))
    return allow


def lint(path, text):
    f = []
    if '\r\n' in text:
        f.append((1, 'crlf', 'fins de ligne CRLF'))
    lines = logical_lines(text)
    code = '\n'.join(l for _, l in lines)
    if not PIPEFAIL.search(code):
        for n, l in lines:
            if has_pipe(l):
                f.append((n, 'pipe', 'tube sans set -o pipefail')); break
    if PIPEFAIL.search(code):
        for n, l in lines:
            if has_pipe(l) and (re.search(r'\|\s*grep\s+-\w*q\w*\b', l)                                or (re.search(r'\|\s*head\b', l) and 'exit' not in l and 'die' not in l and '|| true' not in l)):
                f.append((n, 'sigpipe', 'tube vers grep -q / head sous pipefail (SIGPIPE, code 141)'))
    for n, raw in enumerate(text.split('\n'), 1):
        r = raw.rstrip('\r')
        if r.lstrip().startswith('#'):
            continue
        if re.search(r'\bulimit\s+(-\w*\s+)*-[A-Za-z]*v\b', r):
            f.append((n, 'ulimit-v', r.strip()[:70]))
        if re.search(r'/home/[A-Za-z_][\w.-]*|D:/aizelin|D:\\aizelin', r) and 'HOME' not in r.split('/home/')[0][-6:]:
            f.append((n, 'hardpath', r.strip()[:70]))
        if re.search(r'\bpgrep\b', r) and re.search(r'rocq c\b', r) and 'rocqworker' not in r:
            f.append((n, 'pgrep', r.strip()[:70]))
    return f


def main():
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    args = sys.argv[1:]
    compte = '--compte' in args
    files = [a for a in args if not a.startswith('--')]
    if not files:
        out = subprocess.run(['git', '-C', ROOT, 'ls-files', '*.sh'], capture_output=True, text=True, check=True).stdout
        files = [os.path.join(ROOT, p) for p in out.split()]
    allow = load_allow()
    tot, excl, used = {}, 0, set()
    bad = []
    for p in files:
        rel = os.path.relpath(p, ROOT).replace(BS, '/')
        text = open(p, encoding='utf-8', errors='replace', newline='').read()
        for n, rule, msg in lint(p, text):
            hit = [a for a in allow if a[1] == rule and fnmatch.fnmatch(rel, a[0])]
            if hit:
                excl += 1; used.update(hit); continue
            tot[rule] = tot.get(rule, 0) + 1
            bad.append((rel, n, rule, msg))
    for rel, n, rule, msg in bad:
        if not compte:
            print(f'{rel}:{n}: {rule}: {msg}')
    nfiles = len({b[0] for b in bad})
    print(f'lint-scripts : {len(bad)} trouvaille(s) dans {nfiles} fichier(s) {dict(sorted(tot.items()))} ; {excl} excusée(s) par lint-scripts.allow')
    for a in allow:
        if a not in used:
            print(f'avertissement : exception inutilisée {a[0]}:{a[1]}', file=sys.stderr)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()
