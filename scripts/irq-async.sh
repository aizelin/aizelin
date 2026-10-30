#!/bin/bash
# Interruptions du timer à une position asynchrone, contre la spécification (écart T3).  Le programme
# verif/irq-async/async.s ouvre les interruptions et tourne dans une boucle qui contient chaque classe d'instructions ;
# le banc du Lab (verif/lab/tb_lab.v) règle le comparateur du CLINT à N (+mtimecmp) : le fil du timer se lève au cycle N
# et l'interruption tombe sur l'instruction qui arrive alors au retrait.  N parcourt chaque cycle de deux tours de boucle
# (par défaut du deuxième au quatrième passage sur « boucle », relevés sur une exécution sans interruption) ; chaque
# exécution est contrôlée par scripts/lab-trace.py puis rejouée contre la spécification extraite de Coq
# (verif/spec/spec_check.ml), qui doit concorder avec exactement une interruption.  Bilan : instructions de la boucle
# remplacées par l'interruption, par classe, genre de leur retrait, et délai entre le fil et le retrait remplacé.
# Ce que la campagne apporte : depuis isa-conf (mip.MSIP en lecture seule), les programmes de gen.py ne prennent plus
# d'interruption sous la spécification, et GEN_TIMER écrit dans le comparateur, hors de la plateforme de la
# spécification ; ici le programme ne touche pas au CLINT.  Sail ne s'y prête pas (son CLINT a mtimecmp = 0 au reset).
# Variables : CLONE (system.v, défaut ~/risc-v), GEN (Verilog, défaut $CLONE/hw/rtl/generated-iaddr12), SPEC (pilote
# spec-check construit par scripts/spec-check.sh, obligatoire), OUT (défaut ~/irq-async), FROM, TO, STEP (instants N, en
# cycles depuis le reset ; STEP défaut 1), CYCLES (défaut 7000), JOBS (défaut 2), KEEP (non vide : garder toutes les
# traces ; sinon seulement celles en écart).  Code 0 si toutes les exécutions concordent, avec une interruption chacune.
# Mesure du 2026-10-30 (Verilog de main à 551e388, N de 4256 à 4463) : 208 exécutions sur 208 concordent, une
# interruption chacune, avec le spec-check de main comme avec celui d'isa-conf ; 27 des 34 instructions de la boucle
# remplacées, de toutes les classes sauf les chargements et les rangements, jamais remplacés (genre du retrait : N ou
# Z) : le matériel les laisse finir et prend l'interruption à l'instruction « Nm » suivante, 3 à 33 cycles après N,
# ce que la spécification permet (PrivPlatform.sat_step_irq) ; 146 s.
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
: "${SPEC:?SPEC (spec-check construit par scripts/spec-check.sh) requis}"
OUT=${OUT:-$HOME/irq-async}; CYCLES=${CYCLES:-7000}; STEP=${STEP:-1}
export JOBS=${JOBS:-2}
unset NOTE   # variable de scripts/lab-trace.sh : jamais héritée de l'appelant
src=$root/verif/irq-async/async.s; P=$root/verif/lab/prog
rm -rf "$OUT"; mkdir -p "$OUT/img" "$OUT/runs"
echo "==> assemblage de $src"
riscv64-unknown-elf-gcc -march=rv32im_zicsr -mabi=ilp32 -nostdlib -nostartfiles -T "$P/link.ld" "$src" -o "$OUT/img/prog.elf"
riscv64-unknown-elf-objcopy -O binary "$OUT/img/prog.elf" "$OUT/img/prog.bin"
riscv64-unknown-elf-nm -n "$OUT/img/prog.elf" > "$OUT/img/prog.nm"
python3 "$root/scripts/lab-prog.py" "$src" "$OUT/img/prog.bin" "$OUT/img/prog.nm" "$OUT/img"
# sim <trace> [options du banc] : simulation (simulateur construit une fois) et contrôle de la trace
sim() {
  local t=$1; shift
  LAB_HEAD="$OUT/img/head.txt" IMG="$OUT/img" OUT="$OUT/sim" REUSE=1 CYCLES=$CYCLES PIPEFROM=0 PIPELEN=0 \
    SIMARGS="$*" TRACE="$t" bash "$root/scripts/lab-trace.sh" > "$t.log" 2>&1
}
echo "==> exécution sans interruption : instants des passages sur « boucle »"
sim "$OUT/sans.trace" || { tail -5 "$OUT/sans.trace.log"; exit 1; }
read -r F0 T0 < <(python3 - "$OUT/sans.trace" <<'PY'
import sys
lab, cyc = {}, []
for ln in open(sys.argv[1], encoding="utf-8"):
    if ln.startswith("# label "):
        f = ln.split()
        lab[f[3]] = int(f[2], 16)
    elif ln.startswith("R ") and int(ln.split()[3], 16) == lab["boucle"]:
        cyc.append(int(ln.split()[1]))
print(cyc[1], cyc[3])
PY
)
FROM=${FROM:-$F0}; TO=${TO:-$T0}
echo "    N de $FROM à $TO (pas $STEP) : $(( (TO - FROM + STEP - 1) / STEP )) exécutions de $CYCLES cycles"
: > "$OUT/resultats.txt"
for ((N = FROM; N < TO; N += STEP)); do
  d=$OUT/runs/$N; mkdir -p "$d"
  if ! sim "$d/trace" "+mtimecmp=$(printf %x "$N")"; then
    echo "N=$N : trace incohérente avec l'image"; tail -3 "$d/trace.log"; echo "$N trace - - - - -" >> "$OUT/resultats.txt"; continue
  fi
  if "$SPEC" "$d/trace" > "$d/spec.log" 2>/dev/null; then v=ok; else v=ECART; fi
  nirq=$(grep -o "interruptions : [0-9]*" "$d/spec.log" | head -1 | grep -o "[0-9]*$" || echo "?")
  # instruction remplacée : le retrait qui précède le premier retrait à l'entrée du gestionnaire
  pt=$(python3 - "$d/trace" <<'PY'
import sys
lab, prev, out = {}, None, "- - - -"
for ln in open(sys.argv[1], encoding="utf-8"):
    if ln.startswith("# label "):
        f = ln.split()
        lab[f[3]] = int(f[2], 16)
    elif ln.startswith("R "):
        f = ln.split()
        if int(f[3], 16) == lab["gestion"]:
            if prev:
                out = "%s %s %s %s" % (prev[3], prev[4], prev[2], prev[1])
            break
        prev = f
print(out)
PY
)
  echo "$N $v $nirq $pt" >> "$OUT/resultats.txt"
  if [ "$v" != ok ] || [ "$nirq" != 1 ]; then echo "N=$N : $v, $nirq interruption(s)"; grep "ÉCART" "$d/spec.log" | head -2
  elif [ -z "${KEEP:-}" ]; then rm -f "$d/trace"; fi
done
# bilan : classes des instructions remplacées, parmi celles que la boucle retire pendant les tours balayés
python3 - "$OUT/sans.trace" "$OUT/resultats.txt" "$FROM" "$TO" <<'PY'
import collections
import sys
sans, res, lo, hi = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
words, body = {}, set()
for ln in open(sans, encoding="utf-8"):
    f = ln.split()
    if ln.startswith("I "):
        words[int(f[1], 16)] = int(f[2], 16)
    elif ln.startswith("R ") and lo <= int(f[1]) < hi:
        body.add(int(f[3], 16))


def classe(w):
    op, f3, f7 = w & 0x7F, (w >> 12) & 7, w >> 25
    if op == 0x33 and f7 == 1:
        return "mul" if f3 < 4 else "div"
    return {0x03: "chargement", 0x23: "rangement", 0x63: "branchement", 0x6F: "saut", 0x67: "saut",
            0x33: "registres", 0x13: "registres", 0x37: "lui/auipc", 0x17: "lui/auipc", 0x73: "CSR"}.get(op, "autre")


rows = [l.split() for l in open(res, encoding="utf-8")]
ok = [r for r in rows if r[1] == "ok" and r[2] == "1"]
hit = collections.Counter(int(r[3], 16) for r in ok if r[3] != "-")
kinds = collections.Counter(r[5] for r in ok if r[3] != "-")
delay = [int(r[6]) - int(r[0]) for r in ok if r[3] != "-"]
print("exécutions : %d ; concordent avec la spécification, une interruption chacune : %d" % (len(rows), len(ok)))
print("instructions de la boucle remplacées par l'interruption : %d sur %d" % (len(set(hit) & body), len(body)))
per = collections.defaultdict(lambda: [0, 0])
for pc in body:
    per[classe(words.get(pc, 0))][1] += 1
    if pc in hit:
        per[classe(words.get(pc, 0))][0] += 1
print("par classe (remplacées / retirées dans la boucle) : " +
      ", ".join("%s %d/%d" % (c, a, b) for c, (a, b) in sorted(per.items())))
print("genre du retrait remplacé : " + ", ".join("%s %d" % kv for kv in sorted(kinds.items())))
if delay:
    print("délai entre N et le retrait remplacé : %d à %d cycles" % (min(delay), max(delay)))
jamais = sorted(pc for pc in body if pc not in hit)
if jamais:
    print("jamais remplacées : " + ", ".join("%x (%s)" % (pc, classe(words.get(pc, 0))) for pc in jamais))
sys.exit(0 if len(ok) == len(rows) else 1)
PY
