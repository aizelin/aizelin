#!/bin/bash
# Interruptions du timer à une position asynchrone, contre la spécification (écart T3).  Le programme
# verif/irq-async/async.s ouvre les interruptions et tourne dans une boucle qui contient chaque classe d'instructions ;
# le banc du Lab (verif/lab/tb_lab.v) règle le comparateur du CLINT à N (+mtimecmp) : le fil du timer se lève au cycle N
# et l'interruption tombe sur l'instruction qui arrive alors au retrait.  N parcourt chaque cycle de deux tours de boucle
# (par défaut du deuxième au quatrième passage sur « boucle », relevés sur une exécution sans interruption) ; chaque
# exécution est contrôlée par scripts/lab-trace.py puis rejouée contre la spécification extraite de Coq
# (verif/spec/spec_check.ml), qui doit concorder avec exactement une interruption.  Bilan : instructions de la boucle
# remplacées par l'interruption, par classe, genre de leur retrait, et délai entre le fil et le retrait remplacé.
# PROG=async-trap (verif/irq-async/async-trap.s) : la boucle prend aussi des traps (ecall, ebreak) ; le fil peut se lever
# pendant leur gestionnaire (MIE = 0 : interruption prise dès mret) ou quand ecall ou ebreak arrive au retrait (la
# spécification admet l'interruption comme le trap).  L'entrée du gestionnaire qui est l'interruption se reconnaît à la
# valeur de mcause qu'il lit (bit 31).  PROG=async-u (verif/irq-async/async-u.s) : la boucle tourne en mode U sous la PMP,
# avec un chargement et un rangement refusés (fautes 5 et 7) et un ecall par tour.
# Ce que la campagne apporte : depuis isa-conf (mip.MSIP en lecture seule), les programmes de gen.py ne prennent plus
# d'interruption sous la spécification, et GEN_TIMER écrit dans le comparateur, hors de la plateforme de la
# spécification ; ici le programme ne touche pas au CLINT.  Sail ne s'y prête pas (son CLINT a mtimecmp = 0 au reset).
# Variables : CLONE (system.v, défaut ~/risc-v), GEN (Verilog, défaut $CLONE/hw/rtl/generated-iaddr12), SPEC (pilote
# spec-check construit par scripts/spec-check.sh, obligatoire), PROG (défaut async), OUT (défaut ~/irq-async), FROM, TO,
# STEP (instants N, en cycles depuis le reset ; STEP défaut 1), CYCLES (défaut : ligne « #@ cycles » de la source),
# JOBS (défaut 2), KEEP (non vide : garder toutes les traces ; sinon seulement celles en écart).  Code 0 si toutes les
# exécutions concordent, avec une interruption chacune.
# Mesure du 2026-10-30 (Verilog de main à 551e388, N de 4256 à 4463) : 208 exécutions sur 208 concordent, une
# interruption chacune, avec le spec-check de main comme avec celui d'isa-conf ; 27 des 34 instructions de la boucle
# remplacées, de toutes les classes sauf les chargements et les rangements, jamais remplacés (genre du retrait : N ou
# Z) : le matériel les laisse finir et prend l'interruption à l'instruction « Nm » suivante, 3 à 33 cycles après N,
# ce que la spécification permet (PrivPlatform.sat_step_irq) ; 146 s.  PROG=async-trap (N de 4317 à 4646) : 330 sur 330,
# avec les deux spec-check ; 20 fois l'interruption remplace ecall ou ebreak, 250 fois le fil se lève pendant le
# gestionnaire du trap et l'interruption se prend dès son mret ; chargements et rangements jamais remplacés ; 667 s.
# Le premier passage avait signalé les 20 premiers cas comme des écarts : verif/spec/spec_check.ml ne gardait
# l'interruption du timer que si aucune autre issue ne s'accordait ; il la choisit désormais quand la lecture de mcause
# par le gestionnaire la désigne.  Refait sur le Verilog d'isa-conf (clone neuf ~/risc-v-fresh14, spec-check compilé contre
# son extraction) : les deux campagnes identiques, exécution par exécution (162 s et 624 s).  PROG=async-u, sur ce Verilog
# (N de 4433 à 4848) : 416 sur 416, interruptions reçues en mode U ; ni les chargements et rangements permis, ni ceux que
# la PMP refuse ne sont remplacés (la faute est prise d'abord, l'interruption dès le mret de son gestionnaire : 384
# fois) ; 6 fois l'interruption remplace l'ecall du mode U ; 803 s.
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
: "${SPEC:?SPEC (spec-check construit par scripts/spec-check.sh) requis}"
PROG=${PROG:-async}; src=$root/verif/irq-async/$PROG.s; P=$root/verif/lab/prog
[ -f "$src" ] || { echo "programme introuvable : $src" >&2; exit 1; }
OUT=${OUT:-$HOME/irq-async}; STEP=${STEP:-1}
CYCLES=${CYCLES:-$(sed -n 's/^#@ cycles //p' "$src")}; CYCLES=${CYCLES:-7000}
export JOBS=${JOBS:-2}
unset NOTE   # variable de scripts/lab-trace.sh : jamais héritée de l'appelant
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
    echo "N=$N : trace incohérente avec l'image"; tail -3 "$d/trace.log"; echo "$N trace - - - - - - -" >> "$OUT/resultats.txt"; continue
  fi
  if "$SPEC" "$d/trace" > "$d/spec.log" 2>/dev/null; then v=ok; else v=ECART; fi
  nirq=$(grep -o "interruptions : [0-9]*" "$d/spec.log" | head -1 | grep -o "[0-9]*$" || echo "?")
  # instruction remplacée : le retrait qui précède l'entrée du gestionnaire dont la lecture de mcause (csrr rd, mcause)
  # rend une interruption (bit 31) ; avec lui, l'instruction retirée juste avant (mret : interruption prise au retour
  # d'un gestionnaire)
  pt=$(python3 - "$d/trace" <<'PY'
import sys
lab, R = {}, []
for ln in open(sys.argv[1], encoding="utf-8"):
    if ln.startswith("# label "):
        f = ln.split()
        lab[f[3]] = int(f[2], 16)
    elif ln.startswith("R "):
        R.append(ln.split())
out = "- - - - -"
for k, f in enumerate(R):
    if k == 0 or int(f[3], 16) != lab["gestion"]:
        continue
    for q in range(k, min(len(R), k + 64)):
        w = int(R[q][4], 16)
        if w & 0xFFFFF07F == 0x34202073 and R[q][5] != "-":
            if int(R[q][6], 16) >> 31:
                p, pp = R[k - 1], R[k - 2] if k >= 2 else None
                out = "%s %s %s %s %s" % (p[3], p[4], p[2], p[1], pp[4] if pp else "-")
            break
    if out[0] != "-":
        break
print(out)
PY
)
  echo "$N $v $nirq $pt" >> "$OUT/resultats.txt"
  if [ "$v" != ok ] || [ "$nirq" != 1 ]; then echo "N=$N : $v, $nirq interruption(s)"; grep "ÉCART" "$d/spec.log" | head -2
  elif [ -z "${KEEP:-}" ]; then rm -f "$d/trace"; fi
done
# bilan : classes des instructions remplacées, parmi celles que la boucle retire pendant les tours balayés (hors
# gestionnaire, où MIE vaut 0)
python3 - "$OUT/sans.trace" "$OUT/resultats.txt" "$FROM" "$TO" <<'PY'
import collections
import sys
sans, res, lo, hi = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
words, body, lab = {}, set(), {}
for ln in open(sans, encoding="utf-8"):
    f = ln.split()
    if ln.startswith("# label "):
        lab[f[3]] = int(f[2], 16)
    elif ln.startswith("I "):
        words[int(f[1], 16)] = int(f[2], 16)
    elif ln.startswith("R ") and lo <= int(f[1]) < hi:
        body.add(int(f[3], 16))
gest = {pc for pc in body if pc >= lab["gestion"]}
body -= gest


def classe(w):
    op, f3, f7 = w & 0x7F, (w >> 12) & 7, w >> 25
    if op == 0x33 and f7 == 1:
        return "mul" if f3 < 4 else "div"
    if op == 0x73 and f3 == 0:
        return "ecall/ebreak/mret"
    return {0x03: "chargement", 0x23: "rangement", 0x63: "branchement", 0x6F: "saut", 0x67: "saut",
            0x33: "registres", 0x13: "registres", 0x37: "lui/auipc", 0x17: "lui/auipc", 0x73: "CSR"}.get(op, "autre")


rows = [l.split() for l in open(res, encoding="utf-8")]
ok = [r for r in rows if r[1] == "ok" and r[2] == "1"]
pts = [r for r in ok if r[3] != "-"]
hit = collections.Counter(int(r[3], 16) for r in pts)
kinds = collections.Counter(r[5] for r in pts)
delay = [int(r[6]) - int(r[0]) for r in pts]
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
if gest:
    apres = sum(1 for r in pts if r[7] == "30200073")
    traps = sum(1 for r in pts if int(r[4], 16) in (0x00000073, 0x00100073))
    print("gestionnaire du trap : %d instructions (MIE = 0), jamais remplacées ; interruptions prises dès son mret : %d ; "
          "ecall ou ebreak remplacé par l'interruption : %d" % (len(gest), apres, traps))
sys.exit(0 if len(ok) == len(rows) else 1)
PY
