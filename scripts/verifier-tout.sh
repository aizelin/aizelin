#!/usr/bin/env bash
# Vérification d'achèvement de la pile (critères : PLAN-2.fr.md §2). Un tableau OK / ÉCHEC / ABSENT / NON LANCÉ,
# code de sortie 0 seulement si tous les critères du mode demandé sont OK.
#
# Usage : scripts/verifier-tout.sh [--rapide | --complet --clone DIR] [--sortie DIR]
#   --rapide    (défaut) documentation et chiffres : quelques secondes, sans Rocq. Un verdict « rapide » ne dit PAS que la pile est finie.
#   --complet   en plus : build intégral du clone neuf DIR (aucun module exclu), axiomes, second vérificateur,
#               non-vacuité, tâches formelles légères. Plusieurs heures ; à lancer sous WSL, en arrière-plan.
#   --clone DIR clone NEUF du dépôt (git clone --recursive), sur l'ext4 de WSL, commit à vérifier extrait ; jamais un dossier de travail.
#   --sortie DIR journaux (défaut ~/verif-tout-AAAAMMJJ-HHMM)
# Variables : FORMAL_TOOLS (défaut ~/oss-cad-suite), AXIOMES_OK (défaut les trois axiomes standard du README).
# État de test : le mode --rapide est exercé ; le mode --complet n'a pas encore tourné de bout en bout (PLAN-2.fr.md §5).
set -u
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
MODE=rapide; CLONE=; OUT=
while [ $# -gt 0 ]; do
  case "$1" in
    --rapide) MODE=rapide;; --complet) MODE=complet;;
    --clone) CLONE="${2:?}"; shift;; --sortie) OUT="${2:?}"; shift;;
    -h|--help) sed -n 2,13p "$0"; exit 0;;
    *) echo "option inconnue : $1" >&2; exit 2;;
  esac; shift
done
OUT="${OUT:-$HOME/verif-tout-$(date +%Y%m%d-%H%M)}"; mkdir -p "$OUT"; OUT="$(cd "$OUT" && pwd)"
AXIOMES_OK="${AXIOMES_OK:-propositional_extensionality functional_extensionality_dep eq_rect_eq}"
FORMAL_TOOLS="${FORMAL_TOOLS:-$HOME/oss-cad-suite}"
if [ "$MODE" = complet ]; then
  [ -n "$CLONE" ] && [ -d "$CLONE/.git" ] || { echo "--complet demande --clone DIR (clone neuf)" >&2; exit 2; }
  CLONE="$(cd "$CLONE" && pwd)"
  [ -z "$(git -C "$CLONE" status --porcelain)" ] || { echo "le clone $CLONE n'est pas propre : refus" >&2; exit 2; }
fi

IDS=(); NOMS=(); RES=()
# crit ID "nom" commande... : lance la commande, journal $OUT/ID.log ; ABSENT si le script visé n'existe pas
crit() { local id="$1" nom="$2"; shift 2; local r
  if [ "$1" = "@absent" ]; then r="ABSENT ($2)"
  else ( "$@" ) >"$OUT/$id.log" 2>&1 && r=OK || r="ÉCHEC (voir $id.log)"; fi
  IDS+=("$id"); NOMS+=("$nom"); RES+=("$r"); printf '%-4s %-62s %s\n' "$id" "$nom" "$r"; }
manuel() { IDS+=("$1"); NOMS+=("$2"); RES+=("$3"); printf '%-4s %-62s %s\n' "$1" "$2" "$3"; }
present() { [ -e "$root/$1" ] && echo "$@" || echo "@absent" "$1"; }

cd "$root" || exit 2
echo "Dépôt : $root ($(git rev-parse --short HEAD)) · mode $MODE · journaux $OUT"; echo

# --- critères rapides (sans Rocq)
crit R1 "Documentation bilingue, liens, versions anglaises" python3 scripts/check-docs.py
if [ -f scripts/claims-check.py ]; then
  kb=; [ "$MODE" = complet ] && kb="$OUT/kb/kernel-build.summary"
  crit R2 "Chaque chiffre de docs/tcb.md lié à sa source (claims-check)" env CLAIMS_KB="${kb:-/nonexistent}" python3 scripts/claims-check.py
else crit R2 "Chaque chiffre de docs/tcb.md lié à sa source (claims-check)" @absent scripts/claims-check.py; fi
crit R4 "mk-leafn.py engendre KSafeN.v à l'identique" python3 scripts/test-mk-leafn.py
if [ -f docs/relecture-enonces.md ] && grep -q "^Relu par :" docs/relecture-enonces.md; then
  manuel R3 "Énoncés de tête relus par un humain (docs/relecture-enonces.md)" "OK (à contrôler : date et commit relus)"
else manuel R3 "Énoncés de tête relus par un humain (docs/relecture-enonces.md)" "ABSENT (relecture à faire)"; fi

# --- critères complets
if [ "$MODE" = complet ]; then
  B="$CLONE/deps/bedrock2"; KB="$OUT/kb"
  crit C1 "Socle bedrock2 construit depuis un clone neuf (j0-build.sh)" bash -c "cd '$CLONE' && bash scripts/j0-build.sh"
  crit C2 "Noyau : build intégral, aucun module exclu (kernel-build.sh EXCLUDE=\"\")" bash -c \
    "cd '$CLONE' && OUT='$KB' EXCLUDE='' PA=1 bash scripts/kernel-build.sh '$CLONE' | tee '$OUT/kernel-build.stdout' >/dev/null; \
     S='$KB/kernel-build.summary'; [ -f \"\$S\" ] && grep -q '^échoués : 0' \"\$S\" && grep -q '^non construits.* : 0' \"\$S\" && grep -q '^exclus : 0' \"\$S\""
  # axiomes : toute ligne « nom : type » sous « Axioms: » doit être dans AXIOMES_OK ; au moins une sortie Print Assumptions
  crit C3 "Axiomes : seulement les trois standard, sur tous les Print Assumptions" python3 -I - "$OUT/kernel-build.stdout" $AXIOMES_OK <<'PY'
import re, sys
f, ok = sys.argv[1], set(sys.argv[2:])
txt = open(f, encoding="utf-8", errors="replace").read().splitlines()
n_closed = sum("Closed under the global context" in l for l in txt)
n_axioms = 0; bad = set(); inax = False
for l in txt:
    if l.strip() == "Axioms:": inax = True; n_axioms += 1; continue
    if inax:
        m = re.match(r"^([A-Za-z_][\w.']*)\s*:", l)
        if m:
            if m.group(1).split(".")[-1] not in ok and m.group(1) not in ok: bad.add(m.group(1))
        elif l.strip() == "" or not l.startswith(" "): inax = False
print(f"{n_closed} énoncés sans axiome, {n_axioms} avec axiomes ; axiomes hors liste : {sorted(bad)}")
sys.exit(1 if bad or (n_closed + n_axioms) == 0 else 0)
PY
  if [ -f scripts/coqchk-tout.sh ]; then crit C4 "Second vérificateur (rocqchk) sur tous les .vo" bash scripts/coqchk-tout.sh "$B" "$OUT/rocqchk" "$KB"
  else crit C4 "Second vérificateur (rocqchk) sur tous les .vo" @absent scripts/coqchk-tout.sh; fi
  if [ -f scripts/vacuity-mutants.py ]; then crit C5 "Non-vacuité : les mutants de Smoke.v sont tous rejetés" python3 scripts/vacuity-mutants.py --kb "$KB" --b2 "$B"
  else crit C5 "Non-vacuité : les mutants de Smoke.v sont tous rejetés" @absent scripts/vacuity-mutants.py; fi
  for t in formal-system:system formal-tc:tc formal-tc-sys:tc-sys formal-m:m; do s="${t%%:*}"; n="${t##*:}"
    if [ -f "scripts/$s.sh" ]; then crit "F-$n" "Vérification formelle légère ($s.sh, RAPIDE=1)" env RAPIDE=1 FORMAL_TOOLS="$FORMAL_TOOLS" B="$B" KAMI="$B/deps/kami" OUT="$OUT/$s" bash "scripts/$s.sh"
    else crit "F-$n" "Vérification formelle légère ($s.sh, RAPIDE=1)" @absent "scripts/$s.sh"; fi; done
fi

echo; echo "Résumé :"; ko=0; for i in "${!IDS[@]}"; do case "${RES[$i]}" in OK*) ;; *) ko=$((ko+1));; esac; done
if [ "$MODE" = rapide ]; then
  echo "  mode rapide : $ko critère(s) non OK. Ce verdict ne couvre ni les preuves ni le matériel ; seul --complet peut conclure."
  [ "$ko" -eq 0 ]; exit $?
fi
if [ "$ko" -eq 0 ]; then echo "  TOUS LES CRITÈRES SONT OK sur $(git -C "$CLONE" rev-parse --short HEAD)."; exit 0; fi
echo "  $ko critère(s) non OK : la pile n'est pas finie au sens de PLAN-2.fr.md."; exit 1
