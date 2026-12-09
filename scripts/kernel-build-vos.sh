#!/bin/bash
# VARIANTE VOS (essai docs/vos-essai.md) : mise au point rapide, NE REMPLACE PAS le build complet.
#   VOS=1 : compile en -vos (énoncés seuls, pas de .vo) ; VOK=1 : ensuite -vok en parallèle (preuves).
#   Ni -vos ni -vok ne valident : la validation finale reste scripts/kernel-build.sh en OUT neuf.
# Compile les preuves du micronoyau (proofs/kernel) contre un arbre bedrock2 dont le dossier
# processor est déjà construit (make processor).
#
# Usage : scripts/kernel-build.sh [--dry-run] [racine-du-clone]
#   La liste des cibles et leur ordre viennent de `rocq dep` (deps.mk), pas d'une liste figée.
# Variables :
#   OUT      dossier de sortie des .vo            (défaut ~/kernel-build)
#   EXCLUDE  modules à ne pas construire, séparés par espaces ; leurs dépendants transitifs
#            sont retirés aussi. Défaut : la famille cassée (voir DEFAULT_EXCLUDE ci-dessous).
#            EXCLUDE="" pour tout construire.
#   ONLY     si non vide : ne construire que ces modules et leurs dépendances locales
#   JOBS     parallélisme de make (défaut 3)
#   PA=1     lance ensuite `Print Assumptions` (lignes dont les modules sont construits)
#   TIMING=1 écrit $OUT/<module>.time : durée de chaque commande (`rocq c -time-file`)
# Reprise : les .v sont copiés par le contenu ; relancé sur le même OUT, le script ne reconstruit que
# les modules modifiés et leurs dépendants. Validation finale : OUT neuf (clone neuf), jamais un OUT réutilisé.
# --dry-run : affiche l'ordre et le résumé (construits/exclus), ne compile rien.
# Résumé final : $OUT/kernel-build.summary (construits, échoués, non construits, exclus).
# Code de sortie 1 si au moins un échec.
set -e
DRY=0; [ "$1" = "--dry-run" ] && { DRY=1; shift; }
ROOT=${1:-$HOME/risc-v}
B=$ROOT/deps/bedrock2
OUT=${OUT:-$HOME/kernel-build-vos}
VOK=${VOK:-0}
JOBS=${JOBS:-3}
DEFAULT_EXCLUDE="KHwIrq KHw KHwL KHwSys KHwOut KHwIso KHwNI KHwProg KHwSysOut KHwLive KHwSimN KHwCycles KServed KSpecRun KLive KBoundSys KBoundDischarge KResetN KSafeN"
EXCLUDE=${EXCLUDE-$DEFAULT_EXCLUDE}
ONLY=${ONLY:-}
HERE=$(cd "$(dirname "$0")" && pwd)
ulimit -c 0
source "$ROOT/env/versions.env"; eval "$(opam env --switch="${OPAM_SWITCH}")"
mkdir -p "$OUT"
# copie par le contenu : un .v inchangé garde sa date, donc make ne reconstruit que les fichiers modifiés
# et leurs dépendants (un `cp` seul réécrivait tous les .v, donc tout se reconstruisait à chaque lancement)
for f in "$HERE"/../proofs/kernel/*.v; do cmp -s "$f" "$OUT/${f##*/}" || cp "$f" "$OUT/"; done
cd "$OUT"
flags="-Q $B/deps/coqutil/src/coqutil coqutil -Q $B/deps/riscv-coq/src/riscv riscv -Q $B/bedrock2/src/bedrock2 bedrock2 -Q $B/bedrock2/src/bedrock2Examples bedrock2Examples -Q $B/compiler/src/compiler compiler -Q $B/LiveVerif/src/LiveVerif LiveVerif -Q $B/processor/src/processor processor -Q $B/deps/kami/Kami Kami -Q . ''"
eval rocq dep $flags *.v > deps.mk 2> dep.err || { cat dep.err; exit 2; }
# plan : ordre topologique, exclusions (avec dépendants), sélection ONLY
EXCLUDE="$EXCLUDE" ONLY="$ONLY" python3 -I - <<'PY'
import os,re,glob
mods=sorted(f[:-2] for f in glob.glob('*.v') if f!='pa.v')
S=set(mods); deps={m:set() for m in mods}
txt=open('deps.mk').read().replace('\\n',' ')
for l in txt.splitlines():
    if ':' not in l: continue
    lhs,rhs=l.split(':',1)
    t=[x for x in lhs.split() if x.endswith('.vo')]
    if not t: continue
    m=os.path.basename(t[0])[:-3]
    if m not in S: continue
    for d in rhs.split():
        if d.endswith('.vo'):
            n=os.path.basename(d)[:-3]
            if n in S and n!=m and '/' not in d.lstrip('./'): deps[m].add(n)
ex=set(os.environ['EXCLUDE'].split()); only=set(os.environ['ONLY'].replace(',',' ').split())
unk=(ex|only)-S
if unk: print('AVERTISSEMENT modules inconnus :',' '.join(sorted(unk)))
rev={m:set() for m in mods}
for m,ds in deps.items():
    for d in ds: rev[d].add(m)
dropped=set(); st=[m for m in ex if m in S]
while st:
    m=st.pop()
    if m in dropped: continue
    dropped.add(m); st.extend(rev[m])
keep=set(mods)
if only:
    keep=set(); st=[m for m in only if m in S]
    while st:
        m=st.pop()
        if m in keep: continue
        keep.add(m); st.extend(deps[m])
excluded=sorted(dropped&keep) if only else sorted(dropped)
# n'exclut pas ce qui a été retiré par ONLY seulement
build=[m for m in mods if m in keep and m not in dropped]
order=[];seen=set()
def vis(m):
    if m in seen: return
    seen.add(m)
    for d in sorted(deps[m]): vis(d)
    order.append(m)
for m in build: vis(m)
order=[m for m in order if m in set(build)]
open('plan.order','w').write('\n'.join(order)+'\n')
open('plan.excluded','w').write('\n'.join(excluded)+'\n')
open('plan.n','w').write(str(len(mods)))
print('modules : %d  à construire : %d  exclus (avec dépendants) : %d'%(len(mods),len(order),len(excluded)))
PY
mapfile -t ORDER < <(grep . plan.order); mapfile -t EXCL < <(grep . plan.excluded)
echo "== ordre :"; printf '  %s\n' "${ORDER[@]}"
echo "== exclus (${#EXCL[@]}) : ${EXCL[*]}"
if [ $DRY = 1 ]; then echo "(--dry-run : rien compilé)"; exit 0; fi
sed -E 's/\.vo( |$|:)/.vos\1/g' deps.mk > deps-vos.mk
{ echo 'include deps-vos.mk'; echo '%.vos: %.v'
  printf '\t@echo "== $*"; rocq c %s -vos $< > $*.log 2>&1 || echo "ECHEC $*"\n' "$flags"
  echo '%.vokstamp: %.v'
  printf '\t@echo "== vok $*"; rocq c %s -vok $< > $*.vok.log 2>&1 && touch $@ || echo "ECHEC-VOK $*"\n' "$flags"; } > Makefile
rm -f ECHEC.list
targets=(); for m in "${ORDER[@]}"; do targets+=("$m.vos"); done
guard=""; [ -f "$HERE/rocq-guard.py" ] && guard="python3 $HERE/rocq-guard.py 20000000"
$guard make -k -j"$JOBS" "${targets[@]}" 2>&1 | tee make.log | grep -E "^ECHEC|^make.*Error" || true
if [ "$VOK" = 1 ]; then
  vt=(); for m in "${ORDER[@]}"; do vt+=("$m.vokstamp"); done
  # -vok ne produit pas de fichier en Rocq 9.2 : on tient un témoin .vokstamp (invalidé si le .v change)
  $guard make -k -j"$JOBS" "${vt[@]}" 2>&1 | tee -a make.log | grep -E "^ECHEC" || true
fi
BUILT=(); FAILED=(); NOTBUILT=()
for m in "${ORDER[@]}"; do
  if [ -f "$m.vos" ] && [ "$m.vos" -nt "$m.v" ]; then BUILT+=("$m")
  elif grep -q "^ECHEC $m\$" make.log; then FAILED+=("$m")
  else NOTBUILT+=("$m"); fi
done
{
  echo "construits : ${#BUILT[@]}";            echo "  ${BUILT[*]}"
  echo "échoués : ${#FAILED[@]}";              echo "  ${FAILED[*]}"
  echo "non construits (dépendance en échec) : ${#NOTBUILT[@]}"; echo "  ${NOTBUILT[*]}"
  echo "exclus : ${#EXCL[@]}";                 echo "  ${EXCL[*]}"
} | tee kernel-build.summary
for m in "${FAILED[@]}"; do echo "--- $m.log (fin)"; tail -n 15 "$m.log"; done
[ "${PA:-0}" = 1 ] && echo "PA ignoré en mode VOS : lancer scripts/kernel-build.sh pour Print Assumptions"
[ ${#FAILED[@]} -eq 0 ]
