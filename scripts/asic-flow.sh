#!/usr/bin/env bash
# J9 : flux RTL → GDS du cœur avec LibreLane (sky130A, cellules sky130_fd_sc_hd, macros SRAM du PDK).
# Configuration : hw/asic/<CFG>/config.json (core12 : mémoire d'instructions de 2^12 mots, celle du théorème
# final ; core10 : 2^10 mots, celle de la synthèse ECP5). Le flux tourne dans WORK (sous ~, ext4) ; le résumé
# des métriques (scripts/asic-report.py) est écrit dans hw/asic/<CFG>/resultats.txt et comparé par diff
# à la version commitée.
# Usage : GEN=<Verilog engendré, IADDR assorti> CFG=core12 [WORK=~/j9-work/asic] [TAG=j9] bash scripts/asic-flow.sh
#         Variables passées à LibreLane : LL_ARGS (par exemple « --to OpenROAD.STAPrePNR ») ; FROM=<étape>
#         reprend l'exécution TAG à cette étape (mise au point seulement : la reprise part de la sortie de
#         l'ancienne étape FROM, pas de la précédente) ; FROM et INIT=<state_out.json> : nouvelle exécution
#         TAG à partir de cet état.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=asic-env.sh
source "$root/scripts/asic-env.sh"
cfg="${CFG:-core12}"; work="${WORK:-$HOME/j9-work/asic}/$cfg"; tag="${TAG:-j9}"
gen="${GEN:?GEN : Verilog engendré}"
case "$work" in /mnt/*) echo "WORK sous /mnt : refusé (construire sous ~)" >&2; exit 1;; esac
[ -f "$root/hw/asic/$cfg/config.json" ] || { echo "Configuration absente : hw/asic/$cfg" >&2; exit 1; }
avail=$(awk '/^MemAvailable:/ {printf "%d", $2 / 1024}' /proc/meminfo)
[ "$avail" -ge "${MIN_FREE_MB:-4000}" ] || { echo "Mémoire disponible insuffisante : $avail Mo" >&2; exit 1; }

mkdir -p "$work"
DEST="$work/src" GEN="$gen" bash "$root/scripts/asic-prep.sh"
cp "$root/hw/asic/$cfg/config.json" "$work/config.json"
[ -d "$root/hw/asic/$cfg/extra" ] && cp -r "$root/hw/asic/$cfg/extra" "$work/"
echo "==> LibreLane $LIBRELANE_TAG, $cfg, $(date -u +%H:%MZ)"
# KLayout.Render (vignette PNG du dessin) échoue sur le GDS de KLayout, qui a plusieurs cellules de tête
# (celles des macros SRAM) : étape sautée, sans effet sur le GDS ni sur les contrôles. Magic.WriteLEF (vue
# abstraite du cœur, pour l'intégrer dans une puce) n'est pas utile ici et demande plus de 7,5 Go ; avec elle
# saute Odb.CheckDesignAntennaProperties, qui contrôle ce LEF. Le flux s'arrête après la comparaison XOR des
# GDS de Magic et de KLayout (Checker.XOR) : la DRC de Magic dépasse 19 Go sur ce dessin et l'extraction de
# Magic (LVS) est du même ordre, hors de portée de la machine ; la DRC est faite par scripts/asic-drc.sh.
LL_ARGS="--skip KLayout.Render --skip Magic.WriteLEF --skip Odb.CheckDesignAntennaProperties --to Checker.XOR ${LL_ARGS:-}"
mode="--overwrite"
[ -n "${FROM:-}" ] && mode="--from $FROM"
# INIT=<state_out.json d'une étape> : nouvelle exécution TAG qui part de cet état, à l'étape FROM
[ -n "${INIT:-}" ] && mode="--overwrite --from ${FROM:?FROM requis avec INIT} -i $INIT"
# shellcheck disable=SC2086
ll_run "librelane --manual-pdk --pdk-root '$PDK_ROOT/ciel/sky130/versions/$PDK_HASH' --pdk sky130A \
  --run-tag '$tag' $mode ${LL_ARGS:-} '$work/config.json'" > "$work/flow.log" 2>&1 \
  || { tail -30 "$work/flow.log"; exit 1; }
tail -5 "$work/flow.log"
run="$work/runs/$tag"
python3 -I "$root/scripts/asic-report.py" "$run" > "$work/resultats.txt"
cat "$work/resultats.txt"
cp "$work/resultats.txt" "$root/hw/asic/$cfg/resultats.txt"
git -C "$root" diff --stat -- "hw/asic/$cfg/resultats.txt" || true
