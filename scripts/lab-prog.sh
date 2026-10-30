#!/bin/bash
# Aizelin Lab, programmes nus : assemble chaque programme de verif/lab/prog (sauf lib.s), en fait une image
# (scripts/lab-prog.py) et la simule avec le banc de trace (scripts/lab-trace.sh, simulateur construit une fois) ;
# traces dans lab/traces/prog-<nom>.trace.  La fenêtre du pipeline couvre toute la simulation (PIPEFROM=0).
# Ces images ne sont pas l'image vérifiée : seul le théorème du processeur couvre leur exécution (note en tête).
# Variables : CLONE, GEN comme lab-trace.sh ; OUT (défaut ~/lab-build-prog) ; PROGS (noms, défaut : tous) ;
# PROGDIR (dossier des sources, avec lib.s et link.ld ; défaut verif/lab/prog) et TRACEDIR (défaut lab/traces),
# utilisés par scripts/lab-serve.py pour un programme écrit dans la page.
# Ligne « #@ banc +mtimecmp=<hex> » d'une source : comparateur du CLINT réglé par le banc juste après le reset
# (verif/lab/tb_lab.v), seule option admise ; elle est recopiée dans la trace (« # banc »).
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
P=${PROGDIR:-$root/verif/lab/prog}
TD=${TRACEDIR:-$root/lab/traces}
OUT=${OUT:-$HOME/lab-build-prog}
mkdir -p "$OUT/sim"
names=${PROGS:-$(cd "$P" && ls *.s | grep -v '^lib\.s$' | sed 's/\.s$//')}
for n in $names; do
  d=$OUT/$n; mkdir -p "$d"
  echo "==> $n : assemblage"
  riscv64-unknown-elf-gcc -march=rv32im_zicsr -mabi=ilp32 -nostdlib -nostartfiles -T "$P/link.ld" -Wa,-I"$P" \
    "$P/$n.s" -o "$d/prog.elf"
  riscv64-unknown-elf-objcopy -O binary "$d/prog.elf" "$d/prog.bin"
  riscv64-unknown-elf-nm -n "$d/prog.elf" > "$d/prog.nm"
  python3 "$root/scripts/lab-prog.py" "$P/$n.s" "$d/prog.bin" "$d/prog.nm" "$d"
  cycles=$(sed -n 's/^#@ cycles //p' "$P/$n.s")
  # une seule ligne « #@ banc », de la forme exacte +mtimecmp=<hex> (le motif porte sur toute la valeur, retours à
  # la ligne compris) : rien d'autre n'atteint la ligne de commande du simulateur
  banc=$(sed -n 's/^#@ banc //p' "$P/$n.s")
  if [ -n "$banc" ] && ! [[ "$banc" =~ ^\+mtimecmp=[0-9a-fA-F]{1,16}$ ]]; then
    echo "$n.s : « #@ banc $banc » refusé (une seule ligne, seule l'option +mtimecmp=<hex> est admise)" >&2; exit 1
  fi
  LAB_HEAD="$d/head.txt" IMG="$d" OUT="$OUT/sim" REUSE=1 CYCLES=${cycles:-40000} PIPEFROM=0 PIPELEN=${cycles:-40000} \
    SIMARGS="$banc" \
    TRACE="$TD/prog-$n.trace" \
    NOTE="programme nu chargé à la place de l'image vérifiée : ni noyau ni processus ; seul le théorème du processeur (KamiPrivEnd.p4mm_priv_sound) couvre son exécution, les théorèmes du système portent sur l'image vérifiée." \
    bash "$root/scripts/lab-trace.sh"
done
