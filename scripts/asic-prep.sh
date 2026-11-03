#!/usr/bin/env bash
# J9 : assemble les sources du cœur pour le flux ASIC dans DEST (sous ~, jamais sous /mnt) :
#   - mkTop.v engendré par bsc (scripts/regen-verilog.sh) : processeur Kami + FIFO d'interface mémoire ;
#   - FIFO2.v de la bibliothèque Verilog de bsc ;
#   - mkBramInst_sky130.v, écrit par scripts/asic-bram.py, à la place du mkBramInst.v engendré (mémoire
#     d'instructions de 2^N mots en macros SRAM sky130 au lieu d'un tableau de bascules ; N lu dans
#     mkBramInst.v).
# Le banc system.v (RAM de 32 Kio, SPI, GPIO, CLINT, UART) n'en fait pas partie.
# Usage : GEN=<répertoire du Verilog engendré> DEST=<dossier> bash scripts/asic-prep.sh
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"
gen="${GEN:?GEN : répertoire du Verilog engendré}"
dest="${DEST:?DEST : dossier de sortie}"
[ -f "$gen/mkTop.v" ] || { echo "Verilog absent ($gen) : lancer scripts/regen-verilog.sh" >&2; exit 1; }
aw=$(sed -nE 's/^ *input +\[([0-9]+) : 0\] readRq_idx;.*/\1/p' "$gen/mkBramInst.v")
aw=$((aw + 1))
rm -rf "$dest"; mkdir -p "$dest"
cp "$gen/mkTop.v" "$BSC_HOME/lib/Verilog/FIFO2.v" "$dest/"
python3 -I "$root/scripts/asic-bram.py" "$aw" > "$dest/mkBramInst_sky130.v"
{
  echo "Sources du cœur (mémoire d'instructions de 2^$aw mots) depuis $gen"
  head -1 "$gen/PROVENANCE.txt" 2>/dev/null || true
  # bsc date ses fichiers dans un commentaire d'en-tête : le condensé sans les lignes « // » identifie le contenu
  for f in mkTop.v FIFO2.v mkBramInst_sky130.v; do
    printf "%s  %s\n" "$(grep -v '^//' "$dest/$f" | sha256sum | cut -c1-16)" "$f (sans commentaires)"
  done
} | tee "$dest/PROVENANCE.txt"
