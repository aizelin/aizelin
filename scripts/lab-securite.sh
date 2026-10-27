#!/bin/bash
# Aizelin Lab, mode sécurité : trace d'une image où le consommateur tente d'écrire dans la RAM du producteur.
# Un seul mot change : à 0x3038, « lui a1, 0x10012 » (adresse du port de sortie) devient « lui a1, 0x4 », si bien
# que le rangement de 0x3044 vise 0x400c, dans la pile du producteur, que la PMP du consommateur interdit.
# L'image produite n'est pas l'image vérifiée : elle montre en simulation la réaction du matériel et du noyau.
# Variables : comme scripts/lab-trace.sh (CLONE, IMG, GEN, CYCLES, OUT) ; TRACE (défaut lab/traces/securite.trace).
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
IMG=${IMG:-$HOME/demo-build}; OUT=${OUT:-$HOME/lab-build-securite}
python3 "$root/scripts/lab-patch-image.py" "$IMG" "$OUT/img" 3038 100125b7 000045b7
IMG="$OUT/img" OUT="$OUT" TRACE="${TRACE:-$root/lab/traces/securite.trace}" \
  NOTE="image modifiée : à 0x3038, le consommateur charge 0x4 au lieu de l'adresse du port de sortie, et son rangement vise 0x400c, dans la pile du producteur. Ce n'est pas l'image vérifiée : la trace montre la réaction du matériel et du noyau, hors des théorèmes." \
  bash "$root/scripts/lab-trace.sh"
