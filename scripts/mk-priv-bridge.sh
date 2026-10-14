#!/usr/bin/env bash
# J3b/A1.4b : insère le recollement T-priv pour Zicsr dans KamiRiscvStep.v (sous-module bedrock2).
#   - en-tête : imports de processor.PrivPlatform et processor.CsrSpec ;
#   - avant « Section Equiv. » : proofs/priv/KamiCsr.v (décodage et correction matérielle) ;
#   - avant le dernier « End Equiv. » : proofs/priv/KamiPrivGlue.v (kamiStep_priv_case_csr_*).
# Copie aussi PrivPlatform.v et CsrSpec.v dans processor/src/processor (le Makefile de bedrock2 y
# prend tous les .v). Idempotent : sort sans rien faire si le recollement est déjà inséré.
# Usage : scripts/mk-priv-bridge.sh [racine du dépôt]   (défaut : le dépôt de ce script)
set -euo pipefail
root="${1:-$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)}"
src="$root/proofs/priv"
dir="$root/deps/bedrock2/processor/src/processor"
f="$dir/KamiRiscvStep.v"

cp "$src/PrivPlatform.v" "$src/CsrSpec.v" "$dir/"
if grep -q "KamiCsr (inséré)" "$f"; then echo "recollement T-priv déjà inséré"; exit 0; fi

n_csr=$(grep -n "début de l.insertion dans KamiRiscvStep" "$src/KamiCsr.v" | cut -d: -f1)
n_req=$(grep -n "^Require Import processor.Consistency\." "$f" | head -1 | cut -d: -f1)
n_sec=$(grep -n "^Section Equiv\." "$f" | head -1 | cut -d: -f1)
n_end=$(grep -n "^End Equiv\." "$f" | tail -1 | cut -d: -f1)
[ -n "$n_req" ] && [ -n "$n_sec" ] && [ -n "$n_end" ] || { echo "points d'insertion introuvables" >&2; exit 1; }

tmp="$f.new"
{
  sed -n "1,${n_req}p" "$f"
  echo "Require Import processor.PrivPlatform processor.CsrSpec."
  echo "Require Kami.Notations Kami.Lib.VectorFacts."
  sed -n "$((n_req + 1)),$((n_sec - 1))p" "$f"
  echo "(* ===== KamiCsr (inséré) : proofs/priv/KamiCsr.v ===== *)"
  tail -n +"$n_csr" "$src/KamiCsr.v" | sed 's/cbv beta iota delta \[decode iset\]/cbv beta iota delta [decode]/; s/decode iset w/decode RV32IM w/'
  echo "(* ===== fin KamiCsr ===== *)"
  sed -n "${n_sec},$((n_end - 1))p" "$f"
  echo "(* ===== T-priv Zicsr (inséré) : proofs/priv/KamiPrivGlue.v ===== *)"
  cat "$src/KamiPrivGlue.v"
  echo "(* ===== fin T-priv Zicsr ===== *)"
  sed -n "${n_end},\$p" "$f"
} > "$tmp"
mv "$tmp" "$f"
echo "recollement T-priv inséré dans $f"
