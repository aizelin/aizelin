#!/usr/bin/env bash
# J1 : régénère le Verilog du processeur depuis les sources Kami actuelles.
#   Kami (Rocq, Extraction.v -> Target.ml) -> imprimeur OCaml (PP.ml, porté) -> Proc.bsv
#   -> bsc -> mkTop.v / mkBramInst.v
# Prérequis : `make proofs` fait (Target.ml est écrit par le build de Kami) et bsc installé
# (env/setup-bsc.sh). Sortie : hw/rtl/generated/ (ignoré par git), avec PROVENANCE.txt.
# Les étapes marquées « NON VÉRIFIÉ » font partie de l'écart T3 de docs/tcb.md.
set -euo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# shellcheck source=../env/versions.env
source "$root/env/versions.env"
eval "$(opam env --switch="${OPAM_SWITCH}")"

BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"
export PATH="$BSC_HOME/bin:$PATH"
command -v bsc >/dev/null || { echo "bsc introuvable ($BSC_HOME/bin) : lancer env/setup-bsc.sh" >&2; exit 1; }

kami="$root/deps/bedrock2/deps/kami"
vdir="$kami/Kami/Ext/BluespecFrontEnd/verilog"
# GEN_OUT / IADDR : variante pour les tests d'architecture (mémoire programme de 2^IADDR mots, 10 par
# défaut comme la démo ampoule ; la preuve est paramétrique en cette taille, 3 <= IADDR <= 30).
out="${GEN_OUT:-$root/hw/rtl/generated}"
IADDR="${IADDR:-10}"
work="$out/work"

[ -f "$kami/Kami/Ext/Ocaml/Target.ml" ] || { echo "Target.ml absent : lancer make proofs d'abord." >&2; exit 1; }
rm -rf "$out"; mkdir -p "$work/ocaml" "$work/bsv"

echo "==> Imprimeur OCaml (PP.ml porté pour le type de mots Zmod : patches/kami/0002 ; extensions annotées : 0004)"
cp "$kami"/Kami/Ext/Ocaml/{Target.ml,Target.mli,PP.ml,Main.ml,Header.bsv} "$work/ocaml/"
( cd "$work/ocaml" && mkdir -p Kami/Ext/Ocaml && cp PP.ml Kami/Ext/Ocaml/PP.ml \
  && patch -p1 < "$root/patches/kami/0002-imprimeur-bluespec-pour-zmod.patch" > /dev/null   && patch -p1 < "$root/patches/kami/0004-imprimeur-bluespec-extensions-typees.patch" > /dev/null \
  && cp Kami/Ext/Ocaml/PP.ml PP.ml && rm -rf Kami )
sed -i "s/^let iAddrSize: int = 10/let iAddrSize: int = $IADDR/" "$work/ocaml/Main.ml"
( cd "$work/ocaml" && ocamlfind ocamlopt -package str -linkpkg Target.mli Target.ml PP.ml Main.ml -o Main.native 2> ocamlopt.log )

echo "==> Proc.bsv (module de tête : mkProc)"
( cd "$work/ocaml" && ./Main.native -header Header.bsv -top Proc "$work/bsv/Proc.bsv" )

# NON VÉRIFIÉ : l'imprimeur nomme l'interface du module de tête « Proc » (non déclarée) alors
# que Top.bsv l'utilise comme « Empty » (le module n'a aucune méthode).
sed -i 's/^  function Action enq_rqFromProc(Struct1 _)) (Proc);/  function Action enq_rqFromProc(Struct1 _)) (Empty);/' "$work/bsv/Proc.bsv"
grep -q '(Empty);' "$work/bsv/Proc.bsv" || { echo "Interface Empty non appliquée à Proc.bsv" >&2; exit 1; }

echo "==> Fichiers Bluespec de la bibliothèque Kami"
cp "$vdir"/{Top.bsv,FRAM.bsv,MulDiv.bsv,RegFileZero.bsv} "$work/bsv/"
# J3b/A3.2 : fil d'interruption de timer (appel externe irqIn du coeur, méthode setMtip de mkTop)
python3 "$root/scripts/patch-top-bsv.py" "$work/bsv/Top.bsv" "$work/bsv/Proc.bsv"
# Extension M (J3a) : les fonctions de division/reste de MulDiv.bsv étendent les opérandes à 2n bits
# avant de diviser (diviseur de 64 bits : 97 600 LUT, ne tient pas). Le patch 0005 les ramène à n bits.
# NON VÉRIFIÉ (écart T3) : MulDiv.bsv n'est pas couvert par les preuves ; le test différentiel
# aléatoire (scripts/rv32i-random.sh) exerce les huit instructions M contre un interpréteur indépendant.
( cd "$work/bsv" && mkdir -p Kami/Ext/BluespecFrontEnd/verilog && cp MulDiv.bsv Kami/Ext/BluespecFrontEnd/verilog/   && patch -p1 < "$root/patches/kami/0005-muldiv-diviseurs-de-largeur-n.patch" > /dev/null   && cp Kami/Ext/BluespecFrontEnd/verilog/MulDiv.bsv MulDiv.bsv && rm -rf Kami )
# NON VÉRIFIÉ : SimpleBRAM.bsv est absent de la branche rv32i (le Makefile de Kami l'exige) ; on le
# prend dans l'historique de Kami, version qui ne charge pas de fichier .hex.
# SIMPLEBRAM_SRC : copie locale de ce fichier (clone sans historique Git de Kami, p. ex. arbre copié hors du dépôt).
if [ -n "${SIMPLEBRAM_SRC-}" ]; then cp "$SIMPLEBRAM_SRC" "$work/bsv/SimpleBRAM.bsv"
else
git -C "$kami" cat-file -e "${KAMI_SIMPLEBRAM_REV}^{commit}" 2>/dev/null || git -C "$kami" fetch -q --unshallow || true
git -C "$kami" show "${KAMI_SIMPLEBRAM_REV}:Kami/Ext/BluespecFrontEnd/verilog/SimpleBRAM.bsv" > "$work/bsv/SimpleBRAM.bsv"
fi
sed -i "s/Bram#(Bit#(10), Bit#(32))/Bram#(Bit#(${IADDR}), Bit#(32))/" "$work/bsv/SimpleBRAM.bsv"

echo "==> bsc ${BSC_TAG}"
( cd "$work/bsv" && bsc -verilog +RTS -K100M -RTS -g mkTop -steps 2000000000 -u Top.bsv > bsc.log 2>&1 )
cp "$work/bsv/mkTop.v" "$work/bsv/mkBramInst.v" "$out/"

{
  echo "Verilog régénéré le $(date -u +%Y-%m-%dT%H:%MZ)"
  echo "bsc : $(bsc -v 2>&1 | head -1)"
  echo "Kami (sous-module) : $(git -C "$kami" rev-parse HEAD 2>/dev/null || echo "${KAMI_REV_FALLBACK:-inconnu}")"
  echo "SimpleBRAM.bsv : Kami ${KAMI_SIMPLEBRAM_REV}"
  ( cd "$out" && sha256sum mkTop.v mkBramInst.v )
  ( cd "$work/bsv" && sha256sum Proc.bsv Top.bsv SimpleBRAM.bsv )
} > "$out/PROVENANCE.txt"
cat "$out/PROVENANCE.txt"
