#!/usr/bin/env bash
# Rejoue l'équivalence « modèle Sail officiel = spécification des théorèmes » pour les instructions de calcul de
# RV32IM (docs/spec-sail-preuve-cadrage.md).  Étapes, chacune sautée si son résultat existe (FORCE=1 pour tout refaire) :
#   1. sail-riscv 0.16 (commit épinglé) dans $WORK/sail-riscv, patch patches/sail-riscv/0001, configuration cmake ;
#   2. sortie Rocq de Sail 0.20.3 (switch opam « sail »), retouches scripts/sail-rocq-fix.py ;
#   3. stdpp + SailStdpp + modèle, compilés avec le Rocq du projet (switch riscv-verified) dans $WORK ;
#   4. proofs/sail/*.v, contre les dépendances construites de bedrock2 ($BED : make processor/end2end et
#      scripts/mk-priv-bridge.sh faits, SpecExec.vo présent) ;
#   5. contre-épreuve : un modèle faussé (ADD calcule SUB dans execute_RTYPE) doit être refusé (MUTANT=0 pour sauter).
# Usage : scripts/sail-proof.sh        Variables : WORK (défaut ~/sail-proof-work), BED, FORCE, MUTANT.
# Mémoire : la sortie Rocq de Sail et la compilation du modèle prennent chacune quelques minutes et ~2 Go.
set -euo pipefail
ulimit -c 0   # sans effet sous WSL (le tube core_pattern l'ignore) ; la vraie parade est le garde ci-dessous
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
# Garde mémoire : tout « rocq c » passe par scripts/rocq-guard.py (SIGKILL au-delà de GARDE_KO Ko résidents, donc pas de vidage ; ne pas poser ulimit -v :
# l'abandon d'OCaml sur « out of memory » écrit un vidage de plusieurs Go dans Temp\wsl-crashes).  Plafond par défaut 9 Go résidents.
GARDE_KO="${GARDE_KO:-9000000}"
rocq() { if [ "${1:-}" = c ]; then python3 "$root/scripts/rocq-guard.py" "$GARDE_KO" rocq "$@"; else command rocq "$@"; fi; }
source "$root/env/versions.env"
SAIL_OPAM_SWITCH="${SWITCH:-$SAIL_OPAM_SWITCH}"
WORK="${WORK:-$HOME/sail-proof-work}"
BED="${BED:-$root/deps/bedrock2}"
FORCE="${FORCE:-0}"; MUTANT="${MUTANT:-1}"
mkdir -p "$WORK"
# Les caches (sources patchées, sortie retouchée, bibliothèques) sont invalidés si le patch ou les scripts de retouche changent.
stamp="$(cat "$root"/patches/sail-riscv/*.patch "$root/scripts/sail-rocq-fix.py" "$root/scripts/sail-config.py" "$root/env/versions.env" | sha256sum | cut -d' ' -f1)"
die() { echo "ERREUR : $*" >&2; exit 1; }
# Les fichiers .aux (métadonnées de make/Rocq, différentes d'une construction à l'autre alors que tous les .v et .vo sont identiques octet pour octet) sont exclus de l'empreinte.
# Le .stamp ne couvre que les ENTRÉES (patchs, scripts, versions) ; .contenu couvre le CONTENU du cache (gen, lib, model), mesuré à la fin des
# étapes 1 à 3 : un cache modifié, ou fait sans .contenu, est refait (ou le rejeu refuse : voir scripts/sail-replay-neuf.sh).
empreinte_cache() { ( cd "$WORK" && find gen lib model -type f ! -name '*.aux' ! -name '.lia.cache' 2>/dev/null | LC_ALL=C sort | xargs -r sha256sum | sha256sum | cut -d' ' -f1 ); }
if [ "$(cat "$WORK/.stamp" 2>/dev/null || true)" != "$stamp" ]; then FORCE=1
elif [ "$FORCE" != 1 ] && [ "$(cat "$WORK/.contenu" 2>/dev/null || true)" != "$(empreinte_cache)" ]; then
  echo "cache : empreinte de gen/lib/model absente ou différente de .contenu : cache refait"; FORCE=1
fi
reuse_pb=0   # posé seulement par la préconstruction parallèle de CETTE invocation ; REUSE (environnement) reste une mise au point manuelle
test -f "$BED/processor/src/processor/SpecExec.vo" || die "SpecExec.vo absent de $BED (construire d'abord bedrock2 et scripts/mk-priv-bridge.sh)"
python3 "$root/scripts/sail-bed-check.py" "$BED" || die "bedrock2 ($BED) différent de env/bed-attendu.txt"
command -v cmake >/dev/null || die "cmake manquant"
test -d "$HOME/.opam/$SAIL_OPAM_SWITCH" || die "switch opam « $SAIL_OPAM_SWITCH » absent (compilateur Sail $SAIL_COMPILER_VERSION, rocq-sail-stdpp) : scripts/sail-setup.sh"

# --- 1. sources du modèle ------------------------------------------------------------------------------------
src="$WORK/sail-riscv"
if [ "$FORCE" = 1 ] || [ ! -f "$src/.patched" ]; then
  rm -rf "$src"
  git clone -q --depth 1 --branch "$SAIL_RISCV_ROCQ_TAG" https://github.com/riscv/sail-riscv.git "$src"
  test "$(git -C "$src" rev-parse HEAD)" = "$SAIL_RISCV_ROCQ_REV" || die "le tag $SAIL_RISCV_ROCQ_TAG ne pointe plus sur $SAIL_RISCV_ROCQ_REV"
  git -C "$src" apply "$root/patches/sail-riscv/0001-sortie-rocq.patch"
  touch "$src/.patched"
fi
cfg0="$src/build/config/rv32d_v256_e32.json"
cfg="$WORK/config-coeur.json"
if [ ! -f "$cfg0" ]; then
  ( eval "$(opam env --switch="$SAIL_OPAM_SWITCH" --set-switch)"   # cmake exige « sail » dans le PATH
    cmake -S "$src" -B "$src/build" -DCMAKE_BUILD_TYPE=Release -DDOWNLOAD_GMP=FALSE -DDOWNLOAD_JSONCONS=FALSE \
          -DDOWNLOAD_CLI11=FALSE -DDOWNLOAD_ASIO=FALSE ) >"$WORK/cmake.log" 2>&1 || { tail "$WORK/cmake.log"; die "cmake"; }
fi
# Configuration du cœur (I, M, Zicsr, Zifencei, modes M et U : docs/spec-sail.md §1), comme pour le simulateur.
python3 "$root/scripts/sail-config.py" "$cfg0" "$cfg" >/dev/null

# --- 2. sortie Rocq de Sail ----------------------------------------------------------------------------------
gen="$WORK/gen"
if [ "$FORCE" = 1 ] || [ ! -f "$gen/rv32d.v" ]; then
  echo "== Sail $SAIL_COMPILER_VERSION -> Rocq (quelques minutes)"
  rm -rf "$gen"; mkdir -p "$gen"
  ( eval "$(opam env --switch="$SAIL_OPAM_SWITCH" --set-switch)"
    cd "$src/model"
    sail --strict-var --strict-bitvector --strict-exponentials --require-version "$SAIL_COMPILER_VERSION" \
         --memo-z3-path "$src/build/model/sail_smt_cache" --drocq-undef-axioms --rocq --rocq-lib riscv_extras \
         --rocq-output-dir "$gen" -o rv32d --config "$cfg" --all-modules riscv.sail_project ) >"$WORK/sail.log" 2>&1 \
    || { grep -A6 "Error" "$WORK/sail.log" | head -20; die "sail"; }
  cp "$src/handwritten_support/riscv_extras.v" "$gen/"
  python3 "$root/scripts/sail-rocq-fix.py" "$gen/rv32d.v"
fi

# --- 3. bibliothèques et modèle, avec le Rocq du projet -----------------------------------------------------
eval "$(opam env --switch="$OPAM_SWITCH" --set-switch)"
lib="$WORK/lib"
S="$HOME/.opam/$SAIL_OPAM_SWITCH/lib/coq/user-contrib"
if [ "$FORCE" = 1 ] || [ ! -f "$lib/SailStdpp/Base.vo" ]; then
  echo "== stdpp + SailStdpp"
  rm -rf "$lib"; mkdir -p "$lib"
  ( cd "$S" && find stdpp SailStdpp -name '*.v' -exec cp --parents {} "$lib/" \; )
  ( cd "$lib" && { echo "-R stdpp stdpp"; echo "-R SailStdpp SailStdpp"; echo "-arg -w -arg -deprecated,-notation-overridden";
                   find stdpp SailStdpp -name '*.v' | sort; } >_CoqProject
    rocq makefile -f _CoqProject -o Makefile >/dev/null 2>&1 && make -j"$(nproc)" >"$WORK/lib.log" 2>&1 ) \
    || { tail "$WORK/lib.log"; die "compilation de stdpp/SailStdpp"; }
fi
mdl="$WORK/model"
if [ "$FORCE" = 1 ] || [ ! -f "$mdl/rv32d.vo" ]; then
  echo "== modèle Sail (quelques minutes)"
  rm -rf "$mdl"; mkdir -p "$mdl"; cp "$gen"/rv32d.v "$gen"/rv32d_types.v "$gen"/riscv_extras.v "$mdl/"
  F="-R $lib/stdpp stdpp -R $lib/SailStdpp SailStdpp -R $mdl Riscv -w -deprecated,-notation-overridden,-closed-notation-not-level-0"
  ( cd "$mdl" && rocq c $F -o riscv_extras.vo riscv_extras.v && rocq c $F rv32d_types.v && rocq c $F rv32d.v ) \
    >"$WORK/model.log" 2>&1 || { grep -A8 "^Error" "$WORK/model.log" | head -20; die "compilation du modèle"; }
fi
if [ "$FORCE" = 1 ]; then empreinte_cache > "$WORK/.contenu"; fi
echo "cache : empreinte gen+lib+model = $(cat "$WORK/.contenu")"
# ARRET_MODELE=1 (mise au point seulement, jamais dans un rejeu) : s'arrête ici, le cache (étapes 1 à 3) étant prêt.
if [ "${ARRET_MODELE:-0}" = 1 ]; then echo "arrêt après l'étape 3 (ARRET_MODELE=1)"; echo "$stamp" > "$WORK/.stamp"; exit 0; fi

# --- 4. preuves ---------------------------------------------------------------------------------------------
base="-Q $BED/deps/coqutil/src/coqutil coqutil -Q $BED/deps/riscv-coq/src/riscv riscv -Q $BED/deps/kami/Kami Kami -Q $BED/processor/src/processor processor -R $lib/stdpp stdpp -R $lib/SailStdpp SailStdpp"
echo "== preuves proofs/sail"
cd "$root"
# REUSE=1 (mise au point seulement) : ne recompile pas un fichier dont le .vo est plus récent que le .v et dont le journal existe.
compile() {
  if { [ "${REUSE:-0}" = 1 ] || [ "$reuse_pb" = 1 ]; } && [ "proofs/sail/$1.vo" -nt "proofs/sail/$1.v" ] && [ -f "$WORK/$1.log" ]; then return 0; fi
  rocq c $base -R "$mdl" Riscv -R "$root/proofs/sail" Aizelin.Sail "proofs/sail/$1.v" >"$WORK/$1.log" 2>&1 \
    || { grep -A12 "^Error" "$WORK/$1.log" | head -30; die "$1.v"; }
}
# JOBS=N (N > 1) : les modules sont d'abord construits en parallèle par scripts/sail-pbuild.py (N travailleurs, plafond ULIMV Ko de mémoire résidente
# virtuelle chacun, 8 000 000 par défaut), dans cette même invocation ; les boucles suivantes ne refont que ce qui n'existe pas encore
# et font les contrôles.  Dans un clone neuf, tous les .vo viennent donc de cette invocation (voir scripts/sail-replay-neuf.sh).
if [ "${JOBS:-1}" -gt 1 ]; then
  echo "== préconstruction parallèle ($JOBS travailleurs)"
  root="$root" WORK="$WORK" BED="$BED" python3 "$root/scripts/sail-pbuild.py" "$JOBS" "${ULIMV:-10000000}" || die "préconstruction parallèle"
  reuse_pb=1
fi
for f in SailRun SailRegs SailExec SailArith SailArithMD SailSpec SailEquiv SailMutant SailBits SailBitsZ SailDecode SailDecodeZ SailDecodeZLemmas SailDecodeBridge SailDecodeZMem SailJump SailSpecJump SailEquivJump SailJalrBits SailSpecJump2 SailEquivJump2 SailJumpBridge SailMemPmp SailMemPmpX SailMemPmpTor SailMemPmpTorM SailMemPmpTorC SailMemPmpSys SailPmpRel SailPmpRel2 SailPmpSys2 SailRegTac SailRegTacTest SailMemTrans SailMemPma SailMemRead SailRunMem SailBytes SailMemRam SailMemRam1 SailMemRam2 SailMemTransS SailMemUser SailMemPmaS SailMemChecked SailMemChecked1 SailMemChecked2 SailMemAccess SailMemWrite SailMemCheckedW SailMemAccess1 SailMemAccess2 SailMemUserA SailMemUserL SailMemUserL2 SailMemLoad1 SailMemLoad2 SailMemWrite1 SailMemWrite2 SailMemCheckedW1 SailMemCheckedW2 SailMemAccessW SailMemAccessW1 SailMemAccessW2 SailMemUserW SailMemUserLd1 SailMemUserLd2 SailMemUserSt1 SailMemUserSt2 SailSpecMem SailMemRel SailMemRelW SailSpecMem1 SailSpecMem2 SailSpecStore1 SailSpecStore2 SailEquivMem SailEquivLoad1 SailEquivLoad2 SailEquivStore1 SailEquivStore2 SailEquivMemU SailEquivMemU2 SailEquivMemUn1 SailEquivMemUn2; do
  echo "   $f"
  compile "$f"
done
echo "   SailDecFence"
compile "SailDecFence"
echo "   SailDecEcall"
compile "SailDecEcall"
echo "   SailDecEbreak"
compile "SailDecEbreak"
echo "   SailDecWfi"
compile "SailDecWfi"
echo "   SailDecSret"
compile "SailDecSret"
PYTHONIOENCODING=utf-8 python3 "$root/scripts/sail-gen-dec-csr.py" CSRRW | diff -q - "proofs/sail/SailDecCsr_CSRRW.v" >/dev/null || die "SailDecCsr_CSRRW.v n'est plus la sortie de sail-gen-dec-csr.py"
echo "   SailDecCsr_CSRRW"
compile "SailDecCsr_CSRRW"
PYTHONIOENCODING=utf-8 python3 "$root/scripts/sail-gen-dec-csr.py" CSRRS | diff -q - "proofs/sail/SailDecCsr_CSRRS.v" >/dev/null || die "SailDecCsr_CSRRS.v n'est plus la sortie de sail-gen-dec-csr.py"
echo "   SailDecCsr_CSRRS"
compile "SailDecCsr_CSRRS"
PYTHONIOENCODING=utf-8 python3 "$root/scripts/sail-gen-dec-csr.py" CSRRC | diff -q - "proofs/sail/SailDecCsr_CSRRC.v" >/dev/null || die "SailDecCsr_CSRRC.v n'est plus la sortie de sail-gen-dec-csr.py"
echo "   SailDecCsr_CSRRC"
compile "SailDecCsr_CSRRC"
PYTHONIOENCODING=utf-8 python3 "$root/scripts/sail-gen-dec-csr.py" CSRRWI | diff -q - "proofs/sail/SailDecCsr_CSRRWI.v" >/dev/null || die "SailDecCsr_CSRRWI.v n'est plus la sortie de sail-gen-dec-csr.py"
echo "   SailDecCsr_CSRRWI"
compile "SailDecCsr_CSRRWI"
PYTHONIOENCODING=utf-8 python3 "$root/scripts/sail-gen-dec-csr.py" CSRRSI | diff -q - "proofs/sail/SailDecCsr_CSRRSI.v" >/dev/null || die "SailDecCsr_CSRRSI.v n'est plus la sortie de sail-gen-dec-csr.py"
echo "   SailDecCsr_CSRRSI"
compile "SailDecCsr_CSRRSI"
PYTHONIOENCODING=utf-8 python3 "$root/scripts/sail-gen-dec-csr.py" CSRRCI | diff -q - "proofs/sail/SailDecCsr_CSRRCI.v" >/dev/null || die "SailDecCsr_CSRRCI.v n'est plus la sortie de sail-gen-dec-csr.py"
echo "   SailDecCsr_CSRRCI"
compile "SailDecCsr_CSRRCI"
# Décodage de Sail puis enchaînement décodage-exécution, un fichier par instruction (engendrés par
# scripts/sail-gen-decode.py et scripts/sail-gen-full.py ; le dépôt doit contenir exactement leur sortie).
for n in $(python3 "$root/scripts/sail-gen-decode.py"); do
  python3 "$root/scripts/sail-gen-decode.py" "$n" | diff -q - "proofs/sail/SailDec_$n.v" >/dev/null || die "SailDec_$n.v n'est plus la sortie de sail-gen-decode.py"
  python3 "$root/scripts/sail-gen-full.py" "$n" | diff -q - "proofs/sail/SailFull_$n.v" >/dev/null || die "SailFull_$n.v n'est plus la sortie de sail-gen-full.py"
done
for n in $(python3 "$root/scripts/sail-gen-decode.py"); do
  for f in SailDec_$n SailFull_$n; do
    echo "   $f"
    compile "$f"
  done
done
# Décodage des accès mémoire (LW, SW) : le décodeur seul.
for n in $(python3 "$root/scripts/sail-gen-decode.py" --mem); do
  python3 "$root/scripts/sail-gen-decode.py" "$n" | diff -q - "proofs/sail/SailDec_$n.v" >/dev/null || die "SailDec_$n.v n'est plus la sortie de sail-gen-decode.py"
  echo "   SailDec_$n"
  compile "SailDec_$n"
done
python3 "$root/scripts/sail-gen-decode-mem-z.py" | diff -q - proofs/sail/SailDecodeZMem.v >/dev/null || die "SailDecodeZMem.v n'est plus la sortie de sail-gen-decode-mem-z.py"
# Générateurs du mode U qui écrivent leur fichier en place (au lieu de la sortie standard) : on les relance et on compare à la version commitée.
chk_inplace() {  # chk_inplace SCRIPT FICHIER [ARGS...]
  local script="$1" f="proofs/sail/$2"; shift 2
  cp "$f" "$WORK/$(basename "$f").orig" || die "$f absent"
  python3 "$root/scripts/$script" "$@" >/dev/null || die "$script a échoué"
  cmp -s "$f" "$WORK/$(basename "$f").orig" || die "$(basename "$f") n'est plus la sortie de $script"
}
python3 "$root/scripts/sail-gen-decode-z.py" | diff -q - proofs/sail/SailDecodeZLemmas.v >/dev/null || die "SailDecodeZLemmas.v n'est plus la sortie de sail-gen-decode-z.py"
chk_inplace sail-gen-equiv-u.py SailEquivMemU.v
chk_inplace sail-gen-equiv-u2.py SailEquivMemU2.v
chk_inplace sail-gen-full-mem-u.py SailFullMemU.v
chk_inplace sail-gen-user-l2.py SailMemUserL2.v
chk_inplace sail-gen-user-w.py SailMemUserW.v
for N in 1 2; do
  chk_inplace sail-gen-user-eq.py SailEquivMemUn$N.v $N
  chk_inplace sail-gen-user-ld.py SailMemUserLd$N.v $N
  chk_inplace sail-gen-user-st.py SailMemUserSt$N.v $N
done
python3 "$root/scripts/sail-gen-full-mem.py" | diff -q - proofs/sail/SailFullMem.v >/dev/null || die "SailFullMem.v n'est plus la sortie de sail-gen-full-mem.py"
echo "   SailFullMem"
compile "SailFullMem"
echo "   SailFullMemU"
compile "SailFullMemU"
echo "   SailFence"
compile "SailFence"
echo "   SailFullFence"
compile "SailFullFence"
echo "   SailCsr"
compile "SailCsr"
echo "   SailCsrSpec"
compile "SailCsrSpec"
echo "   SailEquivCsr"
compile "SailEquivCsr"
for f in SailCsrGen SailCsrSpecGen SailCsrBr SailEquivCsrGen SailCsrMepc SailCsrCause SailCsrPmp SailVecLemmas SailCsrPmpAddr SailCsrPmpLock SailCsrPmpCfg SailCsrPmpCfgZ SailCsrPmpCfgReg SailCsrInst SailCsrInstCfg SailWfi SailMret SailMretBits SailMretSpec SailMretEq SailReset SailTrap SailTrapSpec SailTrapEq SailIllegalSail SailIllegalSpec SailIllegalEq; do
  echo "   $f"
  compile "$f"
done
# Axiomes : functional_extensionality_dep seulement (celui de exec_free, voir docs/spec-executable.md).
n="$(grep -c '^Axioms:' "$WORK/SailEquiv.log")"
test "$n" -eq 7 || die "7 théorèmes attendus, $n impressions d'axiomes"
# Toutes les lignes d'axiomes (une par axiome ; le type peut s'étendre sur les lignes indentées suivantes).
bad="$(grep -E '^[A-Za-z_][A-Za-z0-9_.]* *:' "$WORK/SailEquiv.log" | grep -vE '^(Axioms|Warning|Error|File)' | grep -v 'functional_extensionality_dep' || true)"
test -z "$bad" || die "axiome inattendu : $bad"
echo "OK : 7 théorèmes d'équivalence, axiome unique functional_extensionality_dep"
# Branchements : une impression d'axiomes, functional_extensionality_dep seulement.
nj="$(grep -c '^Axioms:' "$WORK/SailEquivJump.log")"
test "$nj" -eq 1 || die "SailEquivJump : 1 impression d'axiomes attendue, $nj"
badj="$(grep -E '^[A-Za-z_][A-Za-z0-9_.]* *:' "$WORK/SailEquivJump.log" | grep -vE '^(Axioms|Warning|Error|File)' | grep -v 'functional_extensionality_dep' || true)"
test -z "$badj" || die "SailEquivJump : axiome inattendu : $badj"
echo "OK : equiv_BTYPE (six branchements, cible alignée), axiome unique functional_extensionality_dep"
nj2="$(grep -c '^Axioms:' "$WORK/SailEquivJump2.log")"
test "$nj2" -eq 2 || die "SailEquivJump2 : 2 impressions d'axiomes attendues, $nj2"
badj2="$(grep -E '^[A-Za-z_][A-Za-z0-9_.]* *:' "$WORK/SailEquivJump2.log" | grep -vE '^(Axioms|Warning|Error|File)' | grep -v 'functional_extensionality_dep' || true)"
test -z "$badj2" || die "SailEquivJump2 : axiome inattendu : $badj2"
echo "OK : equiv_JAL, equiv_JALR (cible alignée), axiome unique functional_extensionality_dep"
# Fichiers de décodage et de ponts (sans le modèle) : « Axiomes : aucun » est contrôlé.
{ echo "Require Import Aizelin.Sail.SailDecFence Aizelin.Sail.SailDecEcall Aizelin.Sail.SailDecEbreak Aizelin.Sail.SailDecWfi Aizelin.Sail.SailDecSret Aizelin.Sail.SailDecCsr_CSRRW Aizelin.Sail.SailDecCsr_CSRRS Aizelin.Sail.SailDecCsr_CSRRC Aizelin.Sail.SailDecCsr_CSRRWI Aizelin.Sail.SailDecCsr_CSRRSI Aizelin.Sail.SailDecCsr_CSRRCI Aizelin.Sail.SailBits Aizelin.Sail.SailBitsZ Aizelin.Sail.SailDecodeZ Aizelin.Sail.SailDecodeZLemmas Aizelin.Sail.SailDecodeBridge Aizelin.Sail.SailDecodeZMem Aizelin.Sail.SailJump Aizelin.Sail.SailMemPmp Aizelin.Sail.SailMemPmpX Aizelin.Sail.SailMemPmpTor Aizelin.Sail.SailMemPmpTorM Aizelin.Sail.SailMemPmpTorC Aizelin.Sail.SailMemPmpSys Aizelin.Sail.SailPmpRel Aizelin.Sail.SailPmpRel2 Aizelin.Sail.SailPmpSys2 Aizelin.Sail.SailMemUser Aizelin.Sail.SailRegTac Aizelin.Sail.SailMemPma Aizelin.Sail.SailMemRead Aizelin.Sail.SailMemChecked Aizelin.Sail.SailMemWrite Aizelin.Sail.SailMemPmaS Aizelin.Sail.SailMemRam1 Aizelin.Sail.SailMemRam2 Aizelin.Sail.SailMemChecked1 Aizelin.Sail.SailMemChecked2."
  for f in SailBitsZ SailDecodeZ SailDecodeZLemmas SailDecodeBridge SailDecodeZMem SailMemPmp SailMemPmpX SailMemPmpTor SailMemPmpTorM SailMemPmpTorC SailMemPmpSys SailPmpRel SailPmpRel2 SailPmpSys2 SailDecFence SailDecEcall SailDecEbreak SailDecWfi SailDecSret SailDecCsr_CSRRW SailDecCsr_CSRRS SailDecCsr_CSRRC SailDecCsr_CSRRWI SailDecCsr_CSRRSI SailDecCsr_CSRRCI SailMemUser SailMemPma SailMemRead SailMemChecked SailMemWrite SailMemPmaS SailMemRam1 SailMemRam2 SailMemChecked1 SailMemChecked2; do
    { grep -hoE "^(Lemma|Theorem) [A-Za-z0-9_']+" "proofs/sail/$f.v" || true; } | awk '{print "Print Assumptions " $2 "."}'
  done; } > "$WORK/Assump.v"
rocq c $base -R "$mdl" Riscv -R "$root/proofs/sail" Aizelin.Sail "$WORK/Assump.v" >"$WORK/Assump.log" 2>&1 || die "Assump.v"
nclosed="$(grep -c '^Closed under the global context' "$WORK/Assump.log")"; nprints="$(grep -c '^Print Assumptions' "$WORK/Assump.v")"
test "$nclosed" -eq "$nprints" || die "décodage/ponts : $nclosed termes clos sur $nprints"
echo "OK : $nprints lemmes de décodage et de ponts clos sous le contexte global"
{ for n in $(python3 "$root/scripts/sail-gen-decode.py"); do echo "Require Import Aizelin.Sail.SailDec_$n Aizelin.Sail.SailFull_$n."; done
  for n in $(python3 "$root/scripts/sail-gen-decode.py"); do echo "Print Assumptions SailDec_$n.dec_$n."; echo "Print Assumptions SailFull_$n.full_$n."; done; for n in $(python3 "$root/scripts/sail-gen-decode.py" --mem); do echo "Require Import Aizelin.Sail.SailDec_$n."; echo "Print Assumptions SailDec_$n.dec_$n."; done; } > "$WORK/AssumpFull.v"
rocq c $base -R "$mdl" Riscv -R "$root/proofs/sail" Aizelin.Sail "$WORK/AssumpFull.v" >"$WORK/AssumpFull.log" 2>&1 || die "AssumpFull.v"
# Les théorèmes citent `execute`, dont les autres branches (flottants, mémoire, aléa) appellent des fonctions du modèle que Sail
# laisse non définies (rv32d.*, 68 relevées, `Axiom` de type fonction : arithmétique flottante sur mword, actions monadiques).
# Elles figurent dans Print Assumptions parce que les définitions citées les mentionnent ; aucune n'est un énoncé admis (contrôle
# de sorte ci-dessous) : les théorèmes valent pour toute interprétation de ces fonctions, et les preuves ne les déplient pas.
badf="$(grep -E '^[A-Za-z_][A-Za-z0-9_.]* *:' "$WORK/AssumpFull.log" | grep -vE '^(Axioms|Warning|Error|File|rv32d\.)' | grep -v 'functional_extensionality_dep' || true)"
test -z "$badf" || die "axiome inattendu dans les théorèmes de décodage : $badf"
# La preuve de chaque full_* n'ajoute aucun axiome à ceux que son énoncé mentionne (les 68 fonctions n'y entrent que par `execute`).
stmt_names="$(for n in $(python3 "$root/scripts/sail-gen-decode.py"); do echo "SailFull_$n.full_$n"; done)"
python3 "$root/scripts/sail-check-stmt-assump.py" gen $stmt_names > "$WORK/AssumpStmt.v"
rocq c $base -R "$mdl" Riscv -R "$root/proofs/sail" Aizelin.Sail "$WORK/AssumpStmt.v" >"$WORK/AssumpStmt.log" 2>&1 || die "AssumpStmt.v"
python3 "$root/scripts/sail-check-stmt-assump.py" check "$WORK/AssumpStmt.log" $stmt_names || die "la preuve d'un full_* ajoute des axiomes à son énoncé"
# Liste exacte des fonctions du modèle citées (noms et nombre) : un nouvel axiome du modèle, devenu nécessaire à une
# instruction, ferait échouer cette comparaison.
grep -E '^rv32d\.[A-Za-z0-9_.]* *:' "$WORK/AssumpFull.log" | sed 's/ *:.*//' | sort -u > "$WORK/axiomes-modele.vu.txt"
diff -u "$root/proofs/sail/axiomes-modele.txt" "$WORK/axiomes-modele.vu.txt" >&2 \
  || die "les axiomes du modèle cités par les full_* ne sont plus ceux de proofs/sail/axiomes-modele.txt"
# Aucune des fonctions de la liste n'est de sorte Prop (un `Axiom` de sorte Prop serait un énoncé admis). Contre-épreuve : un
# axiome de sorte Prop doit faire échouer le même contrôle.
{ echo "Require Import Riscv.rv32d."
  echo 'Ltac chk X := let T := type of X in let S := type of T in lazymatch S with Prop => fail 0 "axiome de sorte Prop :" X | _ => idtac end.'
  echo "Goal True."; sed 's/^/chk /; s/$/./' "$root/proofs/sail/axiomes-modele.txt"; echo "Abort."; } > "$WORK/AxSort.v"
rocq c $base -R "$mdl" Riscv "$WORK/AxSort.v" >"$WORK/AxSort.log" 2>&1 || { head -5 "$WORK/AxSort.log"; die "un axiome du modèle est de sorte Prop"; }
{ echo "Axiom ax_prop : True."
  echo 'Ltac chk X := let T := type of X in let S := type of T in lazymatch S with Prop => fail 0 "axiome de sorte Prop :" X | _ => idtac end.'
  echo "Goal True. chk ax_prop. Abort."; } > "$WORK/AxSortNeg.v"
if rocq c $base -R "$mdl" Riscv "$WORK/AxSortNeg.v" >"$WORK/AxSortNeg.log" 2>&1; then die "le contrôle de sorte n'a pas refusé un axiome de sorte Prop"; fi
echo "OK : les $(wc -l < "$root/proofs/sail/axiomes-modele.txt") fonctions du modèle sont toutes de sorte Type (aucun énoncé admis)"
# SailMemTrans : l'énoncé cite translateAddr, qui mentionne des paramètres du modèle ; ils doivent être dans la liste exacte.
echo "Require Import Aizelin.Sail.SailMemTrans Aizelin.Sail.SailMemAccess Aizelin.Sail.SailMemTransS Aizelin.Sail.SailMemCheckedW Aizelin.Sail.SailMemAccessW Aizelin.Sail.SailMemAccess1 Aizelin.Sail.SailMemAccess2 Aizelin.Sail.SailMemLoad1 Aizelin.Sail.SailMemLoad2 Aizelin.Sail.SailMemAccessW1 Aizelin.Sail.SailMemAccessW2 Aizelin.Sail.SailMemUserA Aizelin.Sail.SailMemUserL Aizelin.Sail.SailMemUserL2 Aizelin.Sail.SailMemUserW Aizelin.Sail.SailMemUserLd1 Aizelin.Sail.SailMemUserLd2 Aizelin.Sail.SailMemUserSt1 Aizelin.Sail.SailMemUserSt2. Print Assumptions runm_execute_LOAD1_U. Print Assumptions runm_execute_LOAD2_U. Print Assumptions runm_execute_STORE1_U. Print Assumptions runm_execute_STORE2_U. Print Assumptions runm_execute_SW_U. Print Assumptions runm_execute_LW_U. Print Assumptions runm_vmem_read_addr4_U. Print Assumptions runm_checked_mem_read4_U. Print Assumptions run_translateAddr_U. Print Assumptions run_translateAddr_US. Print Assumptions run_svukte_U. Print Assumptions run_is_vmem_active_P. Print Assumptions run_transform_P. Print Assumptions run_translateAddr_M. Print Assumptions run_svukte_M. Print Assumptions run_senvcfg_ok. Print Assumptions run_tvs_M. Print Assumptions runm_execute_LW. Print Assumptions runm_vmem_read_addr4. Print Assumptions runm_translate_and_read4. Print Assumptions run_split_page4. Print Assumptions run_translateAddr_MS. Print Assumptions runm_checked_mem_write4. Print Assumptions runm_mem_write_ea4. Print Assumptions runm_mem_write_value4. Print Assumptions runm_execute_SW. Print Assumptions runm_vmem_write_addr4. Print Assumptions runm_vmem_read1. Print Assumptions runm_vmem_read2. Print Assumptions runm_execute_LOAD1. Print Assumptions runm_execute_LOAD2. Print Assumptions runm_execute_STORE1. Print Assumptions runm_execute_STORE2." > "$WORK/AssumpTrans.v"
rocq c $base -R "$mdl" Riscv -R "$root/proofs/sail" Aizelin.Sail "$WORK/AssumpTrans.v" >"$WORK/AssumpTrans.log" 2>&1 || die "AssumpTrans.v"
for a in $(grep -E '^rv32d\.[A-Za-z0-9_.]* *:' "$WORK/AssumpTrans.log" | sed 's/ *:.*//'); do
  grep -qxF "$a" "$root/proofs/sail/axiomes-modele.txt" || die "SailMemTrans : axiome $a hors de la liste exacte"
done
badt="$(grep -E '^[A-Za-z_][A-Za-z0-9_.]* *:' "$WORK/AssumpTrans.log" | grep -vE '^(Axioms|Warning|Error|File|rv32d\.)' || true)"
test -z "$badt" || die "SailMemTrans : axiome inattendu : $badt"
echo "OK : $(python3 "$root/scripts/sail-gen-decode.py" | wc -w) théorèmes full_* ; axiomes : functional_extensionality_dep et les $(wc -l < "$root/proofs/sail/axiomes-modele.txt") fonctions de proofs/sail/axiomes-modele.txt (rv32d.*, non utilisées)"

# SailEquivMem : equiv_LW cite execute_LOAD ; axiomes = functional_extensionality_dep et des fonctions du modèle de la liste.
echo "Require Import Aizelin.Sail.SailFullMem Aizelin.Sail.SailEquivMem Aizelin.Sail.SailEquivLoad1 Aizelin.Sail.SailEquivLoad2 Aizelin.Sail.SailEquivStore1 Aizelin.Sail.SailEquivStore2 Aizelin.Sail.SailEquivMemU Aizelin.Sail.SailEquivMemU2 Aizelin.Sail.SailEquivMemUn1 Aizelin.Sail.SailEquivMemUn2 Aizelin.Sail.SailFullMemU Aizelin.Sail.SailFence Aizelin.Sail.SailFullFence Aizelin.Sail.SailCsr Aizelin.Sail.SailEquivCsr Aizelin.Sail.SailCsrInst Aizelin.Sail.SailCsrInstCfg Aizelin.Sail.SailWfi Aizelin.Sail.SailMretEq Aizelin.Sail.SailReset Aizelin.Sail.SailTrapEq Aizelin.Sail.SailIllegalEq Aizelin.Sail.SailCsrCause Aizelin.Sail.SailCsrPmp Aizelin.Sail.SailCsrPmpAddr Aizelin.Sail.SailCsrPmpLock Aizelin.Sail.SailCsrPmpCfg Aizelin.Sail.SailCsrPmpCfgZ Aizelin.Sail.SailCsrPmpCfgReg. Print Assumptions pmp_legal_nibs. Print Assumptions run_pmpWriteCfgReg0. Print Assumptions run_pmpReadCfgReg0. Print Assumptions uint_rd_cfg. Print Assumptions run_pmpWriteCfg_ok. Print Assumptions lockfree_of_rel. Print Assumptions equiv_CSR_3B0_reg. Print Assumptions equiv_CSR_3B3_imm. Print Assumptions equiv_CSR_3A0_reg. Print Assumptions equiv_CSR_3A0_imm. Print Assumptions equiv_WFI. Print Assumptions equiv_MRET. Print Assumptions equiv_ECALL. Print Assumptions equiv_EBREAK. Print Assumptions equiv_CSRRW_ro. Print Assumptions equiv_illegal_trap. Print Assumptions reset_misa_run. Print Assumptions st_reset_hyps. Print Assumptions pmp_csr_rel_of_csr_rel. Print Assumptions run_pmpWriteAddrReg. Print Assumptions run_pmpReadAddrReg. Print Assumptions legalize_cause_keeps. Print Assumptions legalize_cause_accepts_exc. Print Assumptions equiv_CSR_340_reg. Print Assumptions equiv_CSR_340_imm. Print Assumptions equiv_CSR_343_reg. Print Assumptions equiv_CSR_343_imm. Print Assumptions equiv_CSR_341_reg. Print Assumptions equiv_CSR_341_imm. Print Assumptions equiv_CSR_342_reg. Print Assumptions equiv_CSR_342_imm. Print Assumptions equiv_CSRRW_340. Print Assumptions run_CSRRW_340. Print Assumptions full_FENCE. Print Assumptions full_FENCE_TSO. Print Assumptions full_FENCEI. Print Assumptions equiv_FENCE_TSO. Print Assumptions equiv_FENCE. Print Assumptions equiv_FENCEI. Print Assumptions full_LW_U. Print Assumptions full_SW_U. Print Assumptions full_LB_U2. Print Assumptions full_SH_U2. Print Assumptions equiv_LB_U. Print Assumptions equiv_LBU_U. Print Assumptions equiv_LH_U. Print Assumptions equiv_LHU_U. Print Assumptions equiv_SB_U. Print Assumptions equiv_SH_U. Print Assumptions equiv_LB_U2. Print Assumptions equiv_LBU_U2. Print Assumptions equiv_LH_U2. Print Assumptions equiv_LHU_U2. Print Assumptions equiv_SB_U2. Print Assumptions equiv_SH_U2. Print Assumptions equiv_LW_U2. Print Assumptions equiv_SW_U2. Print Assumptions equiv_LW_U. Print Assumptions equiv_SW_U. Print Assumptions equiv_LW. Print Assumptions equiv_SW. Print Assumptions equiv_LB. Print Assumptions equiv_LBU. Print Assumptions equiv_LH. Print Assumptions equiv_LHU. Print Assumptions equiv_SB. Print Assumptions equiv_SH. Print Assumptions full_LB. Print Assumptions full_LH. Print Assumptions full_LW. Print Assumptions full_LBU. Print Assumptions full_LHU. Print Assumptions full_SB. Print Assumptions full_SH. Print Assumptions full_SW." > "$WORK/AssumpEM.v"
rocq c $base -R "$mdl" Riscv -R "$root/proofs/sail" Aizelin.Sail "$WORK/AssumpEM.v" >"$WORK/AssumpEM.log" 2>&1 || die "AssumpEM.v"
for a in $(grep -E '^rv32d\.[A-Za-z0-9_.]* *:' "$WORK/AssumpEM.log" | sed 's/ *:.*//'); do
  grep -qxF "$a" "$root/proofs/sail/axiomes-modele.txt" || die "SailEquivMem : axiome $a hors de la liste exacte"
done
bade="$(grep -E '^[A-Za-z_][A-Za-z0-9_.]* *:' "$WORK/AssumpEM.log" | grep -vE '^(Axioms|Warning|Error|File|rv32d\.)' | grep -v 'functional_extensionality_dep' || true)"
test -z "$bade" || die "SailEquivMem : axiome inattendu : $bade"
echo "OK : equiv_* et full_* des huit accès mémoire (functional_extensionality_dep et fonctions du modèle seulement)"

# --- 4 bis. invariants, mtvec et mstatus (hors des théorèmes d'équivalence ci-dessus) --------------------------------------
echo "== invariants, mtvec, mstatus"
python3 "$root/scripts/sail-gen-inv-mem.py" | diff -q - "proofs/sail/SailInvMem.v" >/dev/null || die "SailInvMem.v n'est plus la sortie de sail-gen-inv-mem.py"
python3 "$root/scripts/sail-gen-mach-4.py" L | diff -q - "proofs/sail/SailMemMachL4.v" >/dev/null || die "SailMemMachL4.v n'est plus la sortie de sail-gen-mach-4.py"
python3 "$root/scripts/sail-gen-mach-4.py" W | diff -q - "proofs/sail/SailMemMachW4.v" >/dev/null || die "SailMemMachW4.v n'est plus la sortie de sail-gen-mach-4.py"
python3 "$root/scripts/sail-gen-dec-handled.py" lib | diff -q - "proofs/sail/SailDecHLib.v" >/dev/null || die "SailDecHLib.v n'est plus la sortie de sail-gen-dec-handled.py"
python3 "$root/scripts/sail-gen-dec-handled.py" junction | diff -q - "proofs/sail/SailDecJunction.v" >/dev/null || die "SailDecJunction.v n'est plus la sortie de sail-gen-dec-handled.py"
for h in 03 0F 13 17 23 33 37 63 67 6F 73; do
  python3 "$root/scripts/sail-gen-dec-handled.py" $h | diff -q - "proofs/sail/SailDecH_$h.v" >/dev/null || die "SailDecH_$h.v n'est plus la sortie de sail-gen-dec-handled.py"
done
MODEL="$mdl/rv32d.v" python3 "$root/scripts/sail-gen-csr-undef.py" | diff -q - "proofs/sail/SailCsrUndef.v" >/dev/null || die "SailCsrUndef.v n'est plus la sortie de sail-gen-csr-undef.py"
python3 "$root/scripts/sail-gen-dec-all.py" | diff -q - "proofs/sail/SailDecAll.v" >/dev/null || die "SailDecAll.v n'est plus la sortie de sail-gen-dec-all.py"
python3 "$root/scripts/sail-gen-equiv-p.py" | diff -q - "proofs/sail/SailEquivMemP.v" >/dev/null || die "SailEquivMemP.v n'est plus la sortie de sail-gen-equiv-p.py"
for n in 1 2; do
  python3 "$root/scripts/sail-gen-equiv-pn.py" $n | diff -q - "proofs/sail/SailEquivMemPn$n.v" >/dev/null || die "SailEquivMemPn$n.v n'est plus la sortie de sail-gen-equiv-pn.py"
done
python3 "$root/scripts/sail-gen-full-mem-p.py" | diff -q - "proofs/sail/SailFullMemP.v" >/dev/null || die "SailFullMemP.v n'est plus la sortie de sail-gen-full-mem-p.py"
python3 "$root/scripts/sail-gen-inv-mem-p.py" | diff -q - "proofs/sail/SailInvMemP.v" >/dev/null || die "SailInvMemP.v n'est plus la sortie de sail-gen-inv-mem-p.py"
python3 "$root/scripts/sail-gen-inv-nop.py" | diff -q - "proofs/sail/SailInvNop.v" >/dev/null || die "SailInvNop.v n'est plus la sortie de sail-gen-inv-nop.py"
python3 "$root/scripts/sail-gen-inv-hpm.py" | diff -q - "proofs/sail/SailInvHpm.v" >/dev/null || die "SailInvHpm.v n'est plus la sortie de sail-gen-inv-hpm.py"
python3 "$root/scripts/sail-gen-inv-ro.py" | diff -q - "proofs/sail/SailInvRo.v" >/dev/null || die "SailInvRo.v n'est plus la sortie de sail-gen-inv-ro.py"
python3 "$root/scripts/sail-gen-inv-cntk.py" | diff -q - "proofs/sail/SailInvCntK.v" >/dev/null || die "SailInvCntK.v n'est plus la sortie de sail-gen-inv-cntk.py"
python3 "$root/scripts/sail-gen-inv-msh.py" | diff -q - "proofs/sail/SailInvMsh.v" >/dev/null || die "SailInvMsh.v n'est plus la sortie de sail-gen-inv-msh.py"
python3 "$root/scripts/sail-gen-decexec-wit.py" | diff -q - "proofs/sail/SailDecExecWit2.v" >/dev/null || die "SailDecExecWit2.v n'est plus la sortie de sail-gen-decexec-wit.py"
python3 "$root/scripts/sail-gen-step-frame.py" | diff -q - "proofs/sail/SailStepFrameA.v" >/dev/null || die "SailStepFrameA.v n'est plus la sortie de sail-gen-step-frame.py"
python3 "$root/scripts/sail-gen-step-u.py" A | diff -q - "proofs/sail/SailStepUA.v" >/dev/null || die "SailStepUA.v n'est plus la sortie de sail-gen-step-u.py A"
python3 "$root/scripts/sail-gen-step-u.py" B | diff -q - "proofs/sail/SailStepUB.v" >/dev/null || die "SailStepUB.v n'est plus la sortie de sail-gen-step-u.py B"
python3 "$root/scripts/sail-gen-step-u.py" C | diff -q - "proofs/sail/SailStepUC.v" >/dev/null || die "SailStepUC.v n'est plus la sortie de sail-gen-step-u.py C"
python3 "$root/scripts/sail-gen-step-u.py" LW | diff -q - "proofs/sail/SailStepULW.v" >/dev/null || die "SailStepULW.v n'est plus la sortie de sail-gen-step-u.py LW"
python3 "$root/scripts/sail-gen-step-u.py" SW | diff -q - "proofs/sail/SailStepUSW.v" >/dev/null || die "SailStepUSW.v n'est plus la sortie de sail-gen-step-u.py SW"
for M in M U; do
  python3 "$root/scripts/sail-gen-wit-narrow.py" $M | diff -q - "proofs/sail/SailStepWitN$M.v" >/dev/null || die "SailStepWitN$M.v n'est plus la sortie de sail-gen-wit-narrow.py $M"
done
python3 "$root/scripts/sail-gen-step-u.py" ECALL | diff -q - "proofs/sail/SailStepUEcall.v" >/dev/null || die "SailStepUEcall.v n'est plus la sortie de sail-gen-step-u.py ECALL"
python3 "$root/scripts/sail-gen-step-sret.py" | diff -q - "proofs/sail/SailStepSret.v" >/dev/null || die "SailStepSret.v n'est plus la sortie de sail-gen-step-sret.py"
for X in LB LH LBU LHU; do
  python3 "$root/scripts/sail-gen-step-ld.py" $X | diff -q - "proofs/sail/SailStep$X.v" >/dev/null || die "SailStep$X.v n'est plus la sortie de sail-gen-step-ld.py $X"
  python3 "$root/scripts/sail-gen-step-ld-u.py" $X | diff -q - "proofs/sail/SailStepLdU_$X.v" >/dev/null || die "SailStepLdU_$X.v n'est plus la sortie de sail-gen-step-ld-u.py $X"
  python3 "$root/scripts/sail-gen-step-u.py" $X | diff -q - "proofs/sail/SailStepU$X.v" >/dev/null || die "SailStepU$X.v n'est plus la sortie de sail-gen-step-u.py $X"
done
for X in SB SH; do
  python3 "$root/scripts/sail-gen-step-st.py" $X | diff -q - "proofs/sail/SailStep$X.v" >/dev/null || die "SailStep$X.v n'est plus la sortie de sail-gen-step-st.py $X"
  python3 "$root/scripts/sail-gen-step-u.py" $X | diff -q - "proofs/sail/SailStepU$X.v" >/dev/null || die "SailStepU$X.v n'est plus la sortie de sail-gen-step-u.py $X"
done
for F in A B C D; do python3 "$root/scripts/sail-gen-decexec.py" $F | diff -q - "proofs/sail/SailDecExec$F.v" >/dev/null || die "SailDecExec$F.v n'est plus la sortie de sail-gen-decexec.py"; done
python3 "$root/scripts/sail-gen-inv-cnt.py" | diff -q - "proofs/sail/SailInvCnt.v" >/dev/null || die "SailInvCnt.v n'est plus la sortie de sail-gen-inv-cnt.py"
python3 "$root/scripts/sail-gen-ms-fields.py" | diff -q - "proofs/sail/SailMsFields.v" >/dev/null || die "SailMsFields.v n'est plus la sortie de sail-gen-ms-fields.py"
python3 "$root/scripts/sail-gen-csr-fr.py" fr | diff -q - "proofs/sail/SailInvTblFr.v" >/dev/null || die "SailInvTblFr.v n'est plus la sortie de sail-gen-csr-fr.py fr"
python3 "$root/scripts/sail-gen-csr-fr.py" step | diff -q - "proofs/sail/SailStepCsrInst.v" >/dev/null || die "SailStepCsrInst.v n'est plus la sortie de sail-gen-csr-fr.py step"
python3 "$root/scripts/sail-gen-csr-fr.py" stepi | diff -q - "proofs/sail/SailStepCsrImmInst.v" >/dev/null || die "SailStepCsrImmInst.v n'est plus la sortie de sail-gen-csr-fr.py stepi"
python3 "$root/scripts/sail-gen-inv-tbl.py" | diff -q - "proofs/sail/SailInvTblInst.v" >/dev/null || die "SailInvTblInst.v n'est plus la sortie de sail-gen-inv-tbl.py"
for N in 1 2; do
  python3 "$root/scripts/sail-gen-store-fault.py" $N | diff -q - "proofs/sail/SailMemUserFaultS$N.v" >/dev/null || die "SailMemUserFaultS$N.v n'est plus la sortie de sail-gen-store-fault.py"
done
for N in 4 1 2; do
  python3 "$root/scripts/sail-gen-store-fault-eq.py" $N | diff -q - "proofs/sail/SailEquivMemUFaultS$N.v" >/dev/null || die "SailEquivMemUFaultS$N.v n'est plus la sortie de sail-gen-store-fault-eq.py"
done
for N in 1 2; do
  python3 "$root/scripts/sail-gen-user-fault.py" $N | diff -q - "proofs/sail/SailMemUserFault$N.v" >/dev/null || die "SailMemUserFault$N.v n'est plus la sortie de sail-gen-user-fault.py"
  python3 "$root/scripts/sail-gen-fault-eq.py" $N | diff -q - "proofs/sail/SailEquivMemUFault$N.v" >/dev/null || die "SailEquivMemUFault$N.v n'est plus la sortie de sail-gen-fault-eq.py"
done
for f in SailFrame SailInv SailInvMret SailCsrMtvec SailInvMtvec SailEquivCsrGenM SailCsrMstatus SailCsrMstatusSpec SailCsrMstatusInst SailInvMs SailMsFields SailInvMsCsr SailInvMsEv SailInvMsExc SailTrapIrq SailInvMsIrq SailInvTbl SailInvTblInst SailInvMsMtvec SailHiOff SailNoCsr SailInvNoncsr SailInvMem SailInvMisa SailInvMie SailInvIllegal SailCsrUndef SailCsrUndefTrap SailCsrGenMip SailInvMip SailInvMtval SailInvNop SailInvCnt SailInvHpm SailInvRo SailInvCntK SailInvMsh SailInvSretU SailDecExecA SailDecExecB SailDecExecC SailDecExecD SailDecExecWit SailDecExecWit2 SailDecExecWitM SailInvFence SailInvWfi SailMemMachLd1 SailMemMachSt1 SailMemMachLd2 SailMemMachSt2 SailMemMachL4 SailMemMachW4 SailEquivMemP SailEquivMemPn1 SailEquivMemPn2 SailInvMemP SailFullMemP SailDecAll SailDecCls SailDecHLib SailDecH_03 SailDecH_0F SailDecH_13 SailDecH_17 SailDecH_23 SailDecH_33 SailDecH_37 SailDecH_63 SailDecH_67 SailDecH_6F SailDecH_73 SailDecJunction SailSpecMemFault SailPmpDeny SailRunMemX SailMemUserFault SailEquivMemUFault SailInvMsMemFault SailMemUserFault1 SailMemUserFault2 SailEquivMemUFault1 SailEquivMemUFault2 SailMemUserFaultS SailMemUserFaultS1 SailMemUserFaultS2 SailEquivMemUFaultS4 SailEquivMemUFaultS1 SailEquivMemUFaultS2 SailPmpDenyF SailFetchDeny SailEquivFetchFault SailPmpAllowF SailFetchOk SailPmpAllowM SailFetchOkM SailFetchLink SailFetchLinkM SailFetchLinkU SailFetchWit SailStepFrame SailStepFrameA SailStepSpec SailStepSpecRun SailStepA SailStepWit SailStepMinstret SailStepRunB SailStepC SailStepWitC SailStepB SailStepWitB SailStepSpecMem SailStepLW SailStepWitD SailStepSW SailStepWitE SailStepUA SailStepUB SailStepUC SailStepLWU SailStepULW SailStepUSW SailStepWitU SailStepWitU2 SailStepWitU3 SailStepLB SailStepLH SailStepLBU SailStepLHU SailStepSB SailStepSH SailStepLdU_LB SailStepLdU_LH SailStepLdU_LBU SailStepLdU_LHU SailStepULB SailStepULH SailStepULBU SailStepULHU SailStepUSB SailStepUSH SailStepMret SailStepEcall SailStepUEcall SailStepSret SailStepWitT SailStepEbreak SailStepWitEb SailStepTrapDec SailStepIrq SailStepWitEc SailStepWitSret SailStepTrapDec2 SailStepIrqU SailStepWitNM SailStepWitNU SailStepWfi SailStepWitWfi SailStepWfiU SailResetWit SailStepMip SailStepTry SailStepWitWfiU SailStepWfiDec SailStepCsrDec SailInvTblFr SailStepCsr SailStepCsrInst SailStepCsrI SailStepCsrImmInst; do
  echo "   $f"
  compile "$f"
done
{ echo "Require Import Aizelin.Sail.SailFrame Aizelin.Sail.SailInv Aizelin.Sail.SailInvMret Aizelin.Sail.SailCsrMtvec Aizelin.Sail.SailInvMtvec Aizelin.Sail.SailCsrMstatus Aizelin.Sail.SailCsrMstatusInst Aizelin.Sail.SailInvMs Aizelin.Sail.SailInvMsCsr Aizelin.Sail.SailInvMsEv Aizelin.Sail.SailInvMsExc Aizelin.Sail.SailTrapIrq Aizelin.Sail.SailInvMsIrq Aizelin.Sail.SailInvTbl Aizelin.Sail.SailInvTblInst Aizelin.Sail.SailInvMsMtvec Aizelin.Sail.SailHiOff Aizelin.Sail.SailNoCsr Aizelin.Sail.SailInvNoncsr Aizelin.Sail.SailInvMem Aizelin.Sail.SailInvMisa Aizelin.Sail.SailInvMie Aizelin.Sail.SailInvIllegal Aizelin.Sail.SailCsrUndef Aizelin.Sail.SailCsrUndefTrap Aizelin.Sail.SailCsrGenMip Aizelin.Sail.SailInvMip Aizelin.Sail.SailInvMtval Aizelin.Sail.SailInvNop Aizelin.Sail.SailInvCnt Aizelin.Sail.SailInvHpm Aizelin.Sail.SailInvRo Aizelin.Sail.SailInvCntK Aizelin.Sail.SailInvMsh Aizelin.Sail.SailDecExecA Aizelin.Sail.SailDecExecB Aizelin.Sail.SailDecExecC Aizelin.Sail.SailDecExecD Aizelin.Sail.SailDecExecWit Aizelin.Sail.SailDecExecWit2 Aizelin.Sail.SailDecExecWitM Aizelin.Sail.SailInvSretU Aizelin.Sail.SailInvFence Aizelin.Sail.SailInvWfi Aizelin.Sail.SailEquivMemP Aizelin.Sail.SailEquivMemPn1 Aizelin.Sail.SailEquivMemPn2 Aizelin.Sail.SailInvMemP Aizelin.Sail.SailFullMemP Aizelin.Sail.SailDecAll Aizelin.Sail.SailDecCls Aizelin.Sail.SailDecJunction Aizelin.Sail.SailSpecMemFault Aizelin.Sail.SailPmpDeny Aizelin.Sail.SailMemUserFault Aizelin.Sail.SailEquivMemUFault Aizelin.Sail.SailInvMsMemFault Aizelin.Sail.SailMemUserFault1 Aizelin.Sail.SailMemUserFault2 Aizelin.Sail.SailEquivMemUFault1 Aizelin.Sail.SailEquivMemUFault2 Aizelin.Sail.SailMemUserFaultS Aizelin.Sail.SailMemUserFaultS1 Aizelin.Sail.SailMemUserFaultS2 Aizelin.Sail.SailEquivMemUFaultS4 Aizelin.Sail.SailEquivMemUFaultS1 Aizelin.Sail.SailEquivMemUFaultS2 Aizelin.Sail.SailPmpDenyF Aizelin.Sail.SailFetchDeny Aizelin.Sail.SailEquivFetchFault Aizelin.Sail.SailPmpAllowF Aizelin.Sail.SailFetchOk Aizelin.Sail.SailPmpAllowM Aizelin.Sail.SailFetchOkM Aizelin.Sail.SailFetchLink Aizelin.Sail.SailFetchLinkM Aizelin.Sail.SailFetchLinkU Aizelin.Sail.SailFetchWit Aizelin.Sail.SailStepFrame Aizelin.Sail.SailStepFrameA Aizelin.Sail.SailStepSpec Aizelin.Sail.SailStepSpecRun Aizelin.Sail.SailStepA Aizelin.Sail.SailStepWit Aizelin.Sail.SailStepMinstret Aizelin.Sail.SailStepRunB Aizelin.Sail.SailStepC Aizelin.Sail.SailStepWitC Aizelin.Sail.SailStepB Aizelin.Sail.SailStepWitB Aizelin.Sail.SailStepSpecMem Aizelin.Sail.SailStepLW Aizelin.Sail.SailStepWitD Aizelin.Sail.SailStepSW Aizelin.Sail.SailStepWitE Aizelin.Sail.SailStepUA Aizelin.Sail.SailStepUB Aizelin.Sail.SailStepUC Aizelin.Sail.SailStepLWU Aizelin.Sail.SailStepULW Aizelin.Sail.SailStepUSW Aizelin.Sail.SailStepWitU Aizelin.Sail.SailStepWitU2 Aizelin.Sail.SailStepWitU3 Aizelin.Sail.SailStepLB Aizelin.Sail.SailStepLH Aizelin.Sail.SailStepLBU Aizelin.Sail.SailStepLHU Aizelin.Sail.SailStepSB Aizelin.Sail.SailStepSH Aizelin.Sail.SailStepLdU_LB Aizelin.Sail.SailStepLdU_LH Aizelin.Sail.SailStepLdU_LBU Aizelin.Sail.SailStepLdU_LHU Aizelin.Sail.SailStepULB Aizelin.Sail.SailStepULH Aizelin.Sail.SailStepULBU Aizelin.Sail.SailStepULHU Aizelin.Sail.SailStepUSB Aizelin.Sail.SailStepUSH Aizelin.Sail.SailDecEcall Aizelin.Sail.SailDecEbreak Aizelin.Sail.SailStepMret Aizelin.Sail.SailStepEcall Aizelin.Sail.SailStepUEcall Aizelin.Sail.SailStepSret Aizelin.Sail.SailStepWitT Aizelin.Sail.SailStepEbreak Aizelin.Sail.SailStepWitEb Aizelin.Sail.SailStepTrapDec Aizelin.Sail.SailStepIrq Aizelin.Sail.SailStepWitEc Aizelin.Sail.SailStepWitSret Aizelin.Sail.SailStepTrapDec2 Aizelin.Sail.SailStepIrqU Aizelin.Sail.SailStepWitNM Aizelin.Sail.SailStepWitNU Aizelin.Sail.SailStepWfi Aizelin.Sail.SailStepWitWfi Aizelin.Sail.SailStepWfiU Aizelin.Sail.SailResetWit Aizelin.Sail.SailDecWfi Aizelin.Sail.SailDecSret Aizelin.Sail.SailStepMip Aizelin.Sail.SailStepTry Aizelin.Sail.SailStepWitWfiU Aizelin.Sail.SailStepWfiDec Aizelin.Sail.SailStepCsr Aizelin.Sail.SailInvTblFr Aizelin.Sail.SailStepCsrInst Aizelin.Sail.SailStepCsrI Aizelin.Sail.SailStepCsrImmInst."
  for t in sail_step_csr_M sail_step_csri_M $(for n in 340 341 342 3B0 3B1 3B2 3B3 3A0; do for op in csrrw csrrs csrrc; do printf 'sail_step_%s_%s_M ' $n $op; done; for op in csrrwi csrrsi csrrci; do printf 'sail_step_%s_%s_M ' $op $n; done; printf 'InvM_CSR_%s_reg_fr InvM_CSR_%s_imm_fr ' $n $n; done) frame_RTYPE inv_noncsr inv_pmp inv_ecall inv_ebreak Inv_ecall Inv_ebreak Inv_CSRRW_ro Inv_MRET equiv_CSR_305_reg equiv_CSR_305_imm \
           Inv_CSR_305_reg Inv_CSR_305_imm mpp_discrepancy legalize_mpp_to_user equiv_CSR_300_reg equiv_CSR_300_imm invM_tblM \
           InvM_CSR_300_reg InvM_CSR_300_imm InvM_ecall InvM_ebreak InvM_CSRRW_ro InvM_MRET invM_noncsr \
           InvM_exception InvM_load_fault InvM_store_fault InvM_fetch_fault run_handle_interrupt InvM_interrupt exec_loadw_fault exec_loadh_fault exec_loadb_fault exec_storew_fault exec_storeh_fault exec_storeb_fault exec_fetch_fault pmpCheck_user_deny runm_checked_mem_read4_deny runm_execute_LW_U_deny equiv_LW_U_fault InvM_LW_U_fault runm_execute_LOAD1_U_deny runm_execute_LOAD2_U_deny \
           equiv_LOAD1_U_fault equiv_LB_U_fault equiv_LBU_U_fault InvM_LOAD1_U_fault \
           equiv_LOAD2_U_fault equiv_LH_U_fault equiv_LHU_U_fault InvM_LOAD2_U_fault \
           pmpCheck_user_deny_F runm_fetch_bytes2_deny runm_fetch_U_deny pmpCheck_user_of_pmp_ok_F runm_fetch_bytes2_ok runm_fetch_U_ok pmpCheck_none_machine pmpCheck_machine_of_pmp_ok pmpCheck_machine_aligned runm_fetch_M_ok equiv_fetch_U_fault InvM_fetch_U_fault exec_free_I_csrs exec_free_M_csrs InvM_nop_reg InvM_nop_imm InvM_CSR_3A1_reg InvM_CSR_3A1_imm InvM_CSR_3A2_reg InvM_CSR_3A2_imm InvM_CSR_3A3_reg InvM_CSR_3A3_imm InvM_CSR_3B4_reg InvM_CSR_3B4_imm InvM_CSR_3B5_reg InvM_CSR_3B5_imm InvM_CSR_3B6_reg InvM_CSR_3B6_imm InvM_CSR_3B7_reg InvM_CSR_3B7_imm InvM_CSR_3B8_reg InvM_CSR_3B8_imm InvM_CSR_3B9_reg InvM_CSR_3B9_imm InvM_CSR_3BA_reg InvM_CSR_3BA_imm InvM_CSR_3BB_reg InvM_CSR_3BB_imm InvM_CSR_3BC_reg InvM_CSR_3BC_imm InvM_CSR_3BD_reg InvM_CSR_3BD_imm InvM_CSR_3BE_reg InvM_CSR_3BE_imm InvM_CSR_3BF_reg InvM_CSR_3BF_imm InvM_of_frame_mt InvM_CSR_343_reg InvM_CSR_343_imm InvM_of_frame legalize_mie_lmie InvM_CSR_304_reg InvM_CSR_304_imm InvM_CSR_344_reg InvM_CSR_344_imm InvM_cnt_reg InvM_cnt_imm InvM_CSR_B00_reg InvM_CSR_B00_imm InvM_CSR_B02_reg InvM_CSR_B02_imm InvM_CSR_B80_reg InvM_CSR_B80_imm InvM_CSR_B82_reg InvM_CSR_B82_imm InvM_WFI equiv_LW_P equiv_SW_P InvM_LW_P InvM_SW_P InvM_LW_P2 InvM_SW_P2 ill_all decode_junction_thm InvM_illegal_trap InvM_SRET csr_undef_check InvM_CSR_undef_reg InvM_CSR_undef_imm equiv_LB_P equiv_LBU_P equiv_LH_P equiv_LHU_P equiv_SB_P equiv_SH_P InvM_LB_P InvM_LBU_P InvM_LH_P InvM_LHU_P InvM_SB_P InvM_SH_P InvM_LB_P2 InvM_LBU_P2 InvM_LH_P2 InvM_LHU_P2 InvM_SB_P2 InvM_SH_P2 legalize_misa_coeur InvM_CSR_301_reg InvM_CSR_301_imm InvM_LW_U2 InvM_LB_U2 InvM_LBU_U2 InvM_LH_U2 InvM_LHU_U2 InvM_LW InvM_LW_U InvM_LB_U InvM_LBU_U InvM_LH_U InvM_LHU_U InvM_SW InvM_SW_U InvM_SW_U2 InvM_SB_U InvM_SB_U2 InvM_SH_U InvM_SH_U2 InvM_RTYPE InvM_ITYPE InvM_SHIFTIOP InvM_UTYPE InvM_MUL InvM_DIV InvM_REM InvM_BTYPE InvM_JAL InvM_JALR InvM_CSR_305_reg InvM_CSR_305_imm hi_off_same hi_off_prot_same hi_off_trap hi_off_frame3 hi_off_cfg4 hi_off_csr_res hi_off_csr_res_other hi_off_csr_res_cfg0 \
           inv_core inv_CSR_reg inv_CSR_imm InvM_CSR_340_reg InvM_CSR_340_imm InvM_CSR_341_reg InvM_CSR_341_imm InvM_CSR_342_reg InvM_CSR_342_imm InvM_CSR_3B0_reg InvM_CSR_3B0_imm InvM_CSR_3B1_reg InvM_CSR_3B1_imm InvM_CSR_3B2_reg InvM_CSR_3B2_imm InvM_CSR_3B3_reg InvM_CSR_3B3_imm InvM_CSR_3A0_reg InvM_CSR_3A0_imm \
           runm_execute_SW_U_deny runm_execute_STORE1_U_deny runm_execute_STORE2_U_deny \
           equiv_STORE4_U_fault equiv_Sw_U_fault InvM_STORE4_U_fault \
           equiv_STORE1_U_fault equiv_Sb_U_fault InvM_STORE1_U_fault \
           equiv_STORE2_U_fault equiv_Sh_U_fault InvM_STORE2_U_fault \
           reset_Inv reset_InvM reset_tblM reset_tblV reset_mtvec_mod4 reset_hi_off u_Inv u_InvM u_allow u_deny u_pmp_rel u_hi_off \
           u_pma_16384 u_pma_256 $(python3 "$root/scripts/sail-gen-inv-hpm.py" --names) $(python3 "$root/scripts/sail-gen-inv-ro.py" --names) $(python3 "$root/scripts/sail-gen-inv-cntk.py" --names) $(python3 "$root/scripts/sail-gen-inv-msh.py" --names) $(python3 "$root/scripts/sail-gen-decexec.py" --names) st_wit_InvM s_wit_rel2 wit_decexec_BEQ wit_decexec_JAL wit_decexec_JALR wit_mem_partial_U sail_step_compute_M spec_step_compute run_tail spec_compute_frame step_wit_M sail_step_compute_U sail_step_jump_U sail_step_fence_U sail_step_lw_U sail_step_sw_U step_wit_compute_U runm_lw_explicit_U sail_step_sw_M step_wit_sw_M runm_tail_gen2 dec_SW_ast exec_free_nwfs exec_aprim_s nwfs_sw nwfr_leak_sw sail_step_lw_M step_wit_lw_M runm_lw_explicit runm_tail_gen dec_LW_ast sset_nextPC exec_free_nwfm exec_aprim_m nwfm_lw nwfr_leak_lw sail_step_jump_M step_wit_jump_M dec_jump run_tail_gen nwf_leak_jump jump_hyp_same InvM_decexec_jump spec_step_gen spec_step_gen2 sail_step_fence_M step_wit_fence_M sail_step_mret_M_cond sail_step_ecall_M_cond sail_step_ecall_U_cond sail_step_lb_M sail_step_lh_M sail_step_lbu_M sail_step_lhu_M sail_step_sb_M sail_step_sh_M sail_step_lb_U sail_step_lh_U sail_step_lbu_U sail_step_lhu_U sail_step_sb_U sail_step_sh_U step_wit_fence_U step_wit_jump_U step_wit_lw_U step_wit_sw_U step_wit_mret_M step_wit_ecall_U dec_MRET dec_ECALL sail_step_mret_M sail_step_ecall_M sail_step_ecall_U step_wit_mret_M_ok step_wit_ecall_U_ok dec_EBREAK sail_step_ebreak_M_cond step_wit_ebreak_M sail_step_ebreak_M step_wit_ebreak_M_ok run_find_trigger_none run_match_trigger_before_none try_pre_reduit try_pre_suite no_irq_M_MIE0 step_wit_ecall_M step_wit_ecall_M_ok step_wit_sret_M step_wit_sret_U no_irq_U_mie0 run_tail_wfi sail_step_wfi_M_cond step_wit_wfi_M run_execute_WFI_U InvM_WFI_U sail_step_wfi_U_cond update_mip_zero Hmip_reset Hmip_pu runm_try_step_core try_step_compute_M try_step_wit_M try_step_compute_U try_step_wit_U st_pu_mie dec_WFI dec_SRET sail_step_sret_M sail_step_sret_U run_tail_illegal zext32 sail_step_wfi_M sail_step_wfi_U step_wit_wfi_M_ok step_wit_wfi_U step_wit_lb_M step_wit_lh_M step_wit_lbu_M step_wit_lhu_M step_wit_sb_M step_wit_sh_M step_wit_lb_U step_wit_lh_U step_wit_lbu_U step_wit_lhu_U step_wit_sb_U step_wit_sh_U dec_fence runB_tail spec_fence_exec nwf_leak_fence runm_to_runmB runB_to_runmB minstret_gap pro_true run_pro_val $(python3 "$root/scripts/sail-gen-step-frame.py" --names) fetch_wit_M mrel_F load_F m_pc exec_fetchw fetch_link_M fetch_link_U pmp_ok_sub2 isRVC_false_of_concat memval_split4 lor_shiftl16_mod4 st_m_InvM m_hi_off m_priv m_mprv m_htif m_regions rel_witM wit_decexec_LW_M st_x_InvM mrel0 load0 store_ex rel_wit wit_decexec_LW_U wit_decexec_LB_U wit_decexec_LH_U wit_decexec_LBU_U wit_decexec_LHU_U wit_decexec_SW_U wit_decexec_SB_U wit_decexec_SH_U InvM_illegal_trap_P InvM_SRET_U InvM_FENCE InvM_FENCE_TSO InvM_FENCEI full_LB_P full_LH_P full_LW_P full_LBU_P full_LHU_P full_SB_P full_SH_P full_SW_P; do
    echo "Print Assumptions $t."
  done; } > "$WORK/AssumpInv.v"
rocq c $base -R "$mdl" Riscv -R "$root/proofs/sail" Aizelin.Sail "$WORK/AssumpInv.v" >"$WORK/AssumpInv.log" 2>&1 || die "AssumpInv.v"
test "$(grep -cE '^(Axioms:|Closed under the global context)' "$WORK/AssumpInv.log")" -eq "$(grep -c '^Print Assumptions' "$WORK/AssumpInv.v")" \
  || die "invariants : une impression d'axiomes manque"
for a in $(grep -E '^rv32d\.[A-Za-z0-9_.]* *:' "$WORK/AssumpInv.log" | sed 's/ *:.*//'); do
  grep -qxF "$a" "$root/proofs/sail/axiomes-modele.txt" || die "invariants : axiome $a hors de la liste exacte"
done
badi="$(grep -E '^[A-Za-z_][A-Za-z0-9_.]* *:' "$WORK/AssumpInv.log" | grep -vE '^(Axioms|Warning|Error|File|rv32d\.)' | grep -v 'functional_extensionality_dep' || true)"
test -z "$badi" || die "invariants : axiome inattendu : $badi"
grep -q 'Admitted\|admit' "$WORK/AssumpInv.log" && die "invariants : énoncé admis"
echo "OK : $(grep -c '^Print Assumptions' "$WORK/AssumpInv.v") théorèmes d'invariant, de mtvec et de mstatus (functional_extensionality_dep et fonctions du modèle seulement)"

# --- 5. contre-épreuve : le modèle faussé doit être refusé ----------------------------------------------------
if [ "$MUTANT" = 1 ]; then
  echo "== contre-épreuve (modèle faussé : ADD calcule SUB)"
  mut="$WORK/mutant"; rm -rf "$mut"; mkdir -p "$mut/proofs"
  cp "$mdl"/*.v "$mdl"/*.vo "$mut/"
  python3 "$root/scripts/sail-mutant.py" "$mut/rv32d.v"
  F="-R $lib/stdpp stdpp -R $lib/SailStdpp SailStdpp -R $mut Riscv -w -deprecated,-notation-overridden,-closed-notation-not-level-0"
  ( cd "$mut" && rocq c $F rv32d.v ) >"$WORK/mutant-model.log" 2>&1 || die "compilation du modèle faussé"
  cp "$root"/proofs/sail/SailRun.v "$root"/proofs/sail/SailRegs.v "$root"/proofs/sail/SailExec.v "$mut/proofs/"
  ( cd "$mut/proofs"
    for f in SailRun SailRegs; do
      rocq c $base -R "$mut" Riscv -R . Aizelin.Sail $f.v >/dev/null 2>&1 || die "$f.v du mutant"
    done
    if rocq c $base -R "$mut" Riscv -R . Aizelin.Sail SailExec.v >"$WORK/mutant-exec.log" 2>&1; then
      die "le modèle faussé a été ACCEPTÉ par SailExec.v"
    fi
    grep -q "Unable to unify" "$WORK/mutant-exec.log" && grep -q "add_vec" "$WORK/mutant-exec.log" \
      || die "le modèle faussé est refusé pour une autre raison que l'addition (voir $WORK/mutant-exec.log)" )
  echo "OK : le modèle faussé est refusé :"; grep -m1 -A4 "^Error" "$WORK/mutant-exec.log" | head -6
fi
test "$(empreinte_cache)" = "$(cat "$WORK/.contenu")" || die "le cache (gen/lib/model) a changé pendant le rejeu"
echo "$stamp" > "$WORK/.stamp"
