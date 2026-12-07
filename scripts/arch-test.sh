#!/usr/bin/env bash
# J2 : tests d'architecture RISC-V (riscv-arch-test 3.9.1, RV32I et RV32M) sur le RTL régénéré,
# avec QEMU (qemu-system-riscv32) comme modèle de référence indépendant.
# Les références de signature ne sont plus fournies dans cette version du dépôt : chaque test est
# donc exécuté deux fois, sur le RTL (Verilator) et sur QEMU, et les signatures sont comparées.
#
# Limites propres à ce cœur (le test est ignoré et listé comme tel) :
#  - mémoire programme de 2^IADDR mots (1024 pour la démo ; ces tests, de 13 Ko environ, exigent le
#    Verilog régénéré avec IADDR=12 : GEN_OUT=hw/rtl/generated-iaddr12 IADDR=12 scripts/regen-verilog.sh,
#    puis GEN=hw/rtl/generated-iaddr12 CODE_LIMIT=16384 scripts/arch-test.sh) ;
#  - accès non alignés : seulement avec MISALIGN=1 (traps de cause 0 depuis J3b/A2.2).
#  fence (fence-01) est testé depuis misa-fence : un nop dans le matériel et dans la spécification.
#
# Pour les tests de branchement (225 Ko de code) : IADDR=16 (256 Ko de code), LGSZW=17 (512 Ko de RAM) :
#   GEN_OUT=hw/rtl/generated-iaddr16 IADDR=16 scripts/regen-verilog.sh
#   GEN=hw/rtl/generated-iaddr16 CODE_LIMIT=262144 IMG_LIMIT=524288 LGSZW=17 CYCLES=3000000 scripts/arch-test.sh beq
# Usage : ARCH_TEST=~/arch/riscv-arch-test scripts/arch-test.sh [motif]   (motif : filtre sur le nom)
# Prérequis : riscv64-unknown-elf-gcc, qemu-system-riscv32, scripts/regen-verilog.sh déjà fait.
# EXTS : suites de rv32i_m à parcourir (défaut « I M » ; « privilege » pour ecall, ebreak et désalignements, avec
#   MISALIGN=1 pour garder les tests de désalignement).  Les définitions « def X=True » de RVTEST_CASE sont passées
#   en -D, comme le fait le cadre officiel (rvtest_mtrap_routine : gestionnaire de trap d'arch_test.h).
# QEMU_CPU : défaut « rv32,c=false,h=false », comme le cœur : sans C, une cible de saut alignée sur 2 octets lève la
#   cause 0 ; sans H (QEMU 8.2 l'active par défaut), car le gestionnaire d'arch_test.h lit le bit H de misa pour
#   choisir la largeur de la signature des traps (le cœur lit misa = 0x40101100, H à 0, depuis misa-fence) ; pour les
#   tests EXTRA, « rv32,c=false,h=false,s=false » (sans mode S, comme le cœur : QEMU exécuterait sret).
# SPEC_RUN : chemin du pilote verif/spec/spec_run.ml (construit par scripts/spec-check.sh dans CLONE/tmp/spec) ;
#   chaque test est alors exécuté une troisième fois, par la spécification des théorèmes extraite de Coq, sur la même
#   image que le matériel, et sa signature est comparée à celles de QEMU et du matériel (docs/spec-executable.md) ;
#   écart seulement si elle diffère des deux.
# SAIL : chemin de sail_riscv_sim (modèle officiel sail-riscv, voir docs/spec-sail.md) ; chaque test est aussi exécuté
#   par Sail sur le binaire du matériel (lié à l'adresse 0), avec la configuration du cœur produite par
#   scripts/sail-config.py (SAIL_CONFIG : fichier déjà produit, sinon fabriqué dans tmp/arch-test), arrêt sur la
#   boucle de fin (arch_halt_loop) ; sa signature est comparée à celles de QEMU, du matériel et de la spécification.
# EXTRA : fichiers .S supplémentaires au format des tests (macros RVMODEL_*), exécutés après les suites
#   (verif/sail/ecarts-isa.S : catalogue des écarts du cœur à l'ISA, avec EXTS="" pour ne lancer que lui).
set -uo pipefail

root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
ARCH_TEST="${ARCH_TEST:-$HOME/arch/riscv-arch-test}"
suite="$ARCH_TEST/riscv-test-suite"
pat="${1:-}"
BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"
lib="$BSC_HOME/lib/Verilog"
gen="${GEN:-$root/hw/rtl/generated}"
integ="$root/deps/bedrock2/processor/integration"
h="$root/verif/arch-test"
w="$root/tmp/arch-test"; rm -rf "$w"; mkdir -p "$w/hw" "$w/qemu" "$w/obj"
cc=riscv64-unknown-elf-gcc

[ -d "$suite" ] || { echo "riscv-arch-test absent : $ARCH_TEST (git clone --branch 3.9.1)" >&2; exit 1; }

# "modèles" : le test fait #include "model_test.h"
cp "$h/model_common.h" "$w/hw/"; cp "$h/model_test_hw.h" "$w/hw/model_test.h"
cp "$h/model_common.h" "$w/qemu/"; cp "$h/model_test_qemu.h" "$w/qemu/model_test.h"

# simulateur du système complet (RAM de system.v corrigée, T13)
cp "$h/tb.v" "$w/tb.v"
python3 "$root/scripts/fix-system-ram.py" "$integ/system.v" "$w/system.v" > /dev/null
# taille de la RAM : 2^LGSZW mots (14 = 64 Kio depuis le jalon 6b)
sed -i "s/parameter integer LGSZW = [0-9]*;/parameter integer LGSZW = ${LGSZW:-14};/" "$w/system.v"
( cd "$w" && verilator --binary --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT \
    -Wno-MULTIDRIVEN -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -DSYNTHESIS -j "${JOBS:-6}" \
    --top-module tb -Mdir obj -o sim tb.v system.v "$gen/mkTop.v" "$gen/mkBramInst.v" \
    "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > build.log 2>&1 ) || { tail -20 "$w/build.log"; exit 1; }

cflags="-march=rv32im_zicsr -mabi=ilp32 -static -mcmodel=medany -fvisibility=hidden -nostdlib -nostartfiles \
  -DTEST_CASE_1=True -DXLEN=32 -I$suite/env"
ok=0; bad=0; skip=0
declare -a skipped badlist
run_one() {
  local ext="$1" src="$2" name; name="$(basename "$src" .S)"
  # hors périmètre du cœur
  # (MISALIGN=1 : garder les tests de désalignement de la suite privilege, traps de cause 0 depuis J3b/A2.2)
  case "$name" in
    misalign*) if [ "${MISALIGN:-0}" != 1 ]; then skipped+=("$ext/$name (hors périmètre : désalignement)"); skip=$((skip+1)); return; fi;;
  esac
  local d="$w/$ext-$name"; mkdir -p "$d"
  # définitions demandées par le test (« def X=True » de RVTEST_CASE, que le cadre officiel passe en -D) :
  # rvtest_mtrap_routine pour la suite privilege (gestionnaire de trap d'arch_test.h)
  local defs; defs=$(grep -o 'def [A-Za-z_0-9]*=True' "$src" | sed 's/^def /-D/' | sort -u | tr '\n' ' ')
  $cc $cflags $defs -I"$w/hw" -T "$h/link_hw.ld" "$src" -o "$d/hw.elf" 2> "$d/cc.log" || { echo "$ext/$name : compilation échouée"; cat "$d/cc.log" | head -5; bad=$((bad+1)); badlist+=("$ext/$name (compilation)"); return; }
  local tsize; tsize=$(riscv64-unknown-elf-size -A "$d/hw.elf" | awk '/^\.text/ {s+=$2} END {print s+0}')
  if [ "$tsize" -gt "${CODE_LIMIT:-4096}" ]; then skipped+=("$ext/$name (code de $tsize octets > ${CODE_LIMIT:-4096})"); skip=$((skip+1)); return; fi
  riscv64-unknown-elf-objcopy -O binary "$d/hw.elf" "$d/hw.bin"
  local sb se; sb=$(riscv64-unknown-elf-nm "$d/hw.elf" | awk '$3=="begin_signature"{print $1}'); se=$(riscv64-unknown-elf-nm "$d/hw.elf" | awk '$3=="end_signature"{print $1}')
  local isize; isize=$(stat -c %s "$d/hw.bin")
  if [ "$isize" -gt "${IMG_LIMIT:-32768}" ]; then skipped+=("$ext/$name (image de $isize octets > ${IMG_LIMIT:-32768})"); skip=$((skip+1)); return; fi
  python3 - "$d" <<'PY'
import sys
d = sys.argv[1]
b = open(d + "/hw.bin", "rb").read()
b += b"\0" * ((-len(b)) % 4)
for k in range(4):
    with open(f"{d}/program{k}.hex", "w") as f:
        for i in range(0, len(b), 4):
            f.write(f"{b[i + k]:02x}\n")
PY
  local lo=$((16#$sb / 4)) hi=$((16#$se / 4))
  ( cd "$d" && "$w/obj/sim" +lo=$lo +hi=$hi +cycles=${CYCLES:-150000} 2>&1 | grep '^S ' | cut -c3- > hw.sig )
  # QEMU
  $cc $cflags $defs -I"$w/qemu" -T "$h/link_qemu.ld" "$src" -o "$d/qemu.elf" 2>> "$d/cc.log" || { echo "$ext/$name : compilation QEMU échouée"; bad=$((bad+1)); badlist+=("$ext/$name (compilation qemu)"); return; }
  # catalogue (EXTRA) : QEMU aussi sans mode S, sinon il exécute sret (isa-conf2, cas 55 de verif/sail/ecarts-isa.S)
  local qcpu="${QEMU_CPU:-rv32,c=false,h=false}"
  [ "$ext" = aizelin ] && qcpu="${QEMU_CPU:-rv32,c=false,h=false,s=false}"
  timeout 60 qemu-system-riscv32 -machine virt -cpu "$qcpu" -nographic -bios none -kernel "$d/qemu.elf" -m 16M \
      -serial stdio -monitor none -display none 2> "$d/qemu.err" | tr -d '\r' | grep -E '^[0-9a-f]{8}$' > "$d/qemu.sig"
  if [ ! -s "$d/qemu.sig" ]; then echo "$ext/$name : QEMU n'a pas produit de signature"; bad=$((bad+1)); badlist+=("$ext/$name (qemu muet)"); return; fi
  # spécification exécutable (SPEC_RUN, construit par scripts/spec-check.sh) : même image que le matériel
  # Comparée à QEMU et au matériel : quand l'ISA laisse le choix à l'implémentation (accès mal alignés exécutés ou
  # refusés), la spécification peut suivre le matériel et non QEMU ; c'est un écart seulement si elle diffère des deux.
  local spec=""
  if [ -n "${SPEC_RUN:-}" ]; then
    local sq=0 sh=0
    if "$SPEC_RUN" "$d/hw.bin" "$sb" "$se" > "$d/spec.sig" 2> "$d/spec.err"; then
      diff -q "$d/spec.sig" "$d/qemu.sig" > /dev/null && sq=1
      diff -q "$d/spec.sig" "$d/hw.sig" > /dev/null && sh=1
    fi
    local steps; steps=$(grep -o 'après [0-9]* pas' "$d/spec.err")
    if [ $sq = 1 ]; then
      spec_ok=$((spec_ok+1)); spec=" ; spécification = QEMU$([ $sh = 1 ] && echo ' = matériel') ($steps)"
    elif [ $sh = 1 ]; then
      spec_hw=$((spec_hw+1)); spec_hwlist+=("$ext/$name"); spec=" ; spécification = matériel ≠ QEMU ($steps)"
    else
      spec_bad=$((spec_bad+1)); spec_badlist+=("$ext/$name : $(tail -1 "$d/spec.err")")
      spec=" ; SPÉCIFICATION DIFFÉRENTE de QEMU et du matériel ($(diff "$d/spec.sig" "$d/qemu.sig" | grep -c '^<') mots ≠ QEMU ; $(tail -1 "$d/spec.err"))"
    fi
  fi
  # modèle officiel Sail (SAIL), sur le binaire du matériel
  local sail=""
  if [ -n "${SAIL:-}" ]; then
    local halt; halt=$(riscv64-unknown-elf-nm "$d/hw.elf" | awk '$3=="arch_halt_loop"{print $1}')
    timeout 120 "$SAIL" --config "$sail_cfg" --stop-at-pc "0x$halt" --test-signature "$d/sail.sig" "$d/hw.elf" > "$d/sail.log" 2>&1
    local same=()
    diff -q "$d/sail.sig" "$d/qemu.sig" > /dev/null 2>&1 && same+=("QEMU")
    diff -q "$d/sail.sig" "$d/hw.sig" > /dev/null 2>&1 && same+=("matériel")
    [ -n "${SPEC_RUN:-}" ] && diff -q "$d/sail.sig" "$d/spec.sig" > /dev/null 2>&1 && same+=("spécification")
    if [ ${#same[@]} -eq 0 ]; then
      sail_bad=$((sail_bad+1)); sail_badlist+=("$ext/$name"); sail=" ; SAIL DIFFÉRENT de tous"
    else
      sail_n=$((sail_n+1)); sail=" ; Sail = $(IFS=,; echo "${same[*]}" | sed 's/,/ = /g')"
      [[ " ${same[*]} " == *" matériel "* ]] && sail_hw=$((sail_hw+1))
      [[ " ${same[*]} " == *" spécification "* ]] && sail_spec=$((sail_spec+1))
      [[ " ${same[*]} " == *" QEMU "* ]] || sail_noq+=("$ext/$name")
    fi
  fi
  if diff -q "$d/hw.sig" "$d/qemu.sig" > /dev/null; then
    ok=$((ok+1)); echo "OK   $ext/$name ($(wc -l < "$d/qemu.sig") mots)$spec$sail"
  else
    bad=$((bad+1)); badlist+=("$ext/$name"); echo "DIFF $ext/$name ($(diff "$d/hw.sig" "$d/qemu.sig" | grep -c '^<') mots différents)$spec$sail"
  fi
}

sail_n=0; sail_bad=0; sail_hw=0; sail_spec=0; declare -a sail_badlist sail_noq
if [ -n "${SAIL:-}" ]; then
  sail_cfg="${SAIL_CONFIG:-}"
  if [ -z "$sail_cfg" ]; then
    sail_cfg="$w/sail-aizelin.json"
    "$SAIL" --rv32 --print-default-config > "$w/sail-default.json" 2>&1 \
      && python3 "$root/scripts/sail-config.py" "$w/sail-default.json" "$sail_cfg" > /dev/null || { echo "configuration Sail impossible" >&2; exit 1; }
  fi
  "$SAIL" --config "$sail_cfg" --validate-config > /dev/null 2>&1 || { echo "configuration Sail invalide : $sail_cfg" >&2; exit 1; }
  echo "Sail : $("$SAIL" --version 2>&1 | tail -1), $("$SAIL" --config "$sail_cfg" --print-isa-string 2>&1 | tail -1)"
fi
spec_ok=0; spec_bad=0; spec_hw=0; declare -a spec_badlist spec_hwlist
for ext in ${EXTS-I M}; do
  for src in "$suite/rv32i_m/$ext/src/"*.S; do
    [ -n "$pat" ] && [[ "$(basename "$src")" != *$pat* ]] && continue
    run_one "$ext" "$src"
  done
done
# EXTRA : tests écrits ici, au même format (par exemple verif/sail/ecarts-isa.S, docs/spec-sail.md)
for src in ${EXTRA:-}; do run_one aizelin "$(cd "$(dirname "$src")" && pwd)/$(basename "$src")"; done
echo "bilan : $ok identiques à QEMU, $bad en échec, $skip ignorés"
[ -n "${SPEC_RUN:-}" ] && echo "spécification exécutable : $spec_ok signatures identiques à QEMU, $spec_hw identiques au matériel seulement, $spec_bad différentes des deux"
[ -n "${SAIL:-}" ] && echo "Sail : $sail_n signatures égales à au moins une autre (dont $sail_hw au matériel, $sail_spec à la spécification), $sail_bad différentes de toutes"
for s in "${sail_noq[@]:-}"; do [ -n "$s" ] && echo "  Sail ≠ QEMU : $s"; done
for s in "${sail_badlist[@]:-}"; do [ -n "$s" ] && echo "  SAIL : $s"; done
for s in "${skipped[@]:-}"; do [ -n "$s" ] && echo "  ignoré : $s"; done
for s in "${badlist[@]:-}"; do [ -n "$s" ] && echo "  ÉCHEC : $s"; done
for s in "${spec_hwlist[@]:-}"; do [ -n "$s" ] && echo "  spécification = matériel ≠ QEMU : $s"; done
for s in "${spec_badlist[@]:-}"; do [ -n "$s" ] && echo "  SPÉCIFICATION : $s"; done
[ "$bad" -eq 0 ] && [ "$spec_bad" -eq 0 ] && [ "$sail_bad" -eq 0 ]
