#!/bin/bash
# Aizelin Lab : le simulateur du Verilog compilé en WebAssembly (lab/sim/sim.js et sim.wasm), pour simuler dans le
# navigateur, sans service local, un programme écrit dans la page.  Même banc de trace que scripts/lab-trace.sh
# (verif/lab/tb_lab.v), même Verilog et même system.v ; Verilator produit le C++, Emscripten le compile.  Le
# module (MODULARIZE, createSim) lit program0..3.hex et écrit la trace dans son système de fichiers en mémoire.
# Variables : CLONE (system.v, défaut ~/risc-v), GEN (défaut $CLONE/hw/rtl/generated-iaddr12), EMSDK (défaut
# ~/ext/emsdk, Emscripten 3.1.61), OUT (défaut ~/lab-wasm), BSC_HOME.
set -e
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CLONE=${CLONE:-$HOME/risc-v}; GEN=${GEN:-$CLONE/hw/rtl/generated-iaddr12}; OUT=${OUT:-$HOME/lab-wasm}
EMSDK=${EMSDK:-$HOME/ext/emsdk}; BSC_HOME="${BSC_HOME:-$HOME/bsc-src/inst}"; lib="$BSC_HOME/lib/Verilog"
source "$EMSDK/emsdk_env.sh" > /dev/null 2>&1
rm -rf "$OUT"; mkdir -p "$OUT"; cd "$OUT"
cp "$root/verif/lab/tb_lab.v" tb_lab.v
python3 "$root/scripts/fix-system-ram.py" "$CLONE/deps/bedrock2/processor/integration/system.v" system.v > /dev/null
echo "==> Verilator (C++)"
verilator --cc --exe --main --timing -Wno-fatal -Wno-lint -Wno-style -Wno-WIDTH -Wno-UNOPTFLAT -Wno-MULTIDRIVEN \
  -Wno-CASEINCOMPLETE --x-assign 0 --x-initial 0 -DSYNTHESIS --top-module tb -Mdir obj -o sim.js \
  tb_lab.v system.v "$GEN/mkTop.v" "$GEN/mkBramInst.v" "$lib/FIFO2.v" "$lib/SizedFIFO.v" "$lib/RegFile.v" > verilator.log 2>&1 \
  || { tail -20 verilator.log; exit 1; }
echo "==> Emscripten (WebAssembly)"
EMFLAGS="-O2 -sMODULARIZE=1 -sEXPORT_NAME=createSim -sINVOKE_RUN=0 -sEXIT_RUNTIME=0 -sALLOW_MEMORY_GROWTH=1 \
  -sENVIRONMENT=web,node -sEXPORTED_RUNTIME_METHODS=FS,callMain -sSTACK_SIZE=4194304"
# VL_IGNORE_UNKNOWN_ARCH : verilatedos.h ne connaît pas wasm32 (pause d'attente active vide, sans fils d'exécution).
# Coroutines de --timing : avec libc++, Verilator 5.020 inclut <experimental/coroutine>, que la libc++
# d'Emscripten n'a plus ; un en-tête de compatibilité renvoie à <coroutine> (C++20).
mkdir -p shim/experimental
cat > shim/experimental/coroutine <<'H'
#pragma once
#include <coroutine>
namespace std { namespace experimental {
  using std::coroutine_handle; using std::coroutine_traits; using std::suspend_always; using std::suspend_never; using std::noop_coroutine;
} }
H
make -C obj -f Vtb.mk -j "${JOBS:-4}" CXX="em++ -DVL_IGNORE_UNKNOWN_ARCH -I$OUT/shim" LINK=em++ AR=emar \
  CFG_CXXFLAGS_STD=-std=c++20 CFG_CXXFLAGS_COROUTINES= OPT_FAST=-O2 OPT_SLOW=-O1 OPT_GLOBAL=-O2 \
  LDFLAGS="$EMFLAGS" LDLIBS= > build.log 2>&1 || { grep -m5 -i "error" build.log; tail -5 build.log; exit 1; }
mkdir -p "$root/lab/sim"
cp obj/sim.js obj/sim.wasm "$root/lab/sim/"
cp "$root/verif/lab/prog/lib.s" "$root/lab/sim/lib.s"
{ echo "Simulateur du Lab en WebAssembly, construit le $(date -u +%Y-%m-%dT%H:%MZ) par scripts/lab-wasm.sh"
  emcc --version | head -1; verilator --version
  sed -n 1p "$GEN/PROVENANCE.txt" 2>/dev/null
  ( cd "$GEN" && sha256sum mkTop.v mkBramInst.v ); sha256sum system.v tb_lab.v
  ( cd "$root/lab/sim" && sha256sum sim.js sim.wasm ); } > "$root/lab/sim/PROVENANCE.txt"
ls -la "$root/lab/sim"
