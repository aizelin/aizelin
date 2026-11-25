#!/usr/bin/env bash
# Environnement reproductible de la chaîne (Rocq, bedrock2, Kami, bsc, Yosys, CompCert).
# Usage : scripts/repro-env.sh image   construit l'image (podman ou docker) à partir de env/Containerfile
#         scripts/repro-env.sh shell   ouvre un shell dans l'image, dépôt monté dans /work
#         scripts/repro-env.sh check   contrôle court (sans conteneur, sur la machine courante) :
#                                      versions des outils = env/versions.env, puis compilation de
#                                      proofs/kernel/AbsKernel.v et vérification par rocqchk
#         scripts/repro-env.sh check-image   le même contrôle dans l'image
# Le contrôle dure moins d'une minute ; le build complet des preuves reste scripts/kernel-build.sh.
set -euo pipefail
root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
source "$root/env/versions.env"
IMG="${IMG:-aizelin-env:latest}"
ctr() { command -v podman || command -v docker || { echo "ni podman ni docker" >&2; return 1; }; }

check() {
  local bad=0
  eval "$(opam env --switch="${OPAM_SWITCH}")"
  chk() { if [ "$2" = "$3" ]; then echo "ok   $1 $2"; else echo "ÉCART $1 : $2 (attendu $3)"; bad=1; fi; }
  chk ocaml "$(ocamlfind ocamlopt -version)" "$OCAML_VERSION"
  chk rocq-core "$(opam var rocq-core:version)" "$ROCQ_VERSION"
  # BSC_TAG : bsc -v affiche « untagged-g<7 premiers car. du commit> »
  chk bsc "$("${BSC_HOME:-$HOME/bsc-src/inst}/bin/bsc" -v 2>&1 | sed -n 's/.*-g\([0-9a-f]*\) .*/\1/p;q')" "${BSC_REV:0:7}"
  chk yosys "$(yosys -V | awk '{print $2}')" "0.33"
  for t in iverilog verilator nextpnr-ecp5 riscv64-unknown-elf-gcc; do command -v "$t" >/dev/null && echo "ok   $t" || { echo "ABSENT $t"; bad=1; }; done
  local w; w="$(mktemp -d)"; trap 'rm -rf "$w"' RETURN
  cp "$root/proofs/kernel/AbsKernel.v" "$w/"
  ( cd "$w" && rocq c -Q . '' AbsKernel.v 2>&1 | grep -v '^Warning\|deprecated\|^$' || true
    test -f AbsKernel.vo && echo "ok   compilation AbsKernel"
    rocqchk -Q . '' AbsKernel 2>&1 | tail -n 3 )
  [ "$bad" = 0 ] && echo "REPRO-ENV: OK" || { echo "REPRO-ENV: ÉCARTS"; return 1; }
}

case "${1:-check}" in
  image)       cd "$root" && "$(ctr)" build -f env/Containerfile -t "$IMG" . ;;
  shell)       "$(ctr)" run --rm -it -v "$root:/work" "$IMG" bash ;;
  check)       check ;;
  check-image) "$(ctr)" run --rm -v "$root:/work" "$IMG" bash scripts/repro-env.sh check ;;
  *) sed -n 2,9p "$0"; exit 2 ;;
esac
