# Squelette : chaque cible dit à quel jalon elle sera câblée (voir PLAN.md).
# À exécuter sous WSL (Ubuntu 24.04), pas sous PowerShell.

.DEFAULT_GOAL := help
.PHONY: help setup check proofs hw synth sim sw clean

help:
	@echo "Cibles :"
	@echo "  setup   installe l'environnement (env/setup-ubuntu.sh)          [J0]"
	@echo "  check   contrôles de cohérence du dossier (disponible)"
	@echo "  proofs  compile les preuves Rocq (proofs/, deps/bedrock2)       [J0/J3+]"
	@echo "  hw      génère le Verilog depuis Kami                           [J1]"
	@echo "  synth   Yosys + équivalence RTL/netlist + nextpnr               [J2]"
	@echo "  sim     simulation RTL et gate-level (Verilator)                [J1/J2]"
	@echo "  sw      construit noyau (bedrock2) et programmes (CompCert)     [J5/J6]"
	@echo "  clean   supprime les artefacts de build"

setup:
	bash env/setup-ubuntu.sh

check:
	bash -n env/setup-ubuntu.sh
	@test -f env/versions.env || (echo "env/versions.env manquant" && exit 1)
	@for f in README.md PLAN.md docs/tcb.md docs/architecture.md docs/gap-analysis.md; do \
	  test -f $$f || (echo "manquant: $$f" && exit 1); \
	done
	@echo "check: OK"

proofs:
	@echo "TODO(J0): make -C deps/bedrock2 ; puis J3+ : preuves de proofs/"
	@exit 1

hw:
	@echo "TODO(J1): extraction Kami -> Bluespec -> bsc -> hw/rtl/generated/"
	@exit 1

synth:
	@echo "TODO(J2): scripts de hw/synth/ (yosys, eqy, nextpnr-ecp5)"
	@exit 1

sim:
	@echo "TODO(J1/J2): verilator sur hw/rtl/ puis sur la netlist"
	@exit 1

sw:
	@echo "TODO(J5/J6): sw/kernel (bedrock2) et sw/user (CompCert)"
	@exit 1

clean:
	find . -path ./deps -prune -o \( -name '*.vo' -o -name '*.vos' -o -name '*.vok' -o -name '*.glob' \) -print -delete
	rm -rf hw/rtl/generated hw/synth/out hw/fpga/out
