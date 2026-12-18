# Points d'entrée de l'installation et du contrôle de cohérence. Les autres étapes (noyau, matériel, synthèse,
# simulation) se lancent par leurs scripts : voir README.fr.md (Utilisation) et scripts/.
# À exécuter sous WSL (Ubuntu 24.04), pas sous PowerShell.

.DEFAULT_GOAL := help
.PHONY: help setup check proofs clean

help:
	@echo "Cibles :"
	@echo "  setup   installe l'environnement (env/setup-ubuntu.sh)"
	@echo "  check   contrôles de cohérence du dossier"
	@echo "  proofs  compile bedrock2 + archive les axiomes (scripts/j0-build.sh)"
	@echo "  clean   supprime les artefacts de build"
	@echo "Le noyau, le Verilog, la synthèse et la simulation : voir README.fr.md (Utilisation) et scripts/."

setup:
	bash env/setup-ubuntu.sh

check:
	bash -n env/setup-ubuntu.sh
	bash -n scripts/j0-build.sh
	@test -f env/versions.env || (echo "env/versions.env manquant" && exit 1)
	@. env/versions.env; for v in OCAML_VERSION ROCQ_VERSION BEDROCK2_REV COMPCERT_REV; do \
	  eval "val=\$$$$v"; test -n "$$val" || (echo "$$v vide dans env/versions.env" && exit 1); \
	done
	@. env/versions.env; test "$$(git ls-files -s deps/bedrock2 | cut -d' ' -f2)" = "$$BEDROCK2_REV" \
	  || (echo "deps/bedrock2 (sous-module) différent de BEDROCK2_REV" && exit 1)
	@for f in README.fr.md PLAN.fr.md docs/tcb.md docs/architecture.md docs/gap-analysis.md; do \
	  test -f $$f || (echo "manquant: $$f" && exit 1); \
	done
	@echo "check: OK"

proofs:
	bash scripts/j0-build.sh

clean:
	find . -path ./deps -prune -o \( -name '*.vo' -o -name '*.vos' -o -name '*.vok' -o -name '*.glob' \) -print -delete
	rm -rf hw/rtl/generated hw/synth/out hw/fpga/out
