# Références

**Français** · [English](references.en.md)

## Socle
- Erbsen, Gruetter, Choi, Wood, Chlipala, *Integration Verification across Software and Hardware for a Simple Embedded System*, PLDI 2021. DOI 10.1145/3453483.3454065. Page du projet : https://adam.chlipala.net/papers/LightbulbPLDI21/
- bedrock2 (langage, compilateur vers RISC-V, `processor/`, `end2end/`) : https://github.com/mit-plv/bedrock2
- Évaluation d'artefact du papier : https://github.com/mit-plv/bedrock2/blob/lightbulb_artifact/ArtifactEvaluation.md
- Kami (branche `rv32i`) : https://github.com/mit-plv/kami. À utiliser via la copie vendorée de bedrock2.
- riscv-coq (spec ISA RV32I/RV64I, extensions A et M, issue de la spec Haskell via hs-to-coq) : https://github.com/mit-plv/riscv-coq

## Alternative non retenue pour le CPU
- Kôika (compilateur de circuits vérifié, cœur RV32I 4 étages, pas de preuve d'équivalence ISA fournie) : https://github.com/mit-plv/koika

## Compilateur
- CompCert (3.18 au moment de la rédaction, cible RISC-V, Rocq 9.2) : https://compcert.org/
- Page AbsInt sur RISC-V (RV32I/RV64I, extensions M, F, D, ABI ILP32D/LP64D) : https://absint.com/compcert/risc-v.htm

## Vérification et outils matériel
- riscv-formal (interface RVFI, SymbiYosys) : https://github.com/YosysHQ/riscv-formal
- Sail RISC-V (spec exécutable officielle) : https://github.com/riscv/sail-riscv
- Tests d'architecture : https://github.com/riscv-non-isa/riscv-arch-test
- OSS CAD Suite (Yosys, eqy, SymbiYosys, nextpnr, Verilator…) : https://github.com/YosysHQ/oss-cad-suite-build
- Compilateur Bluespec open source (`bsc`) : https://github.com/B-Lang-org/bsc
- Carte ECP5-5G Evaluation Board (`LFE5UM5G-85F-EVN`, choisie le 2026-10-30 pour l'essai) : https://www.latticesemi.com/Products/DevelopmentBoardsAndKits/ECP5EvaluationBoard ; broches relevées dans la définition de LiteX (https://github.com/litex-hub/litex-boards, `lattice_ecp5_evn.py`) ; programmation par openFPGALoader (https://github.com/trabucayre/openFPGALoader, carte `ecp5_evn`) ; voir [hw/fpga/README.fr.md](../hw/fpga/README.fr.md)
- Carte ULX3S (ECP5, d'abord envisagée) : https://github.com/emard/ulx3s
- OpenLane (flot ASIC open source) : https://github.com/The-OpenROAD-Project/OpenLane

## Pour comparer
- seL4 : micronoyau vérifié, preuve en Isabelle/HOL, y compris RISC-V ; sert de point de repère pour les propriétés à énoncer (intégrité, confidentialité, isolation).
- Situation d'Aizelin par rapport aux travaux existants (Verisoft, lightbulb et suites du MIT, CakeML/Silver, xv6 vérifié avec des agents IA, seL4, CHERIoT-Ibex, Parfait, TickTock) : [etat-de-l-art.md](etat-de-l-art.md).
