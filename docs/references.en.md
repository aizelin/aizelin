# References

[Français](references.md) · **English** — translation of the French document, which remains the reference.

## Foundation
- Erbsen, Gruetter, Choi, Wood, Chlipala, *Integration Verification across Software and Hardware for a Simple Embedded System*, PLDI 2021. DOI 10.1145/3453483.3454065. Project page: https://adam.chlipala.net/papers/LightbulbPLDI21/
- bedrock2 (language, compiler to RISC-V, `processor/`, `end2end/`): https://github.com/mit-plv/bedrock2
- The paper's artifact evaluation: https://github.com/mit-plv/bedrock2/blob/lightbulb_artifact/ArtifactEvaluation.md
- Kami (branch `rv32i`): https://github.com/mit-plv/kami. To be used through bedrock2's vendored copy.
- riscv-coq (ISA spec RV32I/RV64I, A and M extensions, derived from the Haskell spec through hs-to-coq): https://github.com/mit-plv/riscv-coq

## Alternative not kept for the CPU
- Kôika (verified circuit compiler, 4-stage RV32I core, no ISA equivalence proof provided): https://github.com/mit-plv/koika

## Compiler
- CompCert (3.18 at the time of writing, RISC-V target, Rocq 9.2): https://compcert.org/
- AbsInt's page on RISC-V (RV32I/RV64I, M, F, D extensions, ILP32D/LP64D ABI): https://absint.com/compcert/risc-v.htm

## Verification and hardware tools
- riscv-formal (RVFI interface, SymbiYosys): https://github.com/YosysHQ/riscv-formal
- Sail RISC-V (official executable specification): https://github.com/riscv/sail-riscv
- Architecture tests: https://github.com/riscv-non-isa/riscv-arch-test
- OSS CAD Suite (Yosys, eqy, SymbiYosys, nextpnr, Verilator…): https://github.com/YosysHQ/oss-cad-suite-build
- Open-source Bluespec compiler (`bsc`): https://github.com/B-Lang-org/bsc
- ECP5-5G Evaluation Board (`LFE5UM5G-85F-EVN`, chosen on 2026-10-30 for the test): https://www.latticesemi.com/Products/DevelopmentBoardsAndKits/ECP5EvaluationBoard; pins taken from LiteX's definition (https://github.com/litex-hub/litex-boards, `lattice_ecp5_evn.py`); programming with openFPGALoader (https://github.com/trabucayre/openFPGALoader, board `ecp5_evn`); see [hw/fpga/README.md](../hw/fpga/README.en.md)
- ULX3S board (ECP5, first considered): https://github.com/emard/ulx3s
- OpenLane (open-source ASIC flow): https://github.com/The-OpenROAD-Project/OpenLane

## For comparison
- seL4: verified microkernel, proof in Isabelle/HOL, including RISC-V; a landmark for the properties to state (integrity, confidentiality, isolation).
- Where Aizelin stands with respect to existing work (Verisoft, MIT's lightbulb and follow-ups, CakeML/Silver, xv6 verified with AI agents, seL4, CHERIoT-Ibex, Parfait, TickTock): [etat-de-l-art.en.md](etat-de-l-art.en.md).
