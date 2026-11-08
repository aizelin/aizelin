<div align="center">

# Aizelin

[Français](README.md) · **English**

**A RISC-V computer whose processor, kernel and programs are proven correct in Rocq,<br/>with everything the proof does not cover written down in black and white.**

![RISC-V RV32IM Zicsr](https://img.shields.io/badge/RISC--V-RV32IM__Zicsr-283272)
![Rocq 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![Axioms: 3 standard](https://img.shields.io/badge/axioms-3%20standard-2e7d32)
![Admitted: 0](https://img.shields.io/badge/admitted%20lemmas-0-2e7d32)
![FPGA ECP5](https://img.shields.io/badge/FPGA-ECP5--85k-555555)
![ASIC sky130 (study)](https://img.shields.io/badge/ASIC-sky130%20(study)-555555)

[The theorem](#the-theorem) · [The chain](#the-chain-layer-by-layer) · [Numbers](#in-numbers) · [Getting started](#getting-started) · [Aizelin Lab](#aizelin-lab) · [Documentation](#documentation) · [Status](#status-and-next-steps)

</div>

---

A test shows that a bug was not found; a proof shows that it does not exist, within its assumptions. Aizelin carries this idea through a whole stack: a **pipelined RISC-V processor** described in Kami and proven to conform to the ISA specification, a **microkernel** written in bedrock2 and proven against an abstract specification, **two C programs** compiled by CompCert whose machine code is proven safe, and the **real image** that puts them together, proven byte by byte from power-on. The processor is then extracted to Verilog, synthesized for an ECP5 FPGA and studied as an ASIC in sky130.

What is not proven (tools, hand-written specifications, physics) is listed in the **trusted base**, [docs/tcb-full.en.md](docs/tcb-full.en.md). That is the project's rule: a gap stays listed as long as it is not closed, and "verified end to end" is never written without citing its axioms.

## Who is it for?

- **Verification researchers and students**: a complete stack, from Verilog to a C program, with readable statements, one `Print Assumptions` per result and a trusted base that says what is missing. Starting point: [docs/rapport-aizelin.en.md](docs/rapport-aizelin.en.md).
- **Hardware designers**: a pipelined RISC-V core whose Verilog replays in simulation, at gate level and on FPGA, and whose fidelity to the proof is checked rule by rule.
- **The curious**: [Aizelin Lab](#aizelin-lab) shows the processor at work, with nothing to install.

## The theorem

> **From power-on, with the real image in memory, every execution of the pipelined processor is that of a safe system: no process writes into the other's memory, the output port only receives a prefix of "Hello from CompCert" repeated, and every execution extends to one that writes as many characters as desired.**

| Rocq statement | What it says |
|---|---|
| `KHw.hw_system` | every trace of the Kami processor `p4mm` from reset is the log of a machine satisfying the system invariant |
| `KHwIso.hw_system_iso` | in every phase, no process writes into the other's RAM |
| `KHwOut.hw_output` | port 0x1001200c only receives a prefix of the repeated message, nothing else |
| `KHwProg.p4mm_output_progress` | every trace extends to a trace that writes at least `n` characters, for every `n` |
| `KFinalC.system_from_reset_C` | software part: from reset, every execution goes through `boot.s` and chains as many complete phases as desired |

**Axioms**: `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`, Rocq's three standard axioms; no admitted lemma. Full statement, invariants and assumptions: [docs/j8-theoreme-final.en.md](docs/j8-theoreme-final.en.md).

## The chain, layer by layer

```mermaid
flowchart TB
  U["C programs<br/>producer · consumer"] -->|"CompCert, machine code proven safe"| IMG
  K["Microkernel<br/>bedrock2"] -->|"proven bedrock2 compiler"| IMG
  IMG["RV32IM image<br/>boot.s · kernel · programs"] -->|"proven byte by byte"| SPEC
  SPEC["Specification<br/>riscv-coq + privileged"] -.->|"proven refinement"| CPU
  CPU["Pipelined processor<br/>Kami p4mm"] -->|"extraction · bsc (T3, mitigated)"| RTL
  RTL["Verilog<br/>mkTop.v · system.v"] -->|"Yosys (T4, mitigated)"| NET
  NET["ECP5 netlist<br/>≈ 50,000 LUT4"] -->|"nextpnr (T5)"| FPGA["ECP5 FPGA<br/>board to be received"]
```

| Layer | Guarantee | How | Still assumed |
|---|---|---|---|
| User programs | **proven** on the machine code | `user_UT`: every U-mode execution ends in one of the four `ecall`s, with the expected registers and memory | the meaning of the C: CompCert's semantics is not related to riscv-coq (T7–T9) |
| Microkernel | **proven** | bedrock2 against `AbsKernel.step`, `compiler_correct`, safety `KSafe`, isolation | the abstract specification itself |
| Image and boot | **proven** | on the real bytes of `program0..3.hex` (`KImageHex2`) | the `.hex` → Rocq transcription, checked by a script |
| ISA specification | assumed, **cross-checked** | riscv-coq and a privileged specification written here; same results as the official Sail model on 55 tests and 1,000 programs | T2; `mcycle`/`minstret` read as 0 |
| Kami processor | **proven** | refinement of the 4-stage pipeline, T-priv (traps, CSRs, PMP), progress (T14) | Rocq's kernel (T1) |
| Generated Verilog | **mitigated** | the 24 rules of `mkTop.v` checked one by one against Kami (SymbiYosys) on references whose structure is proven in Rocq; `bsc`'s scheduler verified; every stage checked against the ISA | `bsc`, Yosys, the SystemVerilog semantics of the printed text, the printing of `assign` lines, ports and constants (T3) |
| Peripherals | **mitigated** | `system.v` (RAM, CLINT, UART, decoding) verified with SymbiYosys, composed with `mkTop.v` | Kami's `iom`/`mm` modules are not extracted (T6) |
| Gate netlist | **mitigated** | same behaviour as the RTL in simulation; equivalence bounded at 140 cycles | Yosys: no unbounded equivalence (T4) |
| FPGA, silicon | assumed | place and route and bitstream done | nextpnr, the bitstream, the chip, the clock (T5, T10); no board test |

## In numbers

| | |
|---|---|
| Processor | RV32I + M + Zicsr, 4-stage pipeline, M and U modes, precise traps, timer interrupt, 4-entry PMP (data and fetch) |
| ECP5-85k FPGA | ≈ 50,000 LUT4 (≈ 60 %), 5.8 MHz; gate-level simulation identical to the RTL |
| sky130 ASIC (study) | 5.83 mm², 7.3 MHz at the typical corner, clean KLayout DRC, matching lightweight LVS |
| Conformance | riscv-arch-test (I, M, `privilege`): 55/55 identical to Sail, 54/55 to QEMU (the 55th differs only by an absolute address) |
| Co-simulation | 1,100 random programs (CSRs, traps, interrupts, U mode, PMP) replayed with no discrepancy against the specification extracted from the theorems |
| Software | microkernel (processes, message queues, round robin) and two C programs in U mode under PMP |
| Reproduction | from scratch, bedrock2 included: 2 h 53 on 6 cores (2026-11-07); every step checked from a fresh clone |

## Getting started

**Watch the processor at work, without building anything** (Python 3 only):

```bash
python3 -m http.server 8765 --directory lab
```

then open `http://localhost:8765/#en` ([Aizelin Lab](lab/README.en.md)).

**Replay the proofs** (Linux or WSL2, Ubuntu 24.04, about 3 h the first time):

```bash
bash env/setup-ubuntu.sh            # OCaml, Rocq 9.2 and tools, versions from env/versions.env
bash scripts/j0-build.sh            # patches, bedrock2, Kami, processor; prints the foundation's axioms
bash scripts/kernel-build.sh        # kernel, image, final theorem; one Print Assumptions per result
```

Clone under WSL's ext4, not under `/mnt/c` (far too slow): [docs/setup-wsl.en.md](docs/setup-wsl.en.md).

**Hardware and tests**: `scripts/regen-verilog.sh` (Verilog), `scripts/demo.sh` (image, checks, demo simulation), `scripts/rv32i-random.sh` (differential tests), `scripts/arch-test.sh` (riscv-arch-test), `scripts/formal-system.sh` (SymbiYosys proofs of `system.v` and `mkTop.v`), `scripts/spec-check.sh` (replay against the extracted specification).

## Aizelin Lab

A local web page, in French and English, that replays a real execution of the Verilog: a 3D ECP5 board whose every component explains itself, the processor whose blocks light up cycle by cycle, an instruction followed from memory to the terminal, and a descent down to the silicon on the FPGA's real placement. In detailed mode: pipeline, registers, memory, kernel system calls, a security mode where the PMP refuses an access, and for every event the Rocq statements that cover it. Pick the verified image, one of eight bare programs, or your own, assembled and simulated in the browser (Verilog compiled to WebAssembly). Every trace provided is replayed with no discrepancy against the specification and against Sail. → [lab/README.en.md](lab/README.en.md)

## Documentation

| To… | Read |
|---|---|
| understand the project in twenty minutes | [docs/rapport-aizelin.en.md](docs/rapport-aizelin.en.md) |
| know exactly what is assumed | [docs/tcb-full.en.md](docs/tcb-full.en.md) |
| the final theorem, its invariants and its reproduction | [docs/j8-theoreme-final.en.md](docs/j8-theoreme-final.en.md) |
| the architecture of the stack | [docs/architecture.en.md](docs/architecture.en.md) |
| the roadmap, deviations from the plan and the outcome | [PLAN.en.md](PLAN.en.md) |
| the structuring decisions | [docs/decisions/](docs/decisions/) |
| how it relates to existing work | [docs/etat-de-l-art.en.md](docs/etat-de-l-art.en.md) |
| everything else, by topic | [docs/README.en.md](docs/README.en.md) |

## Repository layout

```
proofs/    Rocq proofs added by the project
  priv/      privileged specification, T-priv, pipeline progress (inserted into bedrock2)
  kernel/    kernel, image, boot, final theorem
  fid/       fidelity of the generated Verilog to Kami's rules (T3)
patches/   versioned changes to Kami, bedrock2 and riscv-coq
hw/        hand-written Verilog (CLINT, UART, ECP5 top), FPGA and ASIC flows
sw/        bedrock2 microkernel, assembly stubs, C programs, boot
verif/     formal properties (SymbiYosys), test generator, Lab traces, specification replay
scripts/   build, regeneration, synthesis, tests, checks, documentation check
lab/       Aizelin Lab
docs/      trusted base, milestone logs, decisions, report
deps/      bedrock2 and CompCert as submodules; env/ reproducible setup
```

## Status and next steps

Every planned milestone is done, from J0 (environment) to J9 (ASIC study); the details, step by step, are in [PLAN.en.md](PLAN.en.md) and [docs/tcb-full.en.md](docs/tcb-full.en.md). Left, beyond what the code can do on its own:

- **the board test**: the ECP5-5G Evaluation Board is chosen, the bitstream is ready ([hw/fpga/README.en.md](hw/fpga/README.en.md));
- **the move** to `github.com/aizelin/aizelin`, planned once the running workstreams are done.

What a chain **verified from silicon to software**, with no trusted tool in between, would take, layer by layer and with the estimated effort: [docs/silicium-logiciel.en.md](docs/silicium-logiciel.en.md). In short: synthesis and place and route validated by equivalence, a proven Kami → Verilog compiler or a complete translation validation, CompCert related to riscv-coq, and the ISA specification proven equivalent to the official Sail model.

## Contributing and citing

The rules (no added axiom, gaps written down, bilingual documentation, verification in a fresh clone) are in [CONTRIBUTING.en.md](CONTRIBUTING.en.md); a proof or hardware flaw is reported as described in [SECURITY.en.md](SECURITY.en.md). To cite the project, see [CITATION.cff](CITATION.cff) (GitHub's "Cite this repository" button). No licence has been chosen yet: all rights reserved until one is; CompCert, a dependency, restricts commercial use.

## Acknowledgements

Aizelin builds on the work of the MIT PLV group ([bedrock2](https://github.com/mit-plv/bedrock2), Kami, riscv-coq), on [CompCert](https://compcert.org) (INRIA, AbsInt), on RISC-V International's [Sail](https://github.com/riscv/sail-riscv) model, and on Yosys, nextpnr, SymbiYosys, Verilator, LibreLane and the sky130 PDK. References: [docs/references.en.md](docs/references.en.md).

<sub>*Aizelin* pays tribute to the sculptor Eugène-Antoine Aizelin (1821-1902), with no connection to him or his heirs.</sub>
