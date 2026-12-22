<div align="center">

# Aizelin

[Français](README.fr.md) · **English**

**A RISC-V computer whose processor, kernel and programs are proved correct in Rocq,<br/>with everything the proof does not cover written down.**

![RISC-V RV32IM Zicsr](https://img.shields.io/badge/RISC--V-RV32IM__Zicsr-283272)
![Rocq 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![Axioms: 3 standard](https://img.shields.io/badge/axioms-3%20standard-2e7d32)
![Admitted: 0 in the final theorems' dependencies](https://img.shields.io/badge/admitted%20in%20final%20theorems-0-2e7d32)
![FPGA ECP5](https://img.shields.io/badge/FPGA-ECP5--85k-555555)
![ASIC sky130 (study)](https://img.shields.io/badge/ASIC-sky130%20(study)-555555)
[![License: Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-blue)](LICENSE)
[![CI: light verification](https://github.com/aizelin/aizelin/actions/workflows/verif-legere.yml/badge.svg)](https://github.com/aizelin/aizelin/actions/workflows/verif-legere.yml)

[The theorem](#the-theorem) · [The chain](#the-chain) · [Silicon to software?](#silicon-to-software) · [Limits](#limits) · [What can still improve](#what-can-still-be-improved) · [Installation](#installation) · [Usage](#usage) · [Documentation](#documentation)

</div>

---

Aizelin is a complete stack: a **pipelined RISC-V processor** described in Kami and proved to conform to the ISA, a bedrock2 **microkernel** proved against its specification, **two C programs** compiled by CompCert whose machine code is proved safe (the kernel schedules three processes: these two programs and an assembly relay that carries the message from the producer to the consumer), and the **actual image** that assembles them, proved byte by byte from power-on. The processor is extracted to Verilog, synthesised for an ECP5 FPGA and studied as a sky130 ASIC.

## At a glance

| | |
|---|---|
| **What it is** | A pipelined RISC-V processor (Kami), a microkernel (bedrock2) and two C programs (CompCert), with their proofs in Rocq |
| **What is proved** | From power-on, with the timer interrupts armed: the processor's output port only receives a prefix of the repeated message; memory isolation is proved on the specification machine, not on the processor ([the theorem](#the-theorem)) |
| **What is assumed** | Written down, item by item: [docs/tcb.en.md](docs/tcb.en.md) |
| **What it is not** | Never run on a real chip; the ASIC is a study ([Limits](#limits)) |
| **See it** | `python3 -m http.server 8765 --directory lab`, then open `http://localhost:8765`: [Aizelin Lab](lab/README.md), no build, Python 3 only |
| **Replay the proofs** | Linux or WSL2, ≈ 3 h and 11 GB of memory ([Installation](#installation)) |
| **Licence** | [Apache License 2.0](LICENSE) |

> [!NOTE]
> The proof stops somewhere, and this README says where. The reference list of what is assumed without proof is [docs/tcb.en.md](docs/tcb.en.md).

## The theorem

> **From power-on, with the actual image in memory and the timer interrupts armed, every execution of the pipelined processor sends to the output port only a prefix of the repeated message (no hypothesis). Memory isolation (no process writes into another's memory) is proved on the specification machine, not on the processor.**

| Rocq statement | What it says |
|---|---|
| `KStepIG.hw_system_Q_iso` | every trace of the Kami processor `p4mm` from reset, interrupts armed, is the log of some state of the specification machine satisfying the isolation invariant `HInvQI`; the log is the only link between that state and the processor; **no hypothesis** |
| `KStepIG.sysinvQI_reset`, `sysinvQI_step` | on the specification machine, interrupts included: the isolation invariant holds at reset and is preserved by every step; under it, a phase writes, above `pr_lo`, only into the stack of its own process and into the high RAM `[0x8000, 0x10000)` |
| `KOutQD12.hw_system_Q_out_D` | no hypothesis: the output log (port 0x1001200c) is a prefix of the repeated message |
| `KFinalC.system_from_reset_C` | software part: from reset, every execution goes through `boot.s` and chains as many complete phases as desired; premises: `hw_okM h` (well-formed hardware) and `regs_initialized regs` (defined registers); axioms: `propositional_extensionality`, `functional_extensionality_dep` |

The former statement `KHwOutQ.hw_system_Q_out` carried a named hypothesis, `H_prol_irqoff` (a producer prologue interrupted before the first send leaves the steady-state invariant). The KHw port removes it: the invariant `SysInvQOD` (`QOfinD := QOfin ∨ AX0 ∨ AXs`) covers that prologue, and `hw_system_Q_out_D` has no hypothesis. Axioms: `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`.

> [!NOTE]
> **Not rebuilt by default.** The `KHw*` family (`KHw.hw_system`, `KHwIso.hw_system_iso`, `KHwOut.hw_output`, `KHwProg.p4mm_output_progress`…) states the system without interrupts: it holds on the version before interrupts were added (tag `v0.5-t9-abi`), but `kernel-build.sh` excludes it from the default build, because its static invariant became false with interrupts. Liveness ("every execution extends to one that writes as many characters as desired") and the cycle bound are not ported to the version with interrupts.

**Axioms**: `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`; no admitted lemma among the dependencies of these theorems (`Print Assumptions`: these three standard axioms, nothing else). The repository does contain 5 `Admitted` lemmas, in modules that are imported but not used by the final theorem: `proofs/kernel/KOutQD6.v` (3), `KOutQD9.v` (1), `KOutQD9c.v` (1), abandoned proof variants (replaced by `SysInvQODC` of `KOutQD11.v`), compiled but never used. Full statement of the interrupt-free theorems and their hypotheses: [docs/j8-theoreme-final.en.md](docs/j8-theoreme-final.en.md).

## The chain

```mermaid
flowchart TB
  U["C programs"] -->|"CompCert · machine code proved safe"| IMG
  K["bedrock2 microkernel"] -->|"proved compiler"| IMG
  IMG["RV32IM image"] -->|"proved byte by byte"| SPEC
  SPEC["ISA specification"] -.->|"proved refinement"| CPU
  CPU["Kami processor p4mm"] -->|"bsc · checked rule by rule"| RTL
  RTL["Verilog"] -->|"Yosys · checked step by step"| NET
  NET["ECP5 netlist"] -->|"nextpnr · output compared with input"| FPGA["FPGA · never run on a board"]
```

| Layer | Guarantee | What remains assumed |
|---|---|---|
| User programs | **proved** on the machine code (`user_UT`) | the meaning of the C: CompCert is linked to riscv-coq only for the producer and the consumer's first receive (T8, ten named axioms) |
| Microkernel | **proved** against `AbsKernel.step`, compiled by a proved compiler | its abstract specification |
| Image and boot | **proved** on the bytes of `program0..3.hex` | the `.hex` → Rocq transcription (script) |
| ISA specification | assumed, **cross-checked** against Sail (55 tests, 1,000 programs) and proved equivalent to the Sail model, under hypotheses, for the execution of 51 of 57 instructions (the 6 Zicsr ones: register by register) | its fidelity to the official ISA for the rest (T2) |
| Kami processor | **proved**: pipeline refinement, traps, CSRs, PMP, progress | the Rocq kernel (T1) |
| Generated Verilog | **formally checked**, not proved end to end: 24 rules out of 24 equal to Kami's, `bsc`'s scheduler, each stage against the ISA | `bsc`, Yosys reading the Verilog, the SystemVerilog semantics written here (T3) |
| Peripherals | **formally checked**: RAM, CLINT, UART, decoding, composition with the processor | that `system.v` behaves like the Kami model `sysMem` (SymbiYosys miter proved at 256, 512 and 1,024 bytes of RAM; 32 KiB by an uniformity argument, not mechanised), which itself refines `iom ++ mm` in Rocq (T6) |
| Gate netlist | **checked** for this design: every step of synthesis is proved, from the circuit read by Yosys to the final netlist | Yosys reading `system.v` and `RegFile.v` (its reading of the processor is cross-checked by Icarus Verilog), the model of the RAM and multiplier blocks (T4) |
| FPGA | **checked** for this design: placed-and-routed netlist equivalent to Yosys's, flip-flop by flip-flop; simulated over 12 million cycles | the semantics of the ECP5 cells, the bitstream, the chip (T5, T10) |

Link by link, with the commands: [docs/chaine-de-confiance.en.md](docs/chaine-de-confiance.en.md).

## Silicon to software?

No. The theorem is about two mathematical objects: the **Kami semantics** (the model of the processor) and the **bytes** of the programs. For it to speak of a chip and a C program, every translation linking them to the real world would have to be proved. Five are not:

| Translation | Why it is not proved | What is done instead |
|---|---|---|
| C → machine code | CompCert's `Asm` semantics and riscv-coq's are two distinct models that nothing relates; the assembler and linker are not verified | the proof is done directly on the binary, without CompCert |
| Kami → Verilog | `bsc`, the Bluespec compiler, is not verified | its output is compared with Kami rule by rule, for every state |
| Verilog → gates | Yosys is not verified | its output is proved equivalent to its input, step by step; the reading of the processor's Verilog is cross-checked by a second reader, not that of `system.v` |
| Gates → chip | nextpnr is not verified; the bitstream format is reverse-engineered | nextpnr's output is compared with its input, flip-flop by flip-flop; the bitstream is read back |
| Chip → physics | clock, power, fabrication: outside any formal model | nothing; no test on a board |

Two background assumptions add to these: the **ISA specification** is hand-written (cross-checked against the official model, not proved equivalent) and the **Rocq kernel** is trusted.

> [!WARNING]
> Even with all of this done, physics and the reference specification would remain: "verified from silicon to software" always means *relative to an explicit trusted base*. What would close each gap and at what cost: [docs/silicium-logiciel.en.md](docs/silicium-logiciel.en.md).

## Limits

> [!CAUTION]
> **Never run on a real chip.** Everything below the Verilog is simulated, and the ASIC is a study of the core alone.

**Of the theorem**
- With interrupts, **the output log** (`KOutQD12.hw_system_Q_out_D`, on the processor) and **memory isolation** (`KStepIG.sysinvQI_step`, on the specification machine) are proved without hypothesis. Liveness and the cycle bound are not ported to the version with interrupts: they hold on the interrupt-free version (`KHw*` family, tag `v0.5-t9-abi`).
- It holds for **this image**: this kernel, these two programs and the relay of the third process. Another program needs its own proof.
- **Isolation is not proved on the processor**: it is proved on the specification machine, and is about **writes**. Confinement of reads and of fetch is proved locally, not in the final theorem.
- The image **arms the timer interrupt**; the timer wire is an oracle (see below): the theorems hold whatever the timer does.
- Progress is proved in **Kami steps**. In clock cycles, only the generated Verilog is bounded (one instruction retired at least every 9 cycles, after the image is loaded and as long as no request targets an address that `system.v` does not serve): no bound on the system's response time.

**Of the processor**
- RV32IM, Zicsr, M and U modes. No S mode, no virtual memory, no F/D, no compressed instructions, single core.
- 4-entry PMP. `mcycle` and `minstret` read 0.
- Slow and large: 5.8 MHz, ≈ 50,000 LUT4 (60% of an ECP5-85k), because of the combinational divider.

**Of the hardware**
- **Never run on a real chip.** Everything below the Verilog is simulated.
- The ASIC is a study of the core alone: no pads, no system around it, no fabrication.
- The timer is an oracle in the proof; peripherals are checked against a specification written here.

**Of the project**
- Replaying the proofs needs Linux or WSL2, ≈ 3 h and 11 GB of memory.
- Second checker: `rocqchk` accepts each proof library: kernel (175 modules) at the latest check, other groups at the date given per line ([docs/trust-reduce/rocqchk-tout.txt](docs/trust-reduce/rocqchk-tout.txt)). Pinned environment: [env/Containerfile](env/Containerfile), image not built.
- Licence: [Apache License 2.0](LICENSE) (free use, including commercial; patent licence included; see also [NOTICE](NOTICE)). Dependencies (CompCert, itself non-commercial, bedrock2, Kami…) keep their own licences; CompCert (INRIA): non-commercial use, commercial use under an AbsInt licence; it is not redistributed here (submodule: a mere commit pointer).
- Tools: developed with the assistance of Claude (Anthropic); every announced result is checked by Rocq, not by trust in the assistant.

## What can still be improved

By increasing cost. Nothing here needs a new idea before the "research" line.

<details>
<summary>The full list</summary>

| Improvement | Closes | Cost |
|---|---|---|
| Test on an ECP5 board (bitstream ready, [hw/fpga/README.md](hw/fpga/README.md)) | first contact with silicon (T5, T10) | a board, a few days |
| sky130 cell timing: the other cells and the flip-flops (10 cells done, at the three corners) | PDK consistency beyond 10 cells | hours of computation |
| A second reader for `system.v`, `RegFile.v` and the `* / %` operators (Icarus does not synthesise them) | the rest of Yosys, for this design (T4) | weeks |
| A bound in instructions on the software, to multiply by the hardware's 9 cycles per instruction | the system's response time (T14) | weeks |
| Link `system.v` ↔ Kami model `sysMem` at the deployed size of 32 KiB (done at 256, 512 and 1,024 bytes; `bsc` exceeds 24 GB of memory at 32 KiB) | T6 | out of reach by this route |
| Multi-cycle divider | frequency and area | weeks, proofs to redo |
| Full Sail step assembled for every instruction word, step hypotheses lifted | T2 | months |
| CompCert linked to riscv-coq beyond the consumer's first receive (CompCert is stuck at the `sw` to the port), verified assembler | T7, T8 | months, research |
| Independent second proof kernel | T1 | not feasible today ([docs/second-noyau.en.md](docs/second-noyau.en.md)) |

</details>

Irreducible: the foundry, the physics of the chip, and the fact that a reference specification cannot be proved.

## Development status

`main` carries the theorems above, including the output log with interrupts (no hypothesis). Ongoing work lives on branches and enters `main` only after a fresh-clone verification:

| Workstream | Status |
|---|---|
| Asynchronous interrupts and 64 KiB memory | in `main`: 175 modules built, 0 failures, only the axioms `propositional_extensionality`, `functional_extensionality_dep` and `eq_rect_eq`; the 19 modules of the "interrupts disabled" family (`KHw*`, `KServed`, `KSpecRun`, `KLive`, `KBound*`, `KResetN`, `KSafeN`…) are set aside from the default build. Remaining: port liveness and the cycle bound to the version with interrupts |
| Ed25519 secure boot | signature verification proved (31,160 RV32IM bytes, 760 cross-checked tests); composition with the kernel in progress |
| Repository checks | `claims-check`: 40 figures of `docs/tcb.md` tied to their source, 0 discrepancies (3 can only be checked in a fresh clone); mutation of the generated Verilog: 52 of 53 mutants rejected at the execute stage, the last one is equivalent ([docs/mcy.en.md](docs/mcy.en.md), `scripts/mcy-top.sh`) |

## In numbers

| | |
|---|---|
| Processor | RV32IM + Zicsr, 4-stage pipeline, precise traps, timer interrupt, PMP on data and fetch |
| FPGA ECP5-85k | ≈ 50,000 LUT4, 5.8 MHz |
| ASIC sky130 (study) | 5.83 mm², 7.3 MHz at the typical corner, KLayout DRC clean |
| Conformance | riscv-arch-test: 55/55 identical to Sail |
| Co-simulation | 1,100 random programs replayed without discrepancy against the specification extracted from the theorems |
| Reproduction | from scratch: 2 h 53 on 6 cores |

## Installation

**Requirements**: Linux or WSL2 with **Ubuntu 24.04** (`env/setup-ubuntu.sh` refuses other releases), x86-64, at least 11 GB of RAM for WSL (values in `env/wslconfig.example`), several GB of disk, network access. On Windows, follow [docs/setup-wsl.en.md](docs/setup-wsl.en.md) first, and clone into WSL's ext4 (`~/…`), never under `/mnt/c`: `scripts/j0-build.sh` refuses to run there.

Every version is pinned in [`env/versions.env`](env/versions.env): OCaml **4.14.2**, Rocq **9.2.0** (`rocq-core` + `rocq-stdlib`) in the opam switch **`riscv-verified`**, bedrock2 `f3d6551`, CompCert 3.18 (`14d6160`), Bluespec `bsc` 2026.07.1. Never run `opam upgrade` in that switch.

```bash
git clone https://github.com/aizelin/aizelin.git ~/risc-v
cd ~/risc-v
bash env/setup-ubuntu.sh       # apt packages (asks for sudo), opam, switch riscv-verified, Rocq 9.2.0
```

<details>
<summary>Separate phases, bsc and CompCert</summary>

The two phases can also run separately: `sudo bash env/setup-ubuntu.sh apt`, then `bash env/setup-ubuntu.sh opam` as a normal user.

`setup-ubuntu.sh` installs neither `bsc` nor CompCert: steps 1 to 3 below do not need them. They serve the demonstration (`scripts/demo.sh`) and the regeneration of the Verilog (`scripts/regen-verilog.sh`), for `bsc`: `bash env/setup-bsc.sh`; and the T8 replay (`scripts/t8-validate.sh`), for CompCert: `bash scripts/setup-compcert.sh`.

</details>

## Usage

**Watch the processor work** (Python 3 only, no build):

```bash
python3 -m http.server 8765 --directory lab
```

then open `http://localhost:8765`. [Aizelin Lab](lab/README.md) replays a real execution of the Verilog: the board in 3D, the pipeline cycle by cycle, and for each event the Rocq statements that cover it.

**Check the proofs** (from the clone, in this order):

| Step | Command | Time (6 cores) | Expected result |
|---|---|---|---|
| 1. Base: Kami, bedrock2, processor, `patches/` | `bash scripts/j0-build.sh` (`JOBS=4` if memory is short) | ≈ 1 h 45 | ends with `Print Assumptions end2end_lightbulb`: the 3 standard axioms; logs in `tmp/` |
| 2. Kernel, image, final theorems | `bash scripts/kernel-build.sh ~/risc-v` | ≈ 1 h | one `Print Assumptions` per main result; summary in `~/kernel-build/kernel-build.summary`; exit code 0 |
| 3. Fidelity of the generated Verilog | `bash scripts/fid-gen.sh --controle` | minutes | `fid_check: 24 règles, 23 traduites par tosv, 0 échec(s) de rule_ok` |

By default `kernel-build.sh` skips the modules listed in `DEFAULT_EXCLUDE` at the top of the script (the `KHw*` hardware-level family, valid without interrupts and which does not build on the current `main`); `EXCLUDE="" bash scripts/kernel-build.sh ~/risc-v` tries everything. `bash scripts/kernel-build.sh --dry-run ~/risc-v` lists what would be built. Each result's axioms must match [docs/tcb.en.md](docs/tcb.en.md).

**Quick checks** (under a minute):

```bash
make check                        # consistency of the repository and of env/versions.env
bash scripts/repro-env.sh check   # versions of Rocq, bsc, Yosys… = env/versions.env; compiles and rocqchk-checks one kernel file
python3 scripts/check-docs.py     # bilingual documentation and links
```

**Run the system in simulation**: after steps 1–2, `bash scripts/demo.sh` assembles the image and runs it on the regenerated Verilog under Verilator (prerequisites in the script header). FPGA and ASIC flows: [docs/README.md](docs/README.md). A container recipe is in `env/Containerfile` (`bash scripts/repro-env.sh image`).

## Documentation

| To… | Read |
|---|---|
| understand the project in twenty minutes | [docs/rapport-aizelin.en.md](docs/rapport-aizelin.en.md) |
| know exactly what is assumed | [docs/tcb.en.md](docs/tcb.en.md) |
| follow the chain link by link | [docs/chaine-de-confiance.en.md](docs/chaine-de-confiance.en.md) |
| the final theorem | [docs/j8-theoreme-final.en.md](docs/j8-theoreme-final.en.md) |
| everything else, by topic | [docs/README.md](docs/README.md) |

<details>
<summary>Repository layout</summary>

```
proofs/    Rocq proofs: priv/ (privileged specification, processor), kernel/ (kernel, image, final theorem), fid/ (fidelity of the Verilog)
patches/   changes to Kami, bedrock2 and riscv-coq
hw/        hand-written Verilog, FPGA and ASIC flows
sw/        microkernel, assembly stubs, C programs
verif/     formal properties, test generator, traces
scripts/   build, synthesis, tests, checks
lab/       Aizelin Lab
docs/      documentation
```

</details>

## Contributing, citing

Contribution rules: [CONTRIBUTING.md](CONTRIBUTING.md). Reporting a proof or hardware flaw: [SECURITY.md](SECURITY.md). Citing: [CITATION.cff](CITATION.cff).

Aizelin builds on [bedrock2](https://github.com/mit-plv/bedrock2), Kami and riscv-coq (MIT PLV), [CompCert](https://compcert.org) (INRIA, AbsInt), the [Sail](https://github.com/riscv/sail-riscv) model from RISC-V International, Yosys, nextpnr, SymbiYosys, Verilator, LibreLane and the sky130 PDK. References: [docs/references.en.md](docs/references.en.md).

<sub>*Aizelin* pays tribute to the sculptor Eugène-Antoine Aizelin (1821-1902), with no connection to him or his heirs.</sub>
