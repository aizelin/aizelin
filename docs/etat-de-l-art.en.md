# State of the art: where Aizelin stands (search of 2026-10-25, status on 2026-11-10)

[Français](etat-de-l-art.md) · **English** — translation of the French document, which remains the reference.

Literature search done on 2026-10-25 by web search, from project pages, abstracts and a few full texts. **Several papers could not be read in full** (PDFs the tool could not read): what is said of their contents beyond the abstract is flagged as to be confirmed. This document places Aizelin; it does not replace a careful reading of the papers before any publication.

## In one sentence

Aizelin is not the first verified stack “from the processor to the software”; Verisoft did it twenty years ago, more completely towards the bottom. But no work found brings together, on the open Kami / bedrock2 / riscv-coq stack, a proved pipelined processor **with** traps, interrupts and PMP, a multi-process microkernel with isolation, CompCert programs proved on their binary, and theorems about the system's output (safety, and liveness on the specification), composed from power-on.

## The closest works

| Work | What it does | What it does not do, compared with Aizelin |
|---|---|---|
| **Verisoft** (Germany, 2000s; Saarbrücken and partners) | Complete stack: VAMP processor (DLX variant, pipeline, precise and nested interrupts) verified at gate level in PVS then Isabelle/HOL, C0 compiler, VAMOS microkernel with user processes, an email application. Layered method: properties proved at the C0 level and carried down to the hardware. | Older, a DLX processor and not RISC-V, a consortium of dozens of people. **More complete than Aizelin towards the bottom** (logic gates); the closest precedent of “from silicon to software”. |
| **MIT's Lightbulb** (Erbsen, Gruetter, Choi, Wood, Chlipala, PLDI 2021) | Aizelin's foundation: a 4-stage pipelined Kami processor linked to riscv-coq, the verified bedrock2 compiler, an end-to-end theorem about the connected lightbulb, Kami extracted to Bluespec then Verilog on an FPGA. | A single program, no privileged mode (no trap, no interrupt, no PMP), no kernel. |
| **MIT's follow-ups on the same stack**: cryptographic server (Erbsen et al., PLDI 2024), emulation of an instruction by a trap handler (Gruetter, Bourgeat, Chlipala, ITP 2024), Gruetter's thesis (*Techniques for Foundational End-to-End Verification of Systems Stacks*, MIT, 2024), execution time bounds (CPP 2026) | A network server whose proof only depends on the semantics of the machine language; first proved trap handler (C and assembly, `mepc`). | According to the abstracts: no multi-process microkernel, no PMP, no asynchronous interrupts; the link of the trap handler with the Kami pipeline is not confirmed (text not read in full). |
| **CakeML on Silver** (Lööw et al., PLDI 2019) | A verified ML compiler running on a verified processor (Silver), synthesised on an FPGA, in HOL4; the abstract notes that existing verification efforts did not compose into a single end-to-end theorem. | A simple processor, without privileged mode or kernel. |
| **xv6 verified with AI agents** (Kaashoek, Zeldovich et al., MIT, arXiv 2609.04043, 2026) | The xv6 kernel for RISC-V (6,657 lines of C and assembly), proved on the binary produced by `make`, in Rocq with a concurrent separation logic (Iris); a theorem about the console (`echo hello world` can only print `hello world`); proofs written by Claude Code in 102 days, ≈ 1.6 million lines; 11 bugs found in xv6. | Verified against the official ISA model (Sail) and a home-made model of the peripherals, **not against a proved processor**; safety only (the authors write that liveness is not covered). Much larger software than Aizelin. |
| **seL4** (Trustworthy Systems; RISC-V to the binary in 2021) | The reference microkernel: functional correctness, isolation, proved down to the RISC-V binary (untrusted compiler). | Assumes the hardware is correct. |
| **CHERIoT-Ibex** (Ploix et al., arXiv 2502.04738, 2025) | A real processor (Ibex extended with CHERI) proved observationally correct against a variant of the Sail model, liveness included. | The processor alone, no software stack. |
| **Parfait** (Athalye et al., SOSP 2024) and **Knox** | Hardware security modules verified from the Verilog (Ibex, PicoRV32) to the application, including non-leakage. | Single-purpose systems, no multi-process kernel. |
| **TickTock** (SOSP 2025) | Verified process isolation in Tock (an embedded OS in Rust), including three 32-bit RISC-V platforms. | No verified hardware. |
| **Serval** (SOSP 2019), CertiKOS, Komodo | Verified kernels, ported to a common RISC-V platform. | No verified hardware. |
| RISC-V semantics in *interaction trees* (Kan, Ertel, arXiv 2605.04933, 2026) | A bridge between compiler and hardware verification in Rocq. | Text not read in full: contents to be confirmed. |

## Comparison by axis

| Axis | Who does it | Aizelin |
|---|---|---|
| Pipelined processor proved against the ISA | Verisoft (gates), lightbulb (Kami), Silver, CHERIoT-Ibex | Yes, the Kami pipeline (`p4mm`) |
| Privileged mode in that processor (traps, interrupts, memory protection) | Verisoft (interrupts); CHERIoT (capabilities) | Yes: precise traps, timer interrupt (MTIP; MSIP read-only since 2026-10-29), PMP on data and fetch, proved on the pipeline (`kamiStep_priv_sound`) |
| Multi-process kernel | Verisoft, seL4, CertiKOS, xv6 (AI) | Yes, a bedrock2 microkernel (messages, round robin) |
| Isolation between processes | seL4, TickTock, Verisoft | On the specification machine, not on the processor (`hw_system_iso`) |
| Compiled programs proved on the binary | seL4 (binary), xv6 (binary) | Yes, two CompCert binaries (`UT` on the machine code) |
| Theorem about the output | lightbulb (I/O), crypto server (network), xv6 (console) | Yes: prefix of the message (`hw_output`) |
| Liveness of the output | — (xv6: not covered) | Yes on the specification (`system_output_live`); from any point of a processor trace, the rest of the output is unavoidable at the specification level (`hw_output_live`); and the pipelined processor produces it: every trace extends to a trace that writes at least `n` characters (`p4mm_output_progress`, T14, in Kami steps, without a time bound) |
| Everything composed into one theorem from power-on | Verisoft, lightbulb | Yes (`hw_system`, `hw_output`) |
| Specification checked against real hardware and an independent model | xv6 and CHERIoT-Ibex (official Sail model) | Partly: the privileged specification, extracted from Coq as a program, replays the executions of the simulated Verilog (1,100 random programs and two system traces, no discrepancy) and produces the same signatures as QEMU on 54 of the 55 riscv-arch-test tests run, the last one only differing by an absolute address (`docs/spec-executable.md`); **checked against Sail on 2026-10-28** (sail-riscv 0.16 configured like the core): same signatures on the 55 tests (Sail = hardware = specification), same final memory on 1,000 random programs of the common domain, and the deviations of the specification from the ISA outside that domain listed ([spec-sail.en.md](spec-sail.en.md)), then fixed on 2026-10-29 in the hardware and the specification, proofs redone (`isa-conf`); checked, not tied by a proof |
| Proofs written with an AI assistant | xv6 (Claude Code), AutoRocq tools, Leanstral | Yes |

## What seems specific to Aizelin

1. The privileged mode (traps, timer interrupts, PMP on data and fetch) added to the pipelined Kami processor and proved against a privileged specification.
2. On that basis: a multi-process microkernel with memory isolation, CompCert programs proved on their binary, and the composition of the whole with the processor from power-on.
3. Theorems about what the system writes: the output is a prefix of the repeated message (safety, on every processor trace) and it moves forward (liveness, on the specification; from any point of a processor trace, its continuation is unavoidable at the specification level; and the pipelined processor produces it, in Kami steps).

These points are new **to our knowledge**: the search is limited to the sources found on 2026-10-25.

## Weak points compared with these works

- **Tiny software**: two programs and a 20-character message, compared with xv6 or seL4.
- **Privileged specification written here** ([tcb.md](tcb.en.md), T2): xv6 and CHERIoT-Ibex rely on the official Sail model. It is the first point a reviewer would attack. Mitigated on 2026-10-28: executed, it agrees with QEMU on 54 architecture tests out of 55 (the last one only differs by an absolute address) and with the hardware on 1,100 random programs; `fence` and reading `misa`, first outside its domain, entered it the same day ([misa-fence-cadrage.md](misa-fence-cadrage.en.md) §5). Checked against Sail the same day ([spec-sail.en.md](spec-sail.en.md)): agreement on the 55 architecture tests and on 1,000 random programs of the common domain; outside that domain, seven deviations from the ISA not listed until then, in the specification and therefore in the hardware, now are (non-existent CSRs without a trap, writable `mip.MSIP`, `fence` with reserved fields refused by riscv-coq's decoder…), none exercised by the system. They are fixed on 2026-10-29 in the hardware and the specification, proofs redone (`isa-conf`), except `mcycle`/`minstret`, read as 0 (no counters). The comparison remains a test: nothing ties the specification to Sail by a proof.
- **The bottom of the stack is not proved**: Verisoft went down to the gates; Aizelin stops at the Kami model (extraction, synthesis, FPGA: T3, T4, T5, details in [tcb.md](tcb.en.md); T3 mitigated: the 24 rules of the generated Verilog are proved equal to Kami's, `bsc` and Yosys remaining outside the proof; T4: no unbounded equivalence, eight bare programs and 180 random programs identical at gate level; T5: no board test). The progress of the pipeline is proved in Kami steps (T14), without a real-time bound.
- **Neither peer-reviewed nor public.**

## What would most strengthen its value

1. Tie the privileged specification to the official Sail model by a proof (would reduce T2). The systematic comparison is done since 2026-10-28 (`docs/spec-sail.md`, `scripts/arch-test.sh` with `SAIL`, `scripts/sail-random.sh`), and the deviations from the ISA it found are fixed since 2026-10-29 (`isa-conf`), except the counters `mcycle`/`minstret`.
2. Write a short paper (CPP, ITP, CoqPL), clearly separating what comes from MIT from what is added; the technical report exists ([rapport-aizelin.en.md](rapport-aizelin.en.md)).
3. Present the work to the MIT PLV team (Adam Chlipala), since it is built on their stack.

## Sources

- Lightbulb, PLDI 2021: [PLDI 2021 programme](https://pldi21.sigplan.org/track/pldi-2021-papers), [project page](https://adam.chlipala.net/papers/LightbulbPLDI21/), [bedrock2 repository](https://github.com/mit-plv/bedrock2), [S. Gruetter's lecture (Harvard CS152, 2022)](https://groups.seas.harvard.edu/courses/cs152/2022sp/lectures/sld25-verified-stacks.pdf)
- MIT follow-ups: [Samuel Gruetter's page](https://samuelgruetter.net/), [trap handler, ITP 2024](https://samuelgruetter.net/assets/softmul-camera-ready-june-2024.pdf), [cryptographic server, PLDI 2024](https://adam.chlipala.net/papers/GarageDoorPLDI24/), [MIT DSpace](https://dspace.mit.edu/handle/1721.1/155516)
- Kami: [ICFP 2017](https://adam.chlipala.net/papers/KamiICFP17/)
- Verisoft: [S. Bogan's thesis (Saarbrücken)](https://scidok.sulb.uni-saarland.de/handle/20.500.11880/25983?locale=en), [projects of the architecture institute](https://www-wjp.cs.uni-saarland.de/forschung/abgeschlossen.php?lang=en)
- CakeML / Silver: [PLDI 2019](https://trustworthy.systems/publications/abstracts/Loow_KTMNAF_19.abstract)
- xv6 with AI agents: [arXiv 2609.04043](https://arxiv.org/html/2609.04043v3)
- RISC-V semantics in interaction trees: [arXiv 2605.04933](https://arxiv.org/pdf/2605.04933)
- seL4: [RISC-V verified to the binary](https://microkerneldude.org/2021/05/05/sel4-on-risc-v-verified-to-binary-code/)
- CHERIoT-Ibex: [arXiv 2502.04738](https://arxiv.org/abs/2502.04738)
- Parfait: [SOSP 2024](https://people.csail.mit.edu/henrycg/pubs/sosp24parfait)
- TickTock: [SOSP 2025](https://dl.acm.org/doi/10.1145/3731569.3764856)
- Serval, CertiKOS, Komodo: [SOSP 2019](https://www.cs.columbia.edu/~rgu/publications/sosp19-nelson.pdf)
- Agentic verification: [Agentic Verification of Software Systems (FSE 2026)](https://alphaxiv.org/abs/2511.17330)
