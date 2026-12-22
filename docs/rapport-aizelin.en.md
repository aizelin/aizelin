# Aizelin: a verified RISC-V stack, from processor to program — technical report

[Français](rapport-aizelin.md) · **English**

Summary report for a reader outside the project. Status on 2026-11-10. This document proves nothing: it summarises, with references, what the repository's documents establish. If they diverge, the source documents are the reference ([tcb.en.md](tcb.en.md), [j8-theoreme-final.en.md](j8-theoreme-final.en.md), [j9-asic.en.md](j9-asic.en.md)); no figure below was measured again for this report. At that date the image had two processes; it now has three (producer, consumer, relay: [architecture.en.md](architecture.en.md)).

> **A warning about words.** “Verified” here means Rocq theorems whose list of axioms is given in § 4.1 (`propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`, depending on the statement), and only those. Several links in the chain are not proved (§ 5). The project is neither peer-reviewed nor public at this date ([etat-de-l-art.en.md](etat-de-l-art.en.md)).

## Contents

1. [Problem and goal](#1-problem-and-goal)
2. [Architecture of the stack](#2-architecture-of-the-stack)
3. [Aizelin Lab: watching the system work](#3-aizelin-lab-watching-the-system-work)
4. [What is proved](#4-what-is-proved)
5. [What is not proved](#5-what-is-not-proved)
6. [Complementary formal and cross-checks](#6-complementary-formal-and-cross-checks)
7. [ASIC study (J9)](#7-asic-study-j9)
8. [Limits and threats to validity](#8-limits-and-threats-to-validity)
9. [Related work and what is original](#9-related-work-and-what-is-original)
10. [Reproduction](#10-reproduction)

## 1. Problem and goal

Software proved correct almost always is so *with respect to a model* of the hardware and the compiler. If the processor model is wrong, or the compiler does not preserve the proved property, the guarantee says nothing about the real system. “End-to-end verified” stacks try to close these gaps by proving software, compiler and processor in one proof assistant.

Aizelin extends such an existing stack, MIT's one built around Kami, bedrock2 and riscv-coq (the “lightbulb” demonstration, whose theorem `end2end_lightbulb` covers a single program, with no privileged mode and no kernel). Aizelin's goal is to extend it towards something resembling a small operating system:

- a pipelined RISC-V processor with the M extension, precise traps, the timer interrupt and PMP memory protection;
- a multi-process microkernel with isolation;
- user programs compiled by CompCert and proved on their machine code;
- one theorem that starts at the processor's power-on and says what the system can write to its output.

Part of the proofs is written with an AI assistant ([etat-de-l-art.en.md](etat-de-l-art.en.md)); this is research work with no commercial aim.

## 2. Architecture of the stack

Overview: [architecture.en.md](architecture.en.md); full description of the software layers: [j8-theoreme-final.en.md](j8-theoreme-final.en.md) § 2.

| Layer | Realisation | Status |
|---|---|---|
| User programs (C) | two programs compiled by CompCert (a producer and a consumer; message “Hello from CompCert”) | `UT` proved on the **machine code** of the two binaries; CompCert's `Asm` semantics is not linked to riscv-coq (T8) |
| Microkernel | bedrock2 (sends and receives between two processes, round robin) and assembly stubs `trap_entry` / `trap_exit` / trampoline / `boot.s` | proved against an abstract specification `AbsKernel.step`; compiled with `compiler_correct_wp`; stubs proved at the ISA level |
| Privileged specification | `proofs/priv/`: traps, CSRs, PMP, written in this project | **hand-written** (T2), cross-checked by tests (§ 6) |
| Processor | Kami `p4mm` (4-stage pipeline), with M, Zicsr, traps, MTIP interrupt, four-entry TOR PMP on data and fetch | refinement to the privileged specification proved (`kamiStep_priv_sound`) |
| RTL | extraction Kami → Bluespec → Verilog `mkTop.v` (by `bsc`), `system.v` (RAM, CLINT, UART, decoding) | **formally verified** rule by rule, not proved end to end (T3, T6) |
| Gates, FPGA, ASIC | Yosys, nextpnr (ECP5), LibreLane (sky130) | **not proved** (T4, T5) |

Design choices ([architecture.en.md](architecture.en.md)): non-preemptible kernel (interrupts are disabled during the kernel, so a kernel entry is atomic from the user's point of view), static two-process kernel, fixed memory partitions through the PMP, round-robin scheduler, assembly trap stubs proved on riscv-coq. Kami is only used through bedrock2's vendored copy, at the commit bedrock2 pins; the base needed fixes (`patches/`), including repairing proofs disabled or admitted in the published tree (T11, T12, § 5).

FPGA figures: about 50,000 LUT4 and 5.8 MHz after place and route on an ECP5 ([tcb.en.md](tcb.en.md), [j2-synthese-ecp5.en.md](j2-synthese-ecp5.en.md)). The frequency is limited by the one-cycle combinational division.

## 3. Aizelin Lab: watching the system work

`lab/` is a web page that replays a Verilator simulation trace of the synthesisable processor (traces produced by `scripts/lab-trace.sh`, checked by `scripts/lab-trace.py`). It shows pipeline, registers, memory, kernel and output, with a 3D view, a guided tour, the bare programs of `verif/lab/prog/`, an English mode, and the possibility to write a program in the page, simulated by a local service (`scripts/lab-serve.py`). Each passage through the kernel is confronted there with the specification (`Kernel.kernel_trap_ok` / `AbsKernel.step`, `lab/lab.js`). The Lab also serves as a bench: its traces feed the co-simulation against the executable specification (§ 6). It is not a proof; it is an inspection and testing tool. Details: [lab/README.md](../lab/README.md).

## 4. What is proved

### 4.1 The hardware theorem and its complements

Central statement (`proofs/kernel/KHw.v`, read in [j8-theoreme-final.en.md](j8-theoreme-final.en.md) § 0):

```
forall (t : list LabelT) (mFinal : KamiImplMachine),
  Behavior (p4mm 12 15 _ _ img_vec) mFinal t ->
  exists t' s, KamiLabelSeqR t t' /\ HInv s /\ traces_related t' (getLog s)
```

Reading: for every finite execution of the pipelined processor `p4mm` (2^12-word instruction memory, 2^15-byte RAM, initialised with the system image, the one whose Verilog is extracted) from power-on, the sequence of its labels is the log of a privileged specification machine that satisfies an invariant `HInv`. That invariant guarantees there is a “shadow” machine such that every execution reaches a good system state, the executable bytes remain those of the image, and interrupts are disabled. The timer wire is treated as an **oracle**: the theorem holds whatever the timer does.

Complements, all on the same processor and from power-on ([j8-theoreme-final.en.md](j8-theoreme-final.en.md) § 0 to 0 ter, [c4-isolation-memoire.en.md](c4-isolation-memoire.en.md), [c6-sortie.en.md](c6-sortie.en.md), [c7-vivacite.en.md](c7-vivacite.en.md), [t14-progres-pipeline.en.md](t14-progres-pipeline.en.md)). These statements link only the input/output log to the processor; the memory and abstract state they speak of are those of the specification machine.

| Statement | What it adds |
|---|---|
| `KHwL.hw_system_abs` | the abstract state of every good state is reached from the initial abstract state by one and the same abstract execution: the abstract model's isolation (`KIso`, non-interference) applies to the states of the specification machine, not to the processor's memory |
| `KHwIso.hw_system_iso` | on the specification machine, every complete phase only modifies, above 0x4000, the current process's stack: a process never writes into the other's stack nor elsewhere in user RAM |
| `KHwOut.hw_output` (C6) | **output safety**: the I/O log of every trace is a prefix of the message “Hello from CompCert” repeated on port 0x1001200c, with no other event |
| `KHwLive.hw_output_live` (C7) | from any point of a processor trace, the continuation of the output is inevitable *at the specification level* |
| `KHwProg.p4mm_output_progress` (T14.5) | every `p4mm` trace extends, by a finite sequence of steps of Kami's semantics, to a trace that writes at least `n` characters of the message, for every `n` |

On the pure software side, `KFinalC.system_from_reset_C`: from any reset state of the privileged machine (any defined registers, any valid CSRs, RAM equal to the real bytes of the image), every execution goes through `boot.s`, reaches a good state, then chains as many complete phases (U-mode execution up to an `ecall`, then a cycle of the compiled kernel) as wanted, each phase being tied to the execution. That link was corrected on 2026-10-24: an earlier statement (`system_from_reset` with `Live`) only tied the first phase to the execution, as [j8-theoreme-final.en.md](j8-theoreme-final.en.md) § 1 documents.

**Axioms** ([tcb.en.md](tcb.en.md), “Rocq axioms”; [tcb.en.md](tcb.en.md) for the summary):

| Statements | Axioms |
|---|---|
| `end2end_lightbulb` (base, after repairing T11 and T12) | `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`; no non-standard axiom, no admitted lemma |
| `KamiPrivEnd.p4mm_priv_sound`, `kamiStep_priv_sound` | `functional_extensionality_dep`, `eq_rect_eq` |
| `KHw.hw_system`, `KHwL.hw_system_abs`, `KHwIso.hw_system_iso`, `KHwOut.hw_output`, `KHwLive.hw_output_live`, `KHwProg.p4mm_output_progress`, `KHwProg.hw_output_progress` | `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` |
| `KFinalC.system_from_reset_C`, `KLive.system_output_live` (software part) | `propositional_extensionality`, `functional_extensionality_dep` |

These are the usual three axioms of classical logic and extensionality. `scripts/kernel-build.sh` prints the `Print Assumptions`; they are to be re-read at every change of version of bedrock2, Kami or Rocq.

### 4.2 Hypotheses of the software theorem

The hypotheses `hw_ok h` and `regs_initialized regs` (reset state) are proved from Kami's initial state; `Stat2 imgP`, `KSafe imgP`, `DynBoot`, `UHi` are proved for the image ([j8-theoreme-final.en.md](j8-theoreme-final.en.md) § 4). What remains at the level of hypotheses: the memory initialised with the image (`img_mem` is the Coq transcription of the files `program0..3.hex`, **checked** by `hex-to-coq.py --check`, not proved) and the model assumption that code addresses are executable.

## 5. What is not proved

The reference list is [tcb.en.md](tcb.en.md) (dated detail: [tcb-journal.en.md](tcb-journal.en.md)). A gap only leaves this list when closed by a proof or an independent check, with a reference.

| # | Gap | State (per `tcb.md`) |
|---|---|---|
| T1 | Rocq's kernel and extraction | accepted; `rocqchk` accepts the whole context of `KHw`; an independent second kernel (MetaRocq) is not feasible as things stand ([reduire-la-confiance.en.md](reduire-la-confiance.en.md)) |
| T2 | Faithfulness of riscv-coq and of the privileged specification written here to the official RISC-V specification | open, mitigated (§ 6) |
| T3 | Extraction Kami → Bluespec then `bsc` → Verilog; two unproved changes to the Bluespec printer and library for the M extension; ported printer `PP.ml` | open, mitigated: 24 rules out of 24 of `mkTop.v` proved equal to Kami's, SystemVerilog text validated in Rocq; `bsc`, Yosys and the SystemVerilog semantics written here remain outside the proof (§ 6) |
| T4 | Yosys synthesis RTL → gates | open, mitigated: no unbounded equivalence (bounded check of 140 cycles from reset); at gate level, 8 bare programs and 180 random programs out of 180 identical to the RTL; 154 register bits of the RTL absent from the netlist, in 3 registers |
| T5 | nextpnr, bitstream, FPGA | **open, attention point**: no board test; the placed-and-routed netlist is identical to the RTL in simulation over 12,000,000 cycles, with cell models written or corrected in the repository ([fpga-postpnr-sim.en.md](fpga-postpnr-sim.en.md)) |
| T6 | Models of the peripherals (UART, timer) and of the memory: the Kami modules `iom` and `mm` of the theorem are not extracted, their hardware counterparts are hand-written | open, mitigated by formal verification (§ 6) |
| T7 | CompCert: C parser, assembly printing, assembler and linker | partial; per-program translation validator: the binaries contain exactly the instructions of the `.s` files; the theorems are about the image's bytes, not the C code |
| T8 | CompCert's `Asm` semantics is not linked to riscv-coq | open; scope “binary of the two programs” |
| T9 | Calling convention (CompCert's ILP32D vs what the kernel assumes) | partial: register footprint of the system calls checked in Rocq and compared with CompCert, hypothesis of no theorem; CompCert's half is T8; integer programs only |
| T10 | Clock, power supply, physical hazards | accepted, outside the model |
| T11, T12, T13, T14 | Kami proofs disabled in the published tree; four admitted lemmas; `system.v`'s RAM differing from Kami's memory for some partial writes; processor progress | **closed**; T14 only at the level of Kami's semantics |

Outside this table, other assumptions are noted in `tcb.md`: the timer wire is an oracle; isolation of reads and fetch between processes is a local lemma about the PMP, not a statement about the execution; the abstract model `KIso` assumes an abstract user step only changes the current process's context; the implementation deliberately deviates from the ISA (no S mode, no NA4/NAPOT PMP modes nor lock bit, `mcycle` and `minstret` read as 0).

A point of honesty on the history, as `tcb.md` records it: in bedrock2's published tree, `end2end_lightbulb` depended on a Kami `cheat` axiom (19 disabled proofs) and four `Admitted` lemmas. The repository re-enabled and proved them (`patches/kami/0001`, `patches/bedrock2/0001`); the base theorem then has only the three standard axioms.

## 6. Complementary formal and cross-checks

These works **mitigate** gaps; they do not close them, unless stated.

**`system.v` (T6).** With SymbiYosys (`scripts/formal-system.sh`, [t6-system-formel.en.md](t6-system-formel.en.md)): the RAM is equivalent to Kami's byte memory for every request (by induction, at the deployed size); the CLINT, the address decoding (RAM window and ten known MMIO registers, no answer elsewhere) and the 8N1 serial frame follow their explicit specifications; the RAM from before the T13 fix is refuted in 6 cycles (check of the check).

**`mkTop.v` (T3, T6).** The `FIFO2` queues of `Top.bsv` are proved in-order queues; `mkTop.v` respects the protocol `system.v` assumes; the composition of the real `system.v` and the real `mkTop.v` is proved as one block, the only hypothesis being empty queues at power-up. Stage by stage, the M branch (multiplication and division), execution, decoding, memory stage, fetch, pipeline control, trap-free retirement, trap entry, CSR instructions (U mode included), data PMP and `bsc`'s scheduler (a cycle equals the fired rules one at a time, 91 assertions) are verified against the ISA or the privileged specification in Coq ([t3-m-formel.en.md](t3-m-formel.en.md), [t3-ordonnanceur.en.md](t3-ordonnanceur.en.md), [tcb.en.md](tcb.en.md)). The fidelity of the 24 rules of `mkTop.v` to those of `p4mm` is verified rule by rule ([t3-fidelite-cadrage.en.md](t3-fidelite-cadrage.en.md) § 5: 24 out of 24, two equal up to an extra guard, one refined), and the whole SystemVerilog text is validated by a semantics written in Rocq (`FidSVCheck.validate_sound`, no axiom, cross-checked on Yosys). **Still outside the proof**: that semantics, the wiring of the miters (checked), `bsc`, Yosys, the execution of the extracted OCaml code ([tcb.en.md](tcb.en.md), T3).

**Executable specification (T2, T3).** The privileged specification is extracted from Coq to an OCaml program (`SpecExec.exec_step`, proved conforming to `sat_step_irq`) and replayed against traces of the simulated Verilog ([spec-executable.en.md](spec-executable.en.md)): the demo and the security image agree, 1,100 random programs in five variants (stores compared at the bus, interrupts and faults included), no discrepancy. It runs 55 riscv-arch-test tests, 54 with the same signatures as QEMU (the 55th only differs by an absolute address).

**Official Sail model (T2).** Confrontation with sail-riscv 0.16 configured like the core ([spec-sail.en.md](spec-sail.en.md)): same signatures on the 55 tests, same results on 1,000 random programs of the common domain. It brought to light deviations of the specification from the ISA (non-existent CSRs read without a trap, writable `mip.MSIP`, `fence` with reserved fields, 16-bit `mtval`…) that no program of the system exercised; they were fixed in the hardware and the specification, proofs redone (`isa-conf`, 2026-10-29), except `mcycle` / `minstret`. This is a confrontation by testing, not a proof linking the specification to Sail.

**Gates (T4).** The Lab's bare programs, the system image and the random programs of `gen.py` are simulated on the `synth_ecp5` netlist with outputs identical to the RTL; these are simulations.

**RVFI monitor.** The RVFI port is read by the Lab bench and checked in simulation (307 runs without a discrepancy); riscv-formal is not done.

## 7. ASIC study (J9)

A study only ([j9-asic.en.md](j9-asic.en.md)): nothing fabricated. The `mkTop` core (2^12-word instruction memory, the theorem's, in 8 OpenRAM sky130 SRAM macros) goes through the open LibreLane 3.0.16 flow (sky130A PDK).

| Measure (2026-10-30 survey, `core12`) | Value |
|---|---|
| Die | 3.075 × 1.895 mm = 5.83 mm², of which 2.28 mm² of SRAM macros |
| Frequency reached | 7.3 MHz at the typical corner; 3.6 MHz at the slow corner; 11.6 MHz at the fast corner (negative setup slack at the typical and slow corners for the requested 120 ns period) |
| Estimated power (typical corner, default activity) | 6.7 mW |
| Detailed routing | 0 violations |
| KLayout DRC (full GDS) | 0 violations; Magic/KLayout XOR: 0 differences |
| Gate-level simulation of the routed netlist | identical to the RTL over 3,000,000 cycles (509,274 bus requests, 703 characters) |

Reproducibility: redone in one go from a fresh clone (2026-11-02/03), same routed netlist and same summary byte for byte. PDK ([reduire-la-confiance.en.md](reduire-la-confiance.en.md), [pdk-temps.en.md](pdk-temps.en.md)): the Liberty logic function equals the SPICE one for the core's 123 combinational cells at the 3 corners (0 discrepancies), and the `.lib` timings agree with ngspice on 10 cells at the typical corner (624 points, maximum deviation 24.0 %, median 2.2 %).

What is **not** established: Magic's DRC could only be run per tile, on a lightened GDS and without the inside of the SRAM macros (360 `li.6` violations, all due to the lightening; the full design exceeds the machine's memory), and LVS was only done with KLayout, in a lightened variant (the netlists match, but the SRAM macros are black boxes and the decoupling, fill, tie and diode cells are not compared); 523 nets remain in antenna violation; the equivalence between routed netlist and RTL is only established in simulation. The system around the core (32 KiB RAM, peripherals, pads) is not drawn. There is no fabrication measurement: everything comes from design tools. The area (5.83 mm² for the core alone, about 11 mm² with the demo's RAM, per the document) exceeds the spirit of the small-tile shuttle offers surveyed in the document. **No gap of `tcb.md` is closed or opened by J9**: it is a second, technological instance of gaps T4 and T5.

## 8. Limits and threats to validity

- **Tiny software**: two programs and a 20-character message, against real systems ([etat-de-l-art.en.md](etat-de-l-art.en.md)).
- **Privileged specification written in this project**: if it deviated from the ISA, the theorem would be true of another machine. Confrontation with QEMU, Sail and the hardware is test-grade, and it did find deviations, since fixed; more could remain outside the exercised domain.
- **The bottom of the stack is not proved** (T3 to T5, T10): the theorem stops at the Kami model. A defect of `bsc`, Yosys, nextpnr or silicon is not excluded. No board test has taken place.
- **Limited liveness**: progress is proved in *Kami steps*, not cycles; Kami's semantics admits empty steps at any state, so the form “every long enough trace writes at least `n` characters” is false ([j8-theoreme-final.en.md](j8-theoreme-final.en.md) § 0 ter). Only simulation measures latency (never more than 8 cycles without a retirement observed, [tcb.en.md](tcb.en.md) T14).
- **Output safety, not the full semantics of programs**: the theorem says only the message prefix comes out, not that the programs compute anything else.
- **Isolation**: inter-process reads and fetch are only confined by a local lemma about the PMP; the abstract isolation model rests on the `CUser` assumption.
- **CompCert interface**: T7 to T9 (translation validator, unlinked `Asm` semantics, calling convention).
- **Image fidelity**: the byte transcription into Coq is checked, not proved.
- **Proofs written with an AI assistant**: Rocq is what checks, but the *statements* of the theorems remain what a reader should re-read first.
- **No peer review**; literature search limited to the sources found on 2026-10-25, several of which were not read in full ([etat-de-l-art.en.md](etat-de-l-art.en.md)).

## 9. Related work and what is original

The comparisons below are those of [etat-de-l-art.en.md](etat-de-l-art.en.md) (search of 2026-10-25), limited here to works whose nature was re-checked against their reference pages for this report. They are not exhaustive.

- **Verisoft** (Saarbrücken and partners): a verified stack including the VAMP processor (pipelined, a DLX variant), the VAMOS microkernel, and a compiler from the C0 language to VAMP assembly proved in Isabelle/HOL ([projects of the Saarland computer architecture institute](https://www-wjp.cs.uni-saarland.de/forschung/abgeschlossen.php?lang=en), [compiler](https://www-wjp.cs.uni-saarland.de/forschung/projekte/Compiler/index.php?lang=en)). It is the closest precedent for “from hardware to software”; it goes lower than Aizelin (down to gates according to `etat-de-l-art.en.md`, a point not re-checked here).
- **MIT's lightbulb** (Erbsen, Gruetter, Choi, Wood, Chlipala, PLDI 2021, [paper page](https://adam.chlipala.net/papers/LightbulbPLDI21/)): a tiny complete system (application software, drivers, compiler, RISC-V processor) represented in Coq as one mathematical object, with a functional-correctness proof. **Aizelin is built on it**: Kami processor, bedrock2 compiler, riscv-coq. What Aizelin adds is the privileged mode, a kernel, CompCert programs and the composition theorems of § 4.
- **seL4**: reference microkernel, functional correctness on RV64 announced in 2020, proved down to executable code in 2021 ([announcement of 2021-05-05](https://microkerneldude.org/2021/05/05/sel4-on-risc-v-verified-to-binary-code/)). It assumes correct hardware, unlike Aizelin's chain which includes a processor model; its software is incomparably larger than Aizelin's.
- The other works listed in [etat-de-l-art.en.md](etat-de-l-art.en.md) (MIT follow-ups on the same stack, CakeML on Silver, CHERIoT-Ibex, Parfait, TickTock, Serval/CertiKOS/Komodo, verified xv6) are not repeated here: their description in that document rests partly on abstracts, some texts not having been read in full.

**What seems specific to Aizelin, to the author's knowledge and from this limited search** ([etat-de-l-art.en.md](etat-de-l-art.en.md), “What seems specific to Aizelin”): (1) the privileged mode (traps, timer interrupt, PMP on data and fetch) proved on the Kami pipeline against a privileged specification; (2) on that base, a multi-process microkernel with memory isolation, CompCert programs proved on their binary, and the composition with the processor from power-on; (3) theorems on the output (safety on every processor trace; liveness on the specification and progress in Kami steps). The privileged specification has the drawback of being written here, where other projects rely on the official Sail model (a weak point already recorded in `etat-de-l-art.en.md`).

## 10. Reproduction

Everything builds under WSL2 / Ubuntu 24.04 (or Linux), in a clone on ext4, not under `/mnt/c`; tool versions are in `env/versions.env`. Getting started: [setup-wsl.en.md](setup-wsl.en.md). The commands below are those of the repository's documentation; the complete rebuild of the Rocq proofs from a fresh clone takes 2 h 53 on 6 cores ([tcb.en.md](tcb.en.md)).

```bash
bash scripts/j0-build.sh           # builds the base (Kami, bedrock2) and applies patches/
scripts/kernel-build.sh ~/risc-v   # compiles proofs/kernel then prints Print Assumptions
bash scripts/demo.sh               # image, checks and Verilator simulation
python3 scripts/check-docs.py      # check of the bilingual documentation
```

Formal verification of `system.v` and `mkTop.v`: `scripts/formal-system.sh` (and `scripts/formal-m.sh`, `scripts/formal-sched-parts.sh`, [t6-system-formel.en.md](t6-system-formel.en.md)). The executable specification: `scripts/spec-check.sh`, `scripts/spec-random.sh` ([spec-executable.en.md](spec-executable.en.md)). Sail: [spec-sail.en.md](spec-sail.en.md). The ASIC study: § 9 of [j9-asic.en.md](j9-asic.en.md). The repository is `github.com/aizelin/aizelin`.
