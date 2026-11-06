<div align="center">

# Aizelin

**A computing stack verified step by step, from the processor to the program.**
A RISC-V processor proved to conform to its specification, a proved microkernel, programs compiled by proved compilers. All of it aimed at an FPGA (synthesis and place and route done, no board test yet); what the proof does not cover (extraction, synthesis, peripherals…) is listed in [docs/tcb.md](docs/tcb-full.en.md).

[github.com/aizelin](https://github.com/aizelin) · RISC-V RV32IM · Rocq / Kami · bedrock2 · CompCert · Yosys / nextpnr · ECP5

[Français](README.md) · **English**

</div>

> **New: [More → Aizelin Lab](#more-aizelin-lab-watching-the-processor-work)** — a 3D FPGA board where every component explains itself, the processor with each block lighting up cycle by cycle, an instruction followed from memory to the screen, down to the LUTs, the transistors and the silicon, with a choice of eight programs or your own; and in detailed mode, the processor lighting up instruction by instruction, step by step, live memory, the microkernel “like a film”, security mode, and the link from each event to the proofs. In French or in English (FR/EN switch at the top of the page).

This English version follows the French [README.md](README.md), which remains the reference; every document of the repository except `CLAUDE.md` has its English version (`X.en.md`) next to the French one.

---

## Contents

[The project at a glance](#the-project-at-a-glance) · [For non-specialists](#for-non-specialists) · [The building blocks](#the-building-blocks) · [Project status](#project-status-updated-2026-11-06) · [What is done](#what-is-done) · [What remains](#what-remains) · [Structuring choices](#structuring-choices-and-why) · [Known limits](#known-limits-what-the-proof-does-not-cover) · [Possible improvements](#possible-improvements) · [**More: Aizelin Lab**](#more-aizelin-lab-watching-the-processor-work) · [Repository layout](#repository-layout) · [Getting started](#getting-started)

## The project at a glance

```
C programs ──CompCert──┐
Microkernel ──bedrock2─┴─► RV32 binary ──(riscv-coq: ISA spec)──◄── Kami processor (refinement proof)
                                                                       │ extraction
                                                                       ▼
                                                        Bluespec → Verilog (RTL) ──Yosys──► gate netlist ──nextpnr──► ECP5 FPGA (ASIC as an extension)
```

Every arrow is either a Rocq theorem or a gap explicitly listed in [docs/tcb.md](docs/tcb-full.en.md) (English summary: [docs/tcb.en.md](docs/tcb.en.md)). That document is the measure of the project's honesty: **as long as a gap is not closed, it is listed there**. We never write “verified end to end” without citing the list of axioms in `docs/tcb.md`.

| | |
|---|---|
| **Processor** | RV32I + M + Zicsr, precise traps, timer interrupt, 4-entry PMP (data **and** fetch) |
| **Proofs** | 3 standard axioms for the foundation (`end2end_lightbulb`) and for the final theorem `KHw.hw_system`; 2 for the software part alone (`KFinalC.system_from_reset_C`); no admitted lemma, no non-standard axiom |
| **Silicon** | ≈ 50,000 LUT4 on an ECP5-85k, 5.8 MHz, gate-level simulation identical to the RTL |
| **Software** | microkernel (processes, messages, round robin) + 2 C programs in U mode |
| **Tests** | riscv-arch-test (I, M, `privilege`): 55 tests, same signature as Sail on all 55 and as QEMU on 54 (the 55th only differs by an absolute address); random differential tests against an independent reference |
| **Final theorem** | `KHw.hw_system`: every execution of the pipelined Kami processor (the one extracted to Verilog) from power-on, with the real image in memory, is that of a machine every execution of which chains as many phases of the system as one wants; with the abstract link of every phase (the same execution `KIso.CRun` for all phases, abstract isolation applicable): `KHwL.hw_system_abs`; with the memory isolation of every phase (no process writes into the other's RAM): `KHwIso.hw_system_iso`; what the system writes on its output port (exactly a prefix of “Hello from CompCert\n” repeated, nothing else): `KHwOut.hw_output`; and that it moves forward (on the specification machine, for every `n`, every execution writes `n` characters): `KLive.system_output_live`, and from any point of a processor trace the rest of the output is unavoidable at the specification level: `KHwLive.hw_output_live`; and the pipelined processor itself produces it: every trace from power-on extends to a trace that writes as many characters of the message as one wants, and nothing else: `KHwProg.p4mm_output_progress`, `KHwProg.hw_output_progress`; software part alone: `KFinalC.system_from_reset_C` |

## For non-specialists

We build a small computer whose processor is not only *tested*: we have *proved by computer* that it does exactly what its official description says. The work consists in adding to it, one by one, the capabilities needed to run a real system (multiplication, handling of accidents, interrupts, a clock, then memory protection), redoing the proof at each addition. A test shows that a bug was not found; a proof shows that it does not exist, within the scope of its assumptions, which the project lists in black and white.

## The building blocks

The name **Aizelin** refers to the whole stack. Each layer has a working name, to talk about one without the other:

| Block | Role | Where |
|---|---|---|
| **Aizelin Core** | the proved RISC-V processor (Kami → Verilog → gates → FPGA) | `proofs/priv/`, `hw/`, `patches/kami/` |
| **Aizelin Kernel** | the proved microkernel (bedrock2) and its execution model | `sw/kernel/`, `proofs/kernel/` |
| **Aizelin User** | the user programs compiled by CompCert | `sw/user/` |
| **Aizelin Lab** *(Laboratory mode)* | the interface that shows the processor and the kernel at work: instruction-by-instruction replay of a simulated execution, every event linked to the Rocq statements that cover it ([lab/](lab/README.en.md)) | see [More](#more-aizelin-lab-watching-the-processor-work) |

## Project status (updated 2026-11-06)

| Milestone | Subject | Status |
|---|---|---|
| J0 | Environment (WSL2, opam, bedrock2 building) | **done** (2026-10-10) |
| J1b | Close the proof gaps of the foundation (disabled proofs, admitted lemmas) | **done** (2026-10-10): no non-standard axiom left |
| J1 | Reproduce the lightbulb demo + gap audit | **done** (2026-10-12) |
| J2 | RTL → gates, equivalence, FPGA | **largely**: synthesis, place and route, gate-level simulation, architecture tests; unbounded RTL↔netlist equivalence did not succeed (C3: eqy, ABC, rIC3 without a verdict; bounded check of 140 cycles from reset with M); RVFI/riscv-formal and a test on a board remain |
| J3 | CPU extensions | **done**: M, Zicsr, precise traps, interrupts (timer; software until `isa-conf`, 2026-10-29, where `mip.MSIP` becomes read-only as the ISA wants), PMP memory protection on data and on fetch (C4b), reconfigured per process (C4a); T-priv proved |
| J4 | Execution model of the kernel | **done**: `trap_entry`, `trap_exit`, trampoline proved at ISA level |
| J5 | Proved microkernel | **done**: bedrock2 kernel proved against an abstract specification, compiled, isolation theorem |
| J6 | CompCert user programs | **done**: two processes exchanging a message through the kernel, demo on the RTL (Verilator), translation validator, `boot.s` proved, U-mode confinement |
| J7 | CompCert ↔ riscv-coq bridge | **done for the scope “binary of the two programs”**: `UT` proved on the machine code, linked to the chaining of phases; kernel safety `KSafe imgP` proved (J8 B3) |
| J8 | End-to-end theorem | **composed with the processor (2026-10-25)**: `KHw.hw_system` — every trace of the pipelined processor `p4mm` from power-on, memory initialised with the image, is the MMIO log of a machine that satisfies the system invariant (3 standard axioms), with the abstract link of every phase in `KHwL.hw_system_abs`, process memory isolation in `KHwIso.hw_system_iso` and the output in `KHwOut.hw_output` (C6: port 0x1001200c only receives `msg[0] << 16`, `msg[1] << 16`, … in order, a prefix of the repeated message); its liveness in `KLive.system_output_live` (C7, on the specification machine), from any point of a processor trace in `KHwLive.hw_output_live`, and on the pipelined processor itself in `KHwProg.p4mm_output_progress` (T14, 2026-10-27: every trace extends to a trace that writes at least `n` characters, for every `n`); software part: `KFinalC.system_from_reset_C` (2026-10-24): from any reset state (pc 0, M mode, valid CSRs, defined registers) whose RAM equals the bytes of `program0..3.hex` transcribed into Coq, every execution goes through `boot.s`, reaches a good state, and every execution from that state chains as many complete phases as one wants (`LiveC`: the phases are those of the execution; the former `system_from_reset`/`Live` only linked the first one, finding and correction of 2026-10-24 in `docs/tcb.md`); the initial state of the Kami processor is linked to that reset machine (`KamiPrivEnd.prelated_init`, `p4mm_priv_sound`: T-priv on every execution from power-on); the composition of the two is `KHw.hw_system` |
| J9 | ASIC (extension) | **study done (2026-11-02)**, no fabrication: core placed and routed with LibreLane and sky130 (16 KiB instruction memory in SRAM macros), 5.83 mm², 7.3 MHz at the typical corner, routing and KLayout DRC without errors, gate-level simulation identical to the RTL; on 2026-11-05, Magic DRC by tiles (partial: 360 `li.6` violations, all due to the lightening of the layout, SRAM macros excluded) and lightened KLayout LVS (netlists match) ([docs/j9-asic.en.md](docs/j9-asic.en.md)) |
| Lab | Aizelin Lab (visualisation) | **steps 1 to 4 done (2026-10-27)**: trace of the retirements taken from the Verilator simulation (`verif/lab/tb_lab.v`, `scripts/lab-trace.sh`), replay page `lab/index.html` (instruction, registers, memory, output, system calls and process switches, stepping, breakpoints); step 6 done for the system's events (2026-10-28); **3D view** the same day (clickable board and chip, blocks lit cycle by cycle, an instruction followed to the PC, guided tour, five bare programs and a program written in the page, all checked against the extracted specification and Sail), then a datasheet-and-blueprint design, a descent to the silicon on the real placement, a WebAssembly simulator and an assembler in the page, and an English mode; then (2026-10-29) bare programs at gate level, a quiz, an export as a self-contained page (`scripts/lab-export.py`), the pipeline of the whole demonstration and a sixth bare program, `pmp` (user mode and PMP, access faults); then (2026-10-30) a seventh, `minuteur` (timer interrupts without accessing the CLINT, replayed against the specification and Sail), and an eighth, `asynchrone` (an interrupt that falls among memory accesses, taken at the next instruction); step 5 (FPGA board) to do, see [More](#more-aizelin-lab-watching-the-processor-work) |
| Spec | Executable specification | **done (2026-10-28)**: the step of the privileged specification, computed and proved conformant (`SpecExec`), extracted to OCaml; it replays the simulated executions of the Verilog (two Lab traces, 1,100 random programs: no discrepancy), runs 55 riscv-arch-test tests, 54 of them with the same signatures as QEMU (the 55th only differs by an absolute address; `fence` and `misa` modelled on 2026-10-28, [scoping](docs/misa-fence-cadrage.en.md)), and every computation from the verified image writes only a prefix of the message (`KSpecRun.spec_run_output`); [docs/spec-executable.md](docs/spec-executable.en.md). **Checked against the official Sail model** (same day): same signatures on the 55 tests, same final memory on 1,000 random programs of the common domain, deviations from the ISA outside that domain listed; [docs/spec-sail.en.md](docs/spec-sail.en.md) |

Details, dates and exit criteria: [PLAN.md](PLAN.en.md). Summary report for readers outside the project: [docs/rapport-aizelin.md](docs/rapport-aizelin.en.md). Technical logs: [docs/j3b-zicsr-traps.md](docs/j3b-zicsr-traps.en.md), [docs/j4-modele-noyau.md](docs/j4-modele-noyau.en.md), [docs/j5-micronoyau.md](docs/j5-micronoyau.en.md), [docs/j6-programmes-utilisateur.md](docs/j6-programmes-utilisateur.en.md), [docs/j8-theoreme-final.en.md](docs/j8-theoreme-final.en.md) (the final theorem: chain, invariants, assumptions, reproduction). Documents that have an English version carry a link to it at the top (`*.en.md`); the others are in French.

## What is done

- **A foundation that is really verified.** The theorem of the bedrock2 demo (`end2end_lightbulb`) published upstream depended on a “cheating” axiom and 4 admitted lemmas. We re-enabled 19 disabled proofs, repaired 2 files, proved the 4 lemmas. Result: **3 standard axioms of classical logic**, nothing else.
- **Hardware chain.** Kami → Bluespec → Verilog (identical in simulation to the Verilog shipped in 2020), Yosys synthesis, nextpnr place and route (ECP5-85k), gate-level simulation, RTL↔netlist equivalence only bounded (12 cycles without M, 140 cycles from reset with M, program memory cut; no unbounded equivalence, T4). About 50,000 LUT4, 5.8 MHz.
- **Privileged processor.** M extension, Zicsr, precise traps, timer interrupt (`mip.MSIP` read-only since `isa-conf`), four-entry PMP. Two theorems coexist: **T-user** (the demo, unchanged) and **T-priv** (a step of the hardware corresponds to a step of the privileged specification). Random differential tests against an independent reference; riscv-arch-test (I, M, `privilege`): 54 tests out of 55 identical to QEMU, the last one only differing by an absolute address. `misa` reads `0x40101100` (RV32, I, M, U mode).
- **Kernel.** A microkernel (processes, message queues, round-robin scheduler) written in bedrock2, proved against an abstract specification, compiled by `compiler_correct`, with the trap entry/exit stubs and `boot.s` proved at ISA level. The conformance of the compiled code, of the cycle of a trap (`trap_cycle`) and of the confinement of user mode by the PMP (`user_phase_cycle`) is proved, with 2 standard axioms.
- **User programs.** A producer and a consumer written in C, compiled by CompCert, run in U mode under PMP and exchange “Hello from CompCert” character by character; the demo runs on the RTL. A **translation validator** (riscv-coq's decoder) checks that the binaries contain exactly the instructions of the `.s` files.
- **Safety of the programs (J7).** For these two binaries, every execution in U mode ends with a trap taken at one of the four `ecall`s, with the expected registers and memory (`user_UT`). This proof is plugged into the chaining of phases: from `boot.s`, every execution chains as many complete phases (user program, kernel cycle) as one wants, and these are the phases of the execution (`KChain9.liveC_all`, `KFinalC.system_from_reset_C`; the former `boot_live2`/`Live` only linked the first one, see `docs/tcb.md`).
- **End-to-end theorem, composed with the processor (J8).** Every trace of the pipelined Kami processor from power-on, memory initialised with the real image, is the log of a machine that satisfies the system invariant (`KHw.hw_system`). No process writes into the other's RAM (`KHwIso.hw_system_iso`). The output port only receives a prefix of “Hello from CompCert” repeated (`KHwOut.hw_output`), and every trace extends to a trace that writes as many of its characters as one wants (`KHwProg.hw_output_progress`, T14 closed on 2026-10-27). Axioms: the 3 standard ones, within the gaps of `docs/tcb.md`.
- **Aizelin Lab.** A local web page replays a simulated execution of the processor: a 3D FPGA board where every component explains itself, the processor whose blocks light up cycle by cycle, an instruction followed to the PC's screen, a guided tour, a descent through the FPGA's real placement to a LUT, its transistors and the silicon; and, in detailed mode, pipeline, registers, memory, the kernel's system calls, output, a security mode where the PMP refuses an access. You choose the program: the verified image, eight bare programs, or your own, written in the page and simulated on the Verilog, by a local service or in the browser itself (Verilog compiled to WebAssembly). In French or in English ([lab/](lab/README.en.md)).
- **Programs at the gate level.** The final processor (M, traps, PMP, `isa-conf2` included), synthesised for the ECP5, runs the Lab's eight bare programs with the same outputs, at the same instants, as the RTL, timer interrupts included (2026-11-03); in its version from before `isa-conf`, it also ran the random programs of the differential test (CSRs, traps, software and timer interrupts, U mode, PMP) with the same final memory at the same cycle ([docs/j2-synthese-ecp5.md](docs/j2-synthese-ecp5.en.md) §3 quinquies and §3 sexies): a simulation, not a proof (T4 stays open).
- **Executable specification.** The step of the privileged specification is also a program, proved to conform to the specification of the theorems (`SpecExec.exec_step_outcome`, `exec_step_sound`) and extracted to OCaml. It replays the simulated executions of the generated Verilog: on the demo, 53,972 instructions, 34,000 register writes and 46 characters identical; on a modified image, the same 31 PMP faults; on 1,100 random programs (CSRs, traps, interrupts, U mode, PMP), the same registers, the same bytes stored on the bus, the same traps and interrupts. It also runs 55 riscv-arch-test tests (I with `fence`, M, `privilege` with its traps), 54 with the same signatures as QEMU and the last one like the hardware ([docs/spec-executable.md](docs/spec-executable.en.md), `scripts/spec-check.sh`, `scripts/spec-random.sh`, `scripts/arch-test.sh`). And the official model of RISC-V International, Sail, configured like the core, gives on these 55 tests the same signature as the hardware and the specification, and the same final memory on 1,000 random programs; the comparison brought to light, outside that domain, deviations of the specification from the ISA, now listed ([docs/spec-sail.md](docs/spec-sail.en.md)).

## What remains

1. ~~`KSafe`~~ **done (2026-10-22, `KSafeImg.ksafe_img`)**; ~~link to the bytes of the `.hex`~~ **done (2026-10-24, `KImageHex2.dynboot_hex` on the transcribed bytes; `scripts/check-image.py` remains an independent check)**.
2. ~~**J8**~~ **done**: the system is composed with the pipelined Kami processor (`KHw.hw_system`, 2026-10-25), with the abstract link of every phase, process memory isolation, the output (C6), its liveness (C7) and the progress of the processor itself (T14, `KHwProg.p4mm_output_progress`, 2026-10-27). Outside the proof remain the gaps of [docs/tcb.md](docs/tcb-full.en.md): privileged specification written by hand (T2), Kami → Verilog extraction (T3; mitigated on 2026-10-31: each stage of the generated Verilog — fetch, decoding, execution with M, memory, control, retirement, traps, CSRs — is confronted rule by rule with the ISA, Kami's rules and the privileged specification by SymbiYosys, and the epoch invariant is proven by induction, [docs/t3-m-formel.en.md](docs/t3-m-formel.en.md); then the `bsc` scheduler verified on 2026-11-03 and the fidelity of the 24 rules of `mkTop.v` to those of `p4mm` on 2026-11-04; T3 stays open, mitigated: its exact state is in `docs/tcb.md`), synthesis (T4, T5), peripherals of `system.v` (T6; mitigated on 2026-10-30: RAM, CLINT, decoding, serial transmitter and the `FIFO2` queues of `Top.bsv` formally verified by SymbiYosys, the RAM against Kami's memory, and the generated processor proven to respect `system.v`'s protocol, then the composition of the two proven as one block, [docs/t6-system-formel.en.md](docs/t6-system-formel.en.md)); the `.hex` → Coq transcription is checked by `hex-to-coq.py --check`, not proved.
3. **Remaining J2**: unbounded equivalence, RVFI + riscv-formal, UART, test on a board (ECP5-5G Evaluation Board chosen on 2026-10-30, not yet received; bitstream built on the final Verilog, [hw/fpga/README.md](hw/fpga/README.en.md)).
4. **Aizelin Lab**: steps 1 to 4 done on 2026-10-27 ([lab/](lab/README.en.md)); step 6 done for the system's events on 2026-10-28 (every retirement linked to its statements, every pass through the kernel checked on the trace against `Kernel.kernel_trap_ok` and `AbsKernel.step`: 183 out of 183 in the demo); 3D view, guided tour and programs (bare or written in the page) the same day; remaining: traces taken from the FPGA board (step 5) and, for step 6, the kernel's compiled code instruction by instruction, see [More](#more-aizelin-lab-watching-the-processor-work).
5. ~~**J9**~~ **study done (2026-11-02)**: ASIC, [docs/j9-asic.en.md](docs/j9-asic.en.md); lightened KLayout LVS done on 2026-11-05 (netlists match, SRAM macros as black boxes); Magic DRC done by tiles on 2026-11-05 (360 `li.6` violations, all due to the lightening; SRAM macros excluded); a Magic DRC of the full layout remains (machine too small) and, to fabricate, a shuttle (§8 of the same document).
6. ~~**Specification**: model `misa` and `fence`~~ **done (2026-10-28, [scoping](docs/misa-fence-cadrage.en.md) §5)**: `misa` reads `0x40101100` in the hardware and the specification (instead of `0xFFFFFFFF` and a platform failure), `fence` is a nop in riscv-coq; the proofs of the CSRs and of T-priv were redone; the whole `privilege` suite of riscv-arch-test is run by the specification.
7. **End of project** (2026-11-06; details in the section “End of project: what remains” of [PLAN.en.md](PLAN.en.md)): T3 stays open, mitigated (palier 8 of the printer is merged; the text printer remains outside the proof); Aizelin Lab already redone on the final `isa-conf2` Verilog (2026-11-03), to be refreshed only if the Verilog is regenerated; trial on the ECP5-5G Evaluation Board, which the user still has to receive; complete final reproduction from a fresh clone (`scripts/kernel-build.sh`: 12 h 05 on record for T14.5); migration to `github.com/aizelin`, to be created by the user; leads not started: unbounded RTL↔netlist equivalence (T4), RVFI + riscv-formal (set aside), the `core10` ASIC flow; out of reach: real time, `mcycle`/`minstret`, the F and D extensions.

## Structuring choices (and why)

- **Foundation**: [mit-plv/bedrock2](https://github.com/mit-plv/bedrock2) (4-stage Kami CPU proved equivalent to riscv-coq, proved bedrock2 → RISC-V compiler, theorem of the “lightbulb” demo). We reproduce it, then extend it. → [ADR-0001](docs/decisions/ADR-0001-socle-bedrock2.en.md)
- **Silicon**: ECP5 FPGA first (open toolchain), ASIC later. → [ADR-0002](docs/decisions/ADR-0002-cible-fpga-ecp5.en.md)
- **Compilers**: bedrock2 for the kernel, CompCert for the user programs. → [ADR-0003](docs/decisions/ADR-0003-compilateurs.en.md)
- **Environment**: WSL2 + Ubuntu 24.04, pinned versions (Rocq 9.2.0, OCaml 4.14.2, bedrock2 `f3d6551`, CompCert 3.18). → [ADR-0004](docs/decisions/ADR-0004-environnement-wsl2.en.md)
- **Isolation through hardware traps** (option A of [ADR-0005](docs/decisions/ADR-0005-isolation-apres-j3a.en.md)) rather than a cooperative kernel.
- **Two theorems rather than one**: T-user keeps the demo's theorem intact, T-priv carries the privileged specification; what is already proved is never broken.
- **Single-cycle combinational division** for the M extension: the simplest to prove; price: frequency ≈ 6 MHz.
- **Permissive specification of interrupts**: the hardware *may* delay an interrupt; no latency guarantee. The timer wire is an **oracle**: the theorems hold whatever the timer does.
- **PMP with non-writable code (2026-10-21).** The compiled kernel keeps executable only the addresses of its `Rexec`; for the user code to remain so from one cycle to the next, it enters it, hence the kernel's footprint, hence it must be out of reach of U-mode writes. `boot.s` sets `[0x2000, 0x4000)` to read-execute (code and rodata of the two programs), `[0x4000, 0x10012000)` to read-write (user RAM: stacks at 0x6000 and 0x8000), and the output port to read-write. Price: with four TOR entries, the whole range `[0x4000, 0x10012000)` is writable, including addresses outside RAM.
- **Scope of J7: the binary of the two programs.** `UT` is proved directly on the decoded instructions of the machine code (checked against the binary by `scripts/check-progs.sh` and the validator), without CompCert's semantics: the link “CompCert Asm ↔ binary” remains that of the validator. Chosen rather than a general simulation theorem, much more costly, which these two programs do not need.
- **The kernel advances the saved `pc` by 4** (`ctxs_trap`) and `syscall` only modifies `a1`: this is what makes the resumption point of each process known.
- **A gap is never hidden**: everything assumed without proof is in `docs/tcb.md`, and a commit that opens or closes a gap modifies that file.

## Known limits (what the proof does not cover)

Detailed and up-to-date list: [docs/tcb.md](docs/tcb-full.en.md), summarised in English in [docs/tcb.en.md](docs/tcb.en.md). The main ones:

- **Unproved tools**: Rocq's kernel, the Kami → Bluespec extraction, `bsc`, Yosys, nextpnr, the FPGA, the GNU assembler (words of `boot.s`), CompCert (its semantics is not linked to riscv-coq; an ABI with floating point this CPU does not have, integer programs only; non-commercial licence).
- **Specification written by hand** for privileged traps, interrupts and the PMP (riscv-coq has none): checked by differential tests, QEMU and Sail, not by a proof of faithfulness. riscv-coq is patched for the PMP CSRs and for `fence` (a nop).
- Kernel safety `KSafe imgP` proved (J8 B3); layout of the image and boot state proved on the real bytes of the image (`KImageHex2.dynboot_hex`, 2026-10-24). `hw_ok` at power-on and defined registers: true of Kami's initial state (`KamiPrivEnd.prelated_init`), composed with `KFinalC.system_from_reset_C` in `KHw.hw_system` (A5, 2026-10-25); the `.hex` → Coq transcription is checked by `scripts/hex-to-coq.py --check`, not proved.
- **Isolation between the two processes** (C4a, C4b, C4c): the PMP (addresses included) is reconfigured at every process switch by a routine specific to the process, and checks data and fetch; a process reads and executes only its own code, writes only its stack (or the port, for the consumer), and no execution of the system changes the other's RAM (`KHwIso.hw_system_iso`). Remaining: the consumer may write the whole range `[0x6000, 0x10013000)` (its stack and the port, nothing else is wired there), and the confinement of reads and of fetch is a local lemma about the PMP (`user_load_confined`, `user_fetch_confined`), not a statement about the execution; and the abstract model `KIso` assumes that an abstract user step only changes the context of the current process (`CUser`, [docs/tcb.md](docs/tcb-full.en.md)).
- **Asynchronous interrupts not modelled** in U-mode safety (masked in practice); **no latency guarantee**: the output is a prefix of the expected output (`KHwOut.hw_output`), it moves forward on the specification machine (`KLive.system_output_live`), and the pipelined processor produces it (`KHwProg.p4mm_output_progress`, gap T14 closed on 2026-10-27, `docs/t14-progres-pipeline.md`): every trace extends, through a finite sequence of steps of Kami's semantics, to a trace that writes at least `n` characters, for every `n`. These are Kami steps, not cycles: the only timing data is the measurement in simulation (never more than 8 cycles without a retired instruction over 10 million cycles). And Kami's semantics always admits a trace that does nothing: that the scheduler generated by `bsc` fires every enabled rule at every cycle is not formalised (gap T3).
- **Deviations from the ISA** (deliberate, listed): `mip.MTIP` read as 0, `wfi` without effect, direct `mtvec` only, no S mode; `mcycle`/`minstret` read as 0 (no counters). **Brought to light by the official Sail model** (2026-10-28) then **fixed in the hardware and the specification, proofs redone** (`isa-conf`, [docs/spec-sail.md](docs/spec-sail.en.md) §4): non-existent CSRs trap (map of Sail's 129 CSRs), existing CSRs without a register read as 0, `mip.MSIP` read-only (a single core: no more software interrupt), `mtvec.MODE` legalised, `fence`/`fence.i` with reserved fields executed, `mtval` of a 16-bit instruction, `pmpcfg` W without R legalised. No program of the system exercised them. Then (`isa-conf2`, 2026-10-30, [docs/isa-conf2-cadrage.md](docs/isa-conf2-cadrage.en.md)): `sfence.vma`, `uret` and `sret` raise the illegal instruction (before: `sfence.vma` and `uret` without effect, `sret` in M mode not defined by the specification); `mstatus.TW` writable (batch B); `mstatus.MPRV` writable and effective on the PMP of data accesses (batch C, 2026-11-03).
- **Low frequency** (≈ 6 MHz), ≈ 60 % of the chip, no test on a real board.
- **Reproducibility**: full build ≈ 90 minutes; `scripts/j0-build.sh` not idempotent on an already patched tree; verified from a fresh clone at every step (see `docs/tcb.md`).

## Possible improvements

- **Frequency**: replace the combinational division with a multi-cycle divider (requires stalling the execute stage, hence redoing proofs of the pipeline), or split the critical path.
- **Area**: reduce the number of LUTs (division, buffers, privileged registers), the chip being already at ≈ 60 %.
- **Interrupts**: readable `mip.MTIP` (a register instead of the oracle alone), vectored `mtvec` (A3.3), interrupt before a load/store (requires the PMP's second hook), external sources (`MEIP`).
- **Proofs**: replace selections by hypothesis number (fragile at every addition of a register) with selections by structure; speed up the builds (the file `KamiRiscvStep.v` alone takes ≈ 15 to 35 minutes).
- **Verification**: unbounded RTL↔netlist equivalence (`eqy`), RVFI + riscv-formal, test on an ECP5-5G Evaluation Board ([hw/fpga/README.md](hw/fpga/README.en.md)).
- **Tooling**: make `j0-build.sh` idempotent, generate the patches from a single reproducible script, continuous integration that replays the clean build.
- **Isolation**: more than four PMP regions if the kernel requires it; fetch is already checked (C4b).

---

## More: Aizelin Lab, watching the processor work

> **3D view (2026-10-28).** The page opens on a 3D ECP5-5G Evaluation Board: every component is clickable and explains itself, the FPGA opens onto the inside of the processor, and further down onto the real placement of the FPGA, a tile, a LUT with its real truth table, its transistors and the silicon. In *Real time* mode, each block lights up when it works, cycle by cycle; in *Follow an instruction* mode, a glowing token follows the real path of an instruction to the PC's terminal, the LEDs and the bulb. You choose the program loaded at power-on: the verified image, one of five bare programs (text, bulb, arithmetic, sort, exceptions; eight since 2026-10-30), all replayed without a discrepancy against the specification of the theorems, or your own, assembled and simulated on the Verilog in the browser. Details in [lab/](lab/README.en.md).
>
> **Status (2026-10-28): steps 1 to 4 done, step 6 done for the system's events, in Laboratory mode.** [lab/](lab/README.en.md) replays a simulated execution of the processor: retired instruction and its explanation, pipeline cycle by cycle with the rules of `p4mm` that fire, registers, memory, output port, system calls and process switches, security mode (access refused by the PMP), timeline of the whole execution, stepping forward and backward, breakpoints. Every event cites the Rocq statements that cover it; every pass through the kernel is checked on the trace against `Kernel.kernel_trap_ok` (183 out of 183 in the demonstration); every rule of the pipeline is linked to the rule of the specification `proc` that simulates it; and the traces provided are replayed without a discrepancy against the specification extracted from Coq. Step 5 remains (traces from the FPGA board). Nothing here changes a proof or a file of the processor.

The project is read with Rocq and Verilog. **Aizelin Lab** is a local web application that makes the stack understandable to someone who can read neither: you launch a program and you *see* the processor run it, cycle after cycle, instead of reading a terminal.

### Six features

1. **The processor lighting up instruction by instruction.** The active blocks (program counter PC, decoder, registers, ALU, memory) light up at every cycle. For `12 + 30`, you see both operands reach the ALU, the computation happen and the result go back to the destination register.
2. **Slow motion and stepping.** Pause, advance one cycle, go back in history, speed up. You select an instruction and the interface explains what happens, useful to understand errors and dependencies between instructions.
3. **Live memory.** Addresses, values, registers, areas reserved for the kernel and the programs. When an instruction reads or writes, the area comes alive. Detailed view in hexadecimal and decimal.
4. **The microkernel like a film.** Several programs run: the kernel gives the processor to a process, which sends a message, another receives it, the scheduler switches processes. System calls, interrupts and context switches become visible. With the producer and consumer demo, you see “Hello from CompCert” travel character by character.
5. **Security mode.** An illegal memory access is triggered on purpose and you watch the reaction: detection by the PMP, trap, handling by the kernel. The interface says which property is tested and points to its proof.
6. **The FPGA board itself.** Representation of the hardware logic, resources used, cycle counters, events recorded on the board, and comparison between what the simulation says and what the FPGA really does.

### Two modes, depending on the source of the data

| Mode | Source | Advantage | Difficulty |
|---|---|---|---|
| **Laboratory** (simulation) | The RTL runs in Verilator. A small simulation program collects PC, instruction, registers, ALU state, memory accesses at every cycle. | The whole execution is recorded and replayed at will (going back is free). Best starting point. | low to medium |
| **Hardware** (real FPGA) | A debug module writes a selection of signals and events into a circular buffer, sent to the PC over USB or UART. | See the real silicon, compare with the simulation. | high: limited bandwidth, not everything can be sent at every cycle, what is recorded must be chosen |

### The most original feature: linking the animation to the proofs

Clicking the ALU block during the execution shows:

- **Observed event**: multiplication instruction executed.
- **State before / after**: values of the operands and of the destination register.
- **Specification**: expected result according to the RISC-V model (riscv-coq).
- **Tests**: results of the relevant differential and architecture tests.
- **Proof**: link to the relevant Rocq theorem, when the correspondence between the component and the proof has been established (for example `kamiStep_priv_sound`, `user_store_confined`, `system_from_reset_C`).

**Rule of rigour:** an animation shows an *observed event*; a theorem proves a *property within its assumptions*. The interface must never suggest that every event shown has been individually proved. Every link to a proof also shows its assumptions, taken from [docs/tcb.md](docs/tcb-full.en.md).

### Order of development

| Step | Goal | Difficulty |
|---|---|---|
| 1 | Read a Verilator trace and display PC, instruction and registers | low to medium — **done** (2026-10-27) |
| 2 | Animate the blocks and the data flows | medium — **done** (2026-10-27) |
| 3 | Add memory, breakpoints and replay | medium — **done** (2026-10-27) |
| 4 | Show the processes and system calls of the microkernel | medium to high — **done** (2026-10-27; actions decoded like the kernel on 2026-10-28) |
| 5 | Collect traces from the physical FPGA | high — to do (no board) |
| 6 | Link the events to the formal proofs | high, potentially a research contribution — **done for the system's events** (2026-10-28: statements per event, passes through the kernel checked against `Kernel.kernel_trap_ok`, rules of `p4mm` linked to `proc`); remaining: the kernel's compiled code instruction by instruction |

### Other ideas

- **Quiz mode**: predict the register after three instructions, then check. *Done on 2026-10-29 in the detailed lab, the answer being the value written by the Verilog, see [lab/](lab/README.en.md).*
- **Comparator**: two executions side by side (simulation and logic gates, or with and without PMP) with the first divergence highlighted. *Done for two simulation traces, see [lab/](lab/README.en.md).*
- **Export**: an execution shared as a trace file + a self-contained page, to show the project without installing Rocq. *Done on 2026-10-29: `scripts/lab-export.py` writes the page, its traces and the simulator into a single HTML file, see [lab/](lab/README.en.md).*

---

## Documentation in English

The French documents remain the reference; these have an English version:

- **Overview and trust**: [roadmap and assessment](PLAN.en.md) · [final theorem](docs/j8-theoreme-final.en.md) · [trusted base, summary](docs/tcb.en.md) and [full dated log](docs/tcb-full.en.md) · [state of the art](docs/etat-de-l-art.en.md) · [architecture](docs/architecture.en.md) · [references](docs/references.en.md) · [gap analysis of the starting point](docs/gap-analysis.en.md) · [research brief on novelty](docs/recherche/c4s-projet.en.md)
- **Results**: [output correctness (C6)](docs/c6-sortie.en.md) · [output liveness (C7)](docs/c7-vivacite.en.md) · [memory isolation (C4)](docs/c4-isolation-memoire.en.md) · [executable specification](docs/spec-executable.en.md) · [checked against Sail](docs/spec-sail.en.md) · [`misa` and `fence`](docs/misa-fence-cadrage.en.md) · [pipeline progress (T14)](docs/t14-progres-pipeline.en.md) · [RVFI + riscv-formal evaluation](docs/c3-eqy/rvfi-evaluation.en.md) · [references on RTL↔netlist equivalence](docs/c3-eqy/references.en.md)
- **Milestone logs**: [J1 lightbulb demo](docs/j1-demo-ampoule.en.md) · [J2 RTL to gates](docs/j2-synthese-ecp5.en.md) · [J3a M extension](docs/j3a-extension-m.en.md) · [J3b privileged mode: Zicsr, traps, interrupts, PMP](docs/j3b-zicsr-traps.en.md) · [J4 kernel execution model](docs/j4-modele-noyau.en.md) · [J5 microkernel](docs/j5-micronoyau.en.md) · [J6 CompCert user programs](docs/j6-programmes-utilisateur.en.md)
- **Decisions**: [ADR-0001](docs/decisions/ADR-0001-socle-bedrock2.en.md) · [ADR-0002](docs/decisions/ADR-0002-cible-fpga-ecp5.en.md) · [ADR-0003](docs/decisions/ADR-0003-compilateurs.en.md) · [ADR-0004](docs/decisions/ADR-0004-environnement-wsl2.en.md) · [ADR-0005](docs/decisions/ADR-0005-isolation-apres-j3a.en.md)
- **Using it**: [setting up WSL2](docs/setup-wsl.en.md) · [Aizelin Lab](lab/README.en.md) · [changing PC](docs/migration-nouveau-pc.en.md) · [FPGA build without a board](hw/fpga/README.en.md)

Every document of the repository now has an English version, except `CLAUDE.md` (the working instructions for Claude Code, kept in French). `scripts/check-docs.py` checks this rule: every translation present, language links under the titles, no broken link, English documents pointing to English versions, and with `--depuis REV` every French change carried over into English.

## Repository layout

```
PLAN.md        roadmap (milestones J0–J9), deviations from the plan, assessment
docs/          architecture, trusted base (tcb.md), gap audit, milestone logs, ADRs (in French)
env/           reproducible installation (setup-ubuntu.sh, pinned versions, .wslconfig)
deps/          dependencies as git submodules (bedrock2, CompCert; fetched under WSL)
patches/       versioned changes to Kami (patches/kami/) and bedrock2 (patches/bedrock2/)
proofs/priv/   privileged platform and theorems T-priv / invariant of T-user (inserted by scripts/mk-priv-bridge.sh)
hw/rtl/        hand-written Verilog sources (clint.v, uart_tx.v, ecp5_top.v), formally verified together with system.v (verif/formal/, scripts/formal-system.sh, replayed by the light CI .github/workflows/verif-legere.yml); the generated Verilog is not versioned, except for the frozen copy verif/formal/gen/ that the CI verifies
verif/         tests: random program generator (rv32i-random), architecture tests, Aizelin Lab traces (lab/, bare programs in lab/prog/), replay against the extracted specification (spec/)
scripts/       build (j0-build.sh), Verilog regeneration, synthesis, place and route, tests, check of the bilingual docs (check-docs.py)
sw/            kernel/ (bedrock2 + asm stubs), user/ (C for CompCert), boot/
lab/           Aizelin Lab: 3D view and trace replay page (index.html), example traces (traces/)
```

## Getting started

1. Install WSL2 and Ubuntu 24.04: [docs/setup-wsl.en.md](docs/setup-wsl.en.md) (administrator rights + reboot).
2. In WSL: `bash env/setup-ubuntu.sh` (versions in `env/versions.env`).
3. Clone the repository **on WSL's ext4** (not under `/mnt/c`, too slow), then `bash scripts/j0-build.sh` (≈ 90 minutes, 6 cores): applies the patches, builds everything, prints the list of axioms of `end2end_lightbulb`.
4. `bash scripts/regen-verilog.sh` to regenerate the Verilog, then `bash scripts/rv32i-random.sh 40` (and the variants `GEN_CSR=1`, `GEN_TRAP=1`, `GEN_IRQ=1`, `GEN_TIMER=1`) for the differential tests.
5. `bash scripts/demo.sh` to build the image, run the checks and the Verilator simulation (the producer / consumer demo).
6. To watch the processor work without building anything: `python3 -m http.server 8765 --directory lab`, then open `http://localhost:8765/#en` (Aizelin Lab, example traces provided; `bash scripts/lab-trace.sh` produces a new one after step 5).

## Acknowledgements

Aizelin builds on the work of the MIT PLV team: [bedrock2](https://github.com/mit-plv/bedrock2), Kami and riscv-coq, and on CompCert (INRIA), Yosys, nextpnr and Verilator. Full references are in [docs/references.md](docs/references.en.md). Position with respect to existing work: [docs/etat-de-l-art.en.md](docs/etat-de-l-art.en.md).

## About the name

*Aizelin* is a tribute to [Eugène-Antoine Aizelin](https://fr.wikipedia.org/wiki/Eug%C3%A8ne-Antoine_Aizelin) (1821-1902), a French academic sculptor: a computing stack is shaped here with the same care he gave his material. No connection with him or his heirs. On 2026-10-24, no repository, PyPI, npm or crates.io package bears this name, and no known software or hardware project either. The technical suffix (Core, Kernel, Lab) designates a precise layer without confusing the whole and its parts.
