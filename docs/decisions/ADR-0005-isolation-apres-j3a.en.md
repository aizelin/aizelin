# ADR-0005 — How to obtain process isolation after J3a

[Français](ADR-0005-isolation-apres-j3a.md) · **English** — translation; the French document remains the reference.

- Status: **A chosen on 2026-10-14** by the project owner (“full focus on A, we will change the plan if it really does not work”). B and C remain the documented fallbacks; see the “Decision” section at the end of the document
- Date: 2026-10-14

## Context
J3a is done: the processor refines `run1 RV32IM`, the end-to-end theorem still holds with 3 standard axioms (see [j3a-extension-m.md](../j3a-extension-m.en.md)). The plan continues with “Zicsr + precise traps, timer, U mode + PMP” for a microkernel with isolated processes and preemption.

Reading the code (`gap-analysis.md`, updated on 2026-10-13, and what follows) shows that this path runs into three obstacles of different kinds:

1. **The pipeline is favourable, the proof is not.** A precise trap has the shape of a misprediction (single validation point at the `wb` stage), so the microarchitecture follows. But a fourth class of instruction (“system”) is needed, enumerated by each of the four refinement levels (`pinst`, `pdec`, `p3st`, `p4st`), hence redoing `ProcThreeStInv.v` (897 lines) and the proofs of each step.
2. **The riscv-coq specification is wrong about traps** (five gaps, `gap-analysis.md`) and the theorem's platform (`MinimalMMIO`) models neither CSRs nor modes. Fixing it touches a file on which the whole proof of the bedrock2 compiler depends. The refinement of the processor would be against *another* platform than that of the compiler's theorem: a bridge is needed, or proofs of the compiler must be replayed.
3. **The program memory is a copy frozen at power-on** (`pgm`): no dynamic loading of code. The kernel and its processes must be in the image (compatible with the “static kernel” principle).

New fact from J3a: the method “extend the core, recompile the proof, regenerate the Verilog, test against an independent interpreter and against the official tests” is now well practised and takes on the order of a day for an extension that stays within the three existing classes of instructions. Traps fall outside that case.

## Options

**A. Hardware traps in the core** (initial plan: Zicsr, `ecall`/`mret`, timer, U mode, PMP).
Faithful to the plan and to what a real kernel does. Cost: several months, high risk (obstacles 1 and 2). Result: isolation by verified hardware, preemption.

**B. Isolation in the memory glue, without traps**: a protection unit (base/bound per process) in the glue between the core and the RAM (the `ram`/`system.v` module, already outside the proof, gaps T6/T13), configured through MMIO by the kernel. A violation stops the system (a clean failure). No preemption: cooperative scheduling (`yield` = a function call + an MMIO write).
Cost: a few weeks. Touches neither the riscv-coq specification nor the pipeline proofs. Result: isolation by a small **unverified** block of Verilog (to be tested and specified precisely), cooperative kernel. Compatible with the current end-to-end theorem for the kernel's code (bedrock2, proved).

**C. Cooperative kernel without hardware isolation**: everything in one address space, processes compiled by CompCert, isolation through the correctness of the programs (a program without undefined behaviour does not leave its memory). Cost: the lowest. Result: a verified “executive” (scheduler + IPC), not a system with isolation.

**D. An intermediate step useful whatever the option**: multi-cycle divider (the frequency drops to 5.9 MHz with the combinational division); RVFI port + riscv-formal (probably out of reach of this machine: the bounded check of `mkTop` at 12 cycles already uses 10 GB; not tried); CompCert ↔ riscv-coq bridge (J7), needed in all three options for processes compiled by CompCert.

## Recommendation
**B, preceded by D (multi-cycle divider) if the frequency matters, then C as a first delivery.** Reason: it is the path that most quickly gives an end-to-end executable system (kernel proved in bedrock2, CompCert processes, isolation by a simple and testable unit) while keeping the 3 axioms of the theorem intact. Traps (A) remain the long-term goal, but they require redoing the specification of traps before writing a line of hardware; that work can start by fixing riscv-coq (gaps 1 to 5) and a platform model `MinimalCSRs`, without touching the core.

## What is needed from the user
Choose A, B or C (or something else). The choice changes J3 to J8: A = current plan; B/C = rewriting milestones J3-J5 (milestones J6-J8: CompCert programs, bridge, theorem, remain).

## Decision (2026-10-14)
Option **A**, with a fallback to B or C only if an obstacle proves blocking. Abandonment criteria fixed in advance, so as not to persist: (1) the specification of traps cannot be connected to the platform of the compiler's theorem without redoing the proofs of the bedrock2 compiler; (2) extending the pipeline to a “system” class of instruction requires redoing more than half of `ProcThreeStInv.v` without a reusable pattern; (3) more than four weeks without a first proved refinement of Zicsr.
Split into steps, each delivering hardware + proof + tests: **A1** Zicsr instructions on a small set of CSRs, M mode; **A2** `ecall`/`ebreak`/illegal instruction, `mepc`/`mcause`/`mtvec`, `mret`; **A3** MMIO timer and interrupts; **A4** U mode and PMP. See `docs/j3b-zicsr-traps.md`.

What happened next: option A was carried through (J3b, C4a–C4c), see [README.en.md](../../README.en.md).
