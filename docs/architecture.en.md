# Architecture of the stack

[Français](architecture.md) · **English** — translation of the French document, which remains the reference. It describes the architecture as planned at the start of the project; what has been done since, and what remains outside the proofs, is in [README.en.md](../README.en.md) and [tcb.en.md](tcb.en.md).

## Layers and the theorems that link them

```
(7) User programs (freestanding C)
        │  CompCert: C semantics  ⇒  RISC-V Asm               [proved by CompCert]
        │  bridge CompCert Asm ⇒ riscv-coq binary             [J6: validator; J7: theorem]
(6) Microkernel (bedrock2) + asm trap stubs
        │  compiler.Pipeline.compiler_correct                 [existing in bedrock2]
        │  stubs: direct proof on riscv-coq                   [J4]
(5) RV32 binary executed on the riscv-coq machine (ISA spec)
        │  refinement processor ⇒ ISA spec                    [existing for p4mm, to extend in J3]
(4) Kami processor (p4mm: 4 stages, MMIO)
        │  extraction OCaml → Bluespec → bsc                  [NOT proved; reduced by riscv-formal in J2]
(3) Verilog RTL
        │  Yosys                                              [NOT proved; closed by formal equivalence in J2]
(2) Gate netlist (ECP5 cells, then sky130/gf180)
        │  nextpnr / OpenLane                                 [NOT proved]
(1) Silicon: ECP5 FPGA (ECP5-5G Evaluation Board, chosen on 2026-10-30; first planned: ULX3S), then ASIC
```

The theorem names marked “existing” come from the bedrock2 repository: `compiler.Pipeline.compiler_correct` (compiler), `end2end_lightbulb` in `end2end/src/end2end/End2EndLightbulb.v` (lightbulb demo, processor `p4mm`), `processor/` (Kami ↔ riscv-coq equivalence). The names of the theorems to be written were to be fixed along the milestones.

## What the foundation already proves, and what it does not

Proved (bedrock2, lightbulb demo): a single bedrock2 program, compiled to position-independent RISC-V, run on the Kami processor, only produces I/O traces allowed by the specification.

Not covered, hence to be built for a microkernel:
- interrupts, exceptions, CSRs, `mret`;
- user mode and memory isolation (PMP);
- several programs coexisting, some produced by another compiler (CompCert).

## Design decisions

1. **Non-preemptible kernel.** Interrupts are masked while in the kernel. An entry into the kernel is atomic from the user's point of view, so the bedrock2 compiler's theorem applies as is between two events.
2. **Static kernel.** 2 to 4 processes, fixed memory partitions (PMP), no dynamic allocation, round-robin scheduler on the timer.
3. **System calls.** `yield`, `send`/`recv` (fixed endpoints), `uart_write`, `exit`.
4. **Trap stubs in assembly** (~50 instructions), proved at ISA level on riscv-coq, exposed to bedrock2 as specified external calls.
5. **On the CompCert side**, system calls are external functions with an event trace.
6. **A CPU extension = its refinement proof**, in the same milestone.

## Interfaces between sub-projects

| Interface | Producer | Consumer | Where |
|---|---|---|---|
| ISA spec (states, `run1`) | riscv-coq | CPU proof, stub proof, compiler | `deps/` |
| Hardware spec (Kami modules) | `hw/kami/` | refinement proof | `proofs/processor/` |
| Abstract kernel spec | `proofs/kernel/` | proof of the code, system proof | `proofs/kernel/` |
| System call convention | `sw/boot/`, `sw/user/` | kernel, CompCert | `docs/` (to write in J5/J6) |
| Memory map (partitions) | `sw/boot/` | kernel, PMP, linker scripts | `sw/boot/` |
