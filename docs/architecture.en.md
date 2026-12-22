# Architecture of the stack

[Français](architecture.md) · **English**

The layers, where they live in the repository, and what links them. The unproved gaps (T1 to T16) are in [tcb.en.md](tcb.en.md); the link-by-link detail is in [chaine-de-confiance.en.md](chaine-de-confiance.en.md).

## Layers

```
User programs: producer and consumer (C), relay (assembly)
    │  CompCert: partly linked (T8); as, ld: not linked; the proof is about the machine code
bedrock2 microkernel, assembly trap stubs, boot.s
    │  proved bedrock2 compiler; stubs and boot.s proved on the ISA
RV32IM image (program0..3.hex)
    │  transcribed into Rocq, proved from reset
Specification: riscv-coq + privileged specification
    │  proved refinement (p4mm_step_rel, kamiStep_priv_sound)
Kami processor p4mm
    │  Bluespec printer, bsc: checked rule by rule, not proved end to end
Verilog: mkTop.v (processor), system.v (RAM, CLINT, UART)
    │  Yosys: simulations and a bounded check
ECP5 netlist
    │  nextpnr: simulation
ECP5 FPGA (never run on a board)             sky130 ASIC: study with LibreLane
```

The final theorems, `KStepIG.hw_system_Q_iso` and `KOutQD12.hw_system_Q_out_D`, are about every trace of `p4mm` from reset, with the image in memory. They link the processor to the specification machine through the output log only: on the processor, the output is a prefix of the message; memory isolation is proved on the specification machine (`KStepIG.sysinvQI_reset`, `sysinvQI_step`), not on the processor. Software part: `KFinalC.system_from_reset_C`. The interrupt-free `KHw*` family (tag `v0.5-t9-abi`) is not rebuilt by default. Three standard axioms, no admitted lemma. Statement: [j8-theoreme-final.en.md](j8-theoreme-final.en.md).

| Layer | Where in the repository | Guarantee |
|---|---|---|
| User programs | `sw/user/` (`producer.c`, `consumer-relais.c` (image), `relay.s`, `sys.s`, `crt0.s`); `proofs/user/`, `proofs/compcert-bridge/` | proved on the machine code (`KernelUSys.user_UT`); CompCert's `Asm` semantics is only partly linked to riscv-coq (T8) |
| Microkernel | `proofs/kernel/Kernel.v`, `AbsKernel.v`; stubs: `proofs/priv/KernelEntry.v`, `KernelExit.v`, `KernelTramp.v` | proved against `AbsKernel.step`, compiled by `compiler_correct_wp`; stubs proved on the ISA |
| Boot and image | `sw/boot/`; `proofs/priv/KernelBoot.v`; `proofs/kernel/KImage*.v` | proved on the bytes of the image; the `.hex` → Rocq transcription is checked by a script |
| Final theorem | `proofs/kernel/KOutQD12.v` (processor), `KStepIG.v` (isolation, specification), `KFinalC.v` | proved, three standard axioms |
| Specification | riscv-coq (submodule of bedrock2); `proofs/priv/` (`CsrSpec.v`, `PmpSpec.v`, `SpecExec.v`) | assumed; cross-checked against Sail and QEMU by tests |
| Kami processor | submodule `deps/bedrock2`, modified by `patches/`; proofs in `proofs/priv/Kami*.v` | proved refinement (`KamiPipeRelD.p4mm_step_rel`, `KamiPrivGlue.kamiStep_priv_sound`) |
| Generated Verilog | produced by `scripts/regen-verilog.sh`; frozen copy `verif/formal/gen/mkTop.v`; `proofs/fid/`, `verif/formal/` | formally checked, rule by rule and stage by stage; `bsc` not verified |
| Peripherals | `system.v` (bedrock2), `hw/rtl/clint.v`, `hw/rtl/uart_tx.v`; `verif/formal/` | checked with SymbiYosys |
| Netlist, FPGA | `hw/rtl/ecp5_top.v`, `scripts/synth-ecp5.sh`, [hw/fpga/README.md](../hw/fpga/README.md) | simulated; Yosys and nextpnr not proved; never run on a board |
| ASIC | `hw/asic/`, [j9-asic.en.md](j9-asic.en.md) | study of the core alone, sky130, LibreLane |

## Processor

Kami `p4mm`: 4-stage pipeline, RV32IM + Zicsr, M and U modes, 4-entry PMP on data and fetch, precise traps, timer interrupt. Kami is only used through the copy that bedrock2 pins.

## Kernel and processes

Static kernel, three processes (producer, consumer and relay: the message goes from the producer to the relay, then to the consumer; round robin 0, 1, 2), no allocation. Three system calls: `sys_send`, `sys_recv`, `sys_yield`. No periodic preemption: the image enables one timer interrupt at boot, the first trap disarms the timer, then every system call hands over (the relay does not call `sys_yield`). On every kernel exit, the exit stub sets the PMP for the process that resumes.

## Interfaces between layers

- **System call.** `ecall` from U mode; number in `a7`, endpoint in `a0`, value in `a1` (`sw/user/sys.s`). Convention and what is established about it: [t9-abi.en.md](t9-abi.en.md).
- **Memory map.** Boot code, stubs, kernel and its data below `0x1C00`; relay code at `0x1C00` (no stack, no memory access); producer code at `0x2000`, consumer code at `0x3000`; stacks with tops at `0x6000` (producer) and `0x8000` (consumer). Fixed by `sw/boot/boot.s` and the linker scripts in `sw/user/`.
- **Output.** The consumer writes to the MMIO port `0x1001200c`; `KOutQD12.hw_system_Q_out_D` is about the log of that port.
- **Kernel ↔ abstract specification.** `AbsKernel.step` is the reference for the kernel; every pass through the kernel is linked to it.
- **Software ↔ hardware.** The specification (riscv-coq + `proofs/priv/`) is the only interface: the software is proved against it, the Kami processor refines it.
- **Kami ↔ Verilog.** The 24 rules of `p4mm` are compared one by one with those of `mkTop.v` ([t3-fidelite-cadrage.en.md](t3-fidelite-cadrage.en.md)); `mkTop.v` and `system.v` are checked together ([t6-system-formel.en.md](t6-system-formel.en.md)).
