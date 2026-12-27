# Executable specification: the simulated Verilog replayed against the specification

[Français](spec-executable.md) · **English** — translation of the French document, which remains the reference.

> **Scope.** The `KSpecRun.*` and `KHwOut.*` theorems cited hold for the version without interrupts (tag `v0.5-t9-abi`); `kernel-build.sh` does not build them by default.

Done on 2026-10-28, in four steps: branch `spec-exec` (the computation, the extraction, the Aizelin Lab traces), branch `spec-random` (separate outcomes, bus check, random programs), branch `spec-arch` (architecture tests run by the specification, compared with QEMU), then branch `spec-priv` (riscv-arch-test's `privilege` suite). Files: `proofs/priv/SpecExec.v` (installed in `processor/` by `scripts/mk-priv-bridge.sh`), `verif/spec/SpecExtract.v`, `verif/spec/spec_check.ml`, `verif/spec/spec_run.ml`, `scripts/spec-check.sh`, `scripts/spec-random.sh`, `scripts/arch-test.sh` (`SPEC_RUN`).

## 1. Why

The theorems are about the processor described in Kami. The Verilog that runs in simulation and on the FPGA is derived from it by unverified tools: the Kami-to-Bluespec extraction, the ported printer (`patches/kami/0002`), the changes to the Bluespec library (`0004`, `0005`) and the `bsc` compiler (gap **T3** of [tcb.md](tcb.en.md), [English summary](tcb.en.md)). The “mitigation” column of T3 proposed a co-simulation. Until then, the Verilog was checked instruction by instruction: random differential tests against an independent interpreter, riscv-arch-test against QEMU, comparison with the Verilog shipped in 2020.

This work compares **whole executions**, simulated by Verilator on the regenerated Verilog, with the **very specification of the theorems**: the privileged platform of `proofs/priv/PrivPlatform.v` and riscv-coq's `run1`. The executions are those of the system (kernel, two CompCert programs, traps, PMP, MMIO output) and those of the random programs of `verif/rv32i-random/gen.py`. The specification is no longer a predicate on the outcomes of a step. It becomes a program extracted from Coq, proved to conform to that predicate.

## 2. What is computed

`SpecExec.v` computes a step, level by level, with a result `ONormal r s`, `OEarly s` (trap) or `OStuck reason` (refusal):

| Level | Computation | Specification |
|---|---|---|
| primitive, FE310 platform | `exec_action` (load, store to RAM or MMIO, registers, pc, end of cycle) | `MinimalMMIO.interpret_action` |
| privileged platform | `exec_priv` (CSRs, mode, trap if `trap_ok`, PMP gate otherwise `pmp_fault`) | `PrivPlatform.interpret_priv` |
| with metrics | `exec_aprim` | `interp_action_priv` |
| free monad | `exec_free` | `mcomp_sat_priv` |
| normal outcome | `exec_normal` (the instruction executes or raises a trap: `exec_free (run1 RV32IM)`) | `sat_step (run1 RV32IM)` |
| interrupt outcome | `exec_irq b` (pending interrupt taken, direct `mtvec`) | first half of `sat_step_irq b` |
| full step | `exec_step b` (interrupt if one is pending, otherwise the normal outcome) | `sat_step_irq b (run1 RV32IM)` |

The computation refuses what it cannot do deterministically: an MMIO read (the value read is an oracle), a fetch outside the executable addresses, an access outside RAM and outside the MMIO addresses, a primitive without semantics (including `fence` until `misa-fence`, see §6), a trap that `trap_ok` refuses, an interrupt with a vectored `mtvec`.

**Why two outcomes.** When an interrupt is pending, `sat_step_irq` imposes its postcondition on both outcomes: taking the interrupt and executing the instruction normally. The hardware may therefore take the interrupt now or later; it delays it for instance on loads and stores. `exec_step` chooses the interrupt. To replay the hardware, the other outcome must be followable.

**Theorems.** Each level has two lemmas: `*_sound` (if the computation returns a result, the specification allows it and does not fail) and `*_outcome` (what the specification guarantees of all its outcomes holds for the computed result). At the top:

- `exec_step_outcome`, `exec_normal_outcome`, `exec_irq_outcome`: if `sat_step_irq b (run1 RV32IM) s P` and the computation returns `s'`, then `P s'`. Every computation is an outcome of the specification's step.
- `exec_step_sound` (no interrupt taken) and `exec_normal_sound`: the computed `s'` satisfies `sat_step (run1 RV32IM) s (fun t => t = s')`. It is the only normal outcome, and the specification does not fail.
- `exec_steps_inv`: every invariant preserved by the specification's step (such as `HInvO`, `hinvO_step`) holds along `exec_steps`.
- `exec_step_choice`: `exec_step` is `exec_irq` if an interrupt is pending, `exec_normal` otherwise.
- `KSpecRun.spec_run_inv`, `KSpecRun.spec_run_output` (`proofs/kernel/KSpecRun.v`, 2026-10-28): with the kernel's instances and from the reset state of the image (`s_reset … img_vec`, the one of `KHwOut.hw_output`), every state computed by `exec_steps` satisfies the invariant `KHwOut.HInvO`, and its log is an `outlog j`: a prefix of “Hello from CompCert” repeated on the port 0x1001200c, and nothing else. Axioms: `propositional_extensionality`, `functional_extensionality_dep`.

Axioms (`Print Assumptions`, printed by `verif/spec/SpecExtract.v` at every check): `functional_extensionality_dep` only, for the six statements printed.

## 3. Extraction

`verif/spec/SpecExtract.v` instantiates `SpecExec` for RV32. The memory is a `PositiveMap` tree, keyed by the address plus 1. The registers are a `SortedListZ`, the kernel's instance. The platform is `FE310_mmio`. The reset state has pc 0, nextPc 4 and M mode. Registers and CSRs are 0, the log is empty, the leakage trace is `None`. The memory and the executable addresses are given by the driver. Extracted: `exec_step false`, `exec_normal`, `exec_irq b` and the pending-interrupt test.

The extraction is Rocq's, with `ExtrOcamlBasic` (booleans, options, lists, pairs) and `ExtrOcamlString` (characters and bytes, strings of the refusal reasons). Integers remain Coq's binary integers (`positive`, `Z`), without a mapping to `zarith`. Replaying a demonstration trace takes about 4 minutes, which is enough. A single touch-up of the extracted code is made by `scripts/spec-check.sh`. The extraction writes `return = Obj.magic (fun _ x -> Coq_ret x)` for the monad instance of the free monad. It is an application, whose type does not generalise, and OCaml refuses it against the generated interface. The script writes it `fun _ x -> Obj.magic (Coq_ret x)`, which computes the same thing.

## 4. The check

`spec_check TRACE` reads a trace in the Aizelin Lab format (`verif/lab/tb_lab.v`, `scripts/lab-trace.py`): `I` lines for the image, `R` for retirements, `M … W` for writes on the bus, `C` for the characters written to the port. It starts from the reset state, with a 32 KiB RAM equal to the image and the executable addresses [0, 0x4000).

The specification is not deterministic: a pending interrupt may or may not be taken, and the value of the timer wire is free. The driver therefore follows **the set of states** the specification allows and that agree with the trace so far, like a non-deterministic automaton. In practice there is a single state, and two when an interrupt and a trap lead to the same handler: what follows tells them apart. A discrepancy is declared when the set becomes empty. For each retirement and each state:

1. the pc of the state is that of the retired instruction, and the word of its memory at that pc is the retired instruction;
2. the outcomes of the step are computed: `exec_normal` and `exec_irq false`. A refused outcome is discarded. `exec_irq true`, the timer interrupt when only the wire makes it pending, is tried only if no other outcome agrees, for any state. Without this priority, every trap taken with `MTIE` and `MIE` set would open a “timer interrupt” branch that leads to the same handler and survives until `mcause` is read: up to 8 states on the `GEN_TRAP` variant. A timer interrupt taken instead of a trap was therefore wrongly reported as a discrepancy, never a wrong trace accepted; since 2026-10-30 (campaign `scripts/irq-async.sh` with `PROG=async-trap`, which met some), when the trap and the timer interrupt both agree with the retirement, the first read of `mcause` by the handler in the trace (before its `mret`) chooses the outcome, the one the set of states would keep at that read; without a read, the priority stays;
3. an outcome is kept if it agrees with the hardware:
   - if the hardware writes a register (retirements `N`, `L`), the outcome writes the same value there;
   - if the hardware retires the instruction through an access fault (`F` read, `G` write), the outcome is in M mode with cause 5 or 7, or cause 1: a fetch fault of the instruction itself, which the hardware retires through the same rule (`rv32MemFault`);
   - for a store (`S`), the next write on the bus is at the address computed by the specification, with the mask of its size and the bytes the outcome stored in RAM. The bus encoding of `system.v` is the exact address of the byte, an unshifted mask (1, 3 or f) and the whole source register. For the output port, only the address is checked, the data is checked through the characters;
   - the pc after the outcome is that of the next retirement.

At the end, the characters written by the specification to `0x1001200c` are those of the trace. The trace may have one more, written on the bus before the end of the simulation and retired afterwards. The specification must have made no other MMIO access, and at most one write on the bus may remain without a retired store.

`scripts/spec-random.sh` produces the traces of the random programs. For each seed, it calls `verif/rv32i-random/gen.py`, pads the image to 32 KiB, simulates with the Lab's bench, checks the trace with `scripts/lab-trace.py` and replays it. The variants of the generator are those of `scripts/rv32i-random.sh` (`GEN_CSR`, `GEN_TRAP`, `GEN_IRQ` for software interrupts and U mode, `GEN_PMP`), except `GEN_TIMER`. The CLINT's comparator (0x02004000) is outside the specification's FE310 platform, which therefore refuses its accesses. **Since `isa-conf`** (2026-10-29), `mip.MSIP` is read-only: `GEN_IRQ` and `GEN_PMP` still run code in U mode, but no variant causes an interrupt any more (0 over the 120 seeds of the `isa-conf` campaign, [tcb.md](tcb.en.md)). The interrupt entry is now only confronted with the hardware (`scripts/rv32i-random.sh` with `GEN_TIMER`); the campaigns below, earlier, count some. Since 2026-10-30, the bare program `minuteur` of Aizelin Lab confronts it with the specification again, without accessing the CLINT: the Lab's bench sets the comparator to 0 just after reset (`#@ banc +mtimecmp=0`, `verif/lab/tb_lab.v`), the timer wire is raised during the whole run, and the program's 4 interrupts (three in M mode, one in U mode) replay without a discrepancy with the rest of its 30,657 retirements ([lab/README.md](../lab/README.md)). For an asynchronous arrival, `scripts/irq-async.sh` raises the wire at cycle N, N going through every cycle of two turns of a loop of every class of instructions (`verif/irq-async/async.s`): 208 runs out of 208 agree, one interrupt each; the hardware never replaces a load or a store (it takes the interrupt at the next “Nm” instruction, 3 to 33 cycles later), which `sat_step_irq` allows.

## 5. Results

| Trace | Retirements replayed | Registers compared | Stores compared on the bus | Access faults | Characters | Discrepancies |
|---|---|---|---|---|---|---|
| `lab/traces/demo.trace` (verified image) | 53,972 | 34,000 | 15,323 | 0 | 46, identical | 0 |
| `lab/traces/securite.trace` (image modified by `scripts/lab-securite.sh`) | 54,114 | 34,232 | 15,210 | 31, cause 7 | 0 | 0 |

The specification computes the output “Hello from CompCert”, repeated. On the modified image, it raises the same PMP faults as the hardware, at the same instructions, and writes no character.

**Aizelin Lab's bare programs** (2026-10-28, `lab/traces/prog-*.trace`, `scripts/lab-prog.sh`, details [lab/README.md](../lab/README.md)): five programs in machine mode without a kernel, simulated on the Verilog of `main` (`00464d6`) and replayed by the `spec-check` built at the same commit. No discrepancy over 49,064 retirements, 24,989 registers, 637 stores compared on the bus and 337 bytes sent. They exercise what the verified image does not: `mul`, `divu`, `remu` on values up to 12!, reading `misa` (0x40101100), traps in M mode (`ecall` cause 11, `ebreak` 3, zero word 2, jump to a misaligned target 0; `mcause`, `mepc`, `mret`) and a misaligned `lw`, which the core and the specification both execute without a trap (it returns 0x97000081).

**Long demo** (2026-10-28, `~/risc-v-fresh12` on `main` `3b88710`, verified image): 10,000,000 cycles simulated by `scripts/lab-trace.sh` (`CYCLES=10000000 PIPELEN=0`, a 161 MB trace, checked by `scripts/lab-trace.py`), then replayed in full against the specification: 2,753,668 retirements, 1,734,892 registers and 781,775 stores compared on the bus, 2,347 identical characters (“Hello from CompCert” repeated), no discrepancy, a single state followed. The replay took 3 h 54, slowed down by Rocq builds running at the same time. It is the measurement of T14.1 (`verif/demo/tb_retire.v`, same number of retirements and characters) replayed this time against the specification of the theorems.

**Random programs** (`scripts/spec-random.sh`, 600 instructions, 20,000 cycles, seeds 1 to 20):

| Variant | Agreeing seeds | Retirements replayed | Registers compared | Stores compared on the bus | Access faults | Interrupts | States followed at most |
|---|---|---|---|---|---|---|---|
| base | 20 / 20 | 105,383 | 8,122 | 1,619 | 0 | 0 | 1 |
| `GEN_CSR` | 20 / 20 | 105,782 | 8,593 | 1,758 | 0 | 0 | 1 |
| `GEN_TRAP` | 20 / 20 | 103,811 | 13,329 | 1,724 | 0 | 0 | 1 |
| `GEN_IRQ` | 20 / 20 | 100,848 | 28,149 | 8,772 | 38 | 111 | 2 |
| `GEN_PMP` | 20 / 20 | 101,678 | 25,089 | 7,554 | 62 | 79 | 2 |
| **total** | **100 / 100** | **517,502** | **83,282** | **21,427** | **100** | **190** | |

The retirements count the halting loop (`jal x0, 0`) until the end of the 20,000 cycles. The `GEN_IRQ` and `GEN_PMP` variants run code in U mode: PMP data and fetch faults, software interrupts taken in the middle of the program.

**Extended campaign** (same day, seeds 21 to 220, 200 per variant, `~/risc-v-fresh12` on `main` `77ede3c`):

| Variant | Agreeing seeds | Retirements replayed | Registers compared | Stores compared on the bus | Access faults | Interrupts |
|---|---|---|---|---|---|---|
| base | 200 / 200 | 1,053,090 | 81,315 | 16,347 | 0 | 0 |
| `GEN_CSR` | 200 / 200 | 1,057,161 | 85,069 | 18,392 | 0 | 0 |
| `GEN_TRAP` | 200 / 200 | 1,038,081 | 133,375 | 17,214 | 0 | 0 |
| `GEN_IRQ` | 200 / 200 | 1,008,928 | 277,990 | 86,588 | 393 | 1,057 |
| `GEN_PMP` | 200 / 200 | 1,016,514 | 245,618 | 73,870 | 553 | 894 |
| **total** | **1,000 / 1,000** | **5,173,774** | **823,367** | **212,411** | **946** | **1,951** |

At most 2 states followed. The campaign took one hour.

**Architecture tests** (`scripts/arch-test.sh` with `SPEC_RUN`, riscv-arch-test 3.9.1, Verilog `generated-iaddr12`). The driver `verif/spec/spec_run.ml` loads the test's image, the same as the hardware's, into the reset state. It chains `exec_step false` steps up to the instruction that loops on itself (`RVMODEL_HALT`), then reads the signature in its memory. The script compares that signature with QEMU's, in addition to the hardware's. QEMU runs without the C extension (`-cpu rv32,c=false`), like the core.

| Suite | Tests | Hardware = QEMU | Specification = QEMU | Steps of the specification |
|---|---|---|---|---|
| I | 31 | 31 | 31 | 238 to 3,929 |
| M | 8 | 8 | 8 | 3,463 to 4,032 |
| `privilege` | 15 | 14 | 5 | 169 to 206 |

Not run: the six branch tests and `jal-01`, whose code (225 KiB to 1.7 MiB) exceeds the 16 KiB of program memory and the 32 KiB of RAM of the reset state; `fence-01`, outside the specification (§6). `misalign1-jalr-01` requires `MISALIGN=1`. Here it is the specification of the theorems itself, and not the hardware that refines it, that produces the same results as QEMU, an independent model, on these tests. It is a mitigation of **T2**, the faithfulness of riscv-coq to the RISC-V specification.

**The `privilege` suite** (`EXTS=privilege MISALIGN=1`) tests `ecall`, `ebreak`, jumps and branches to a misaligned target and misaligned accesses. It becomes usable once two things in the script are fixed: the `def X=True` definitions of `RVTEST_CASE`, which the official framework passes with `-D`, are passed too (`rvtest_mtrap_routine` assembles the trap handler of `arch_test.h`, and without it the first trap jumps to `mtvec` = 0); QEMU runs without C, otherwise a 2-byte-aligned target is legal and raises nothing.

- The hardware agrees with QEMU on 14 tests. On `misalign-jal-01`, one word differs by exactly 0x80000000: it is an absolute address written by the test, and QEMU links the program at 0x80000000 instead of 0. It is not a behavioural discrepancy.
- The specification agrees with both on the five misaligned accesses (`lh`, `lhu`, `lw`, `sh`, `sw`).
- The ten other tests take a trap, and the handler of `arch_test.h` then reads `misa` to know whether C is present. The specification refuses that step (§6). These tests are outside its domain.

**After `misa-fence` (2026-10-28).** `misa` reads `0x40101100` in the hardware and the specification, `fence` is a nop in riscv-coq ([misa-fence-cadrage.md](misa-fence-cadrage.en.md) §5); Verilog regenerated, QEMU without C nor H (the handler actually reads the H bit of `misa`, which QEMU 8.2 enables by default, to choose the width of the trap signature).

| Suite | Tests | Hardware = QEMU | Specification = QEMU | Steps of the specification |
|---|---|---|---|---|
| I | 32 (including `fence-01`) | 32 | 32 | 115 to 3,929 |
| M | 8 | 8 | 8 | 3,463 to 4,032 |
| `privilege` | 15 | 14 | 14 | 169 to 1,173 |

`misalign-jal-01` gives the same signature on the specification and on the hardware, and differs from QEMU by the absolute address already seen. The ten tests that take a trap are therefore now run by the specification of the theorems, with QEMU's signatures. Random programs (`scripts/spec-random.sh`, seeds 1 to 20 of the five variants, `fence` kept, `misa` drawn among the CSRs): 100 / 100 agree, 517,614 retirements, 82,699 registers and 21,215 stores compared on the bus, 96 faults and 188 interrupts identical, at most 2 states followed. Aizelin Lab traces: redone on the new Verilog with the repository's image, they are identical byte for byte to the traces provided (neither the demo nor the security image reads `misa` or executes `fence`), and their stamped replay agrees again.

**Checking the check.** Seven altered copies of the demonstration trace are all rejected:

| Alteration | Rejection |
|---|---|
| value written by the 500th `N` retirement | different value at that retirement (the 1,610th) |
| pc of the 800th retirement | different pc, seen at retirement 799 (next pc) |
| 1,200th retirement deleted | different pc, seen at retirement 1,199 |
| first character | different output |
| word of the image at 0x2004 | different instruction at retirement 25 |
| data of the 100th write on the bus | different byte at the corresponding store |
| address of the 200th write on the bus | different address at the corresponding store |

## 6. Findings

- **`fence` was outside the specification (solved by `misa-fence`).** On the `GEN_TRAP` variant, the specification refused the step on every valid `fence`: riscv-coq translated it into the primitive `fence`, which `MinimalMMIO` makes fail. The hardware and the reference interpreter execute it as a nop. It was already recorded as a case “outside the theorem” (`gap-analysis.md`, `j2-synthese-ecp5.md`). No program of the system contains one. Until `misa-fence`, `gen.py` replaced valid `fence`s with nops for `scripts/spec-random.sh` (`GEN_SPEC=1`). Since then, `fence` is a nop in riscv-coq itself (`patches/riscv-coq/0002`, [misa-fence-cadrage.md](misa-fence-cadrage.en.md) §5): the random programs keep it, and `fence-01` is run.
- **The hardware chooses between the outcomes.** On the `GEN_IRQ` variant, a software interrupt pending during an instruction that raises a trap is taken instead (cause `0x80000003`). The specification allows both outcomes, which lead to the same handler. Hence following a set of states.
- **Two readings of the bench to fix.** An instruction replaced by an interrupt is retired by `wbNm`, which rewrites the old value of the register: the check “`lui` writes its immediate” of `lab-trace.py` wrongly flagged it. It no longer applies when the next retirement is not at pc+4. A load or a store whose fetch is refused in U mode is retired by `reqLdF`/`reqStF` with cause 1, which the driver now accepts.
- **`misa` was outside the specification (solved by `misa-fence`).** The privileged platform put `misa` among the “free” CSRs of `CsrSpec.ccls_of`: riscv-coq reads it through the fields `MXL` and `Extensions`, and `Extensions` was not modelled. Reading it was therefore a platform failure, excluded from the theorems. The hardware read it as `0xFFFFFFFF`, like any CSR address without a field (class “ones”, `rv32CsrRead`), which is not a legal value of `misa`. No program of the system reads `misa`. Since `misa-fence`, the hardware and the specification read it as `0x40101100` (`MXL` = 1, I, M and U), writes without effect, and the proofs of the CSRs cover it ([misa-fence-cadrage.md](misa-fence-cadrage.en.md) §5). The first attempt, `0x40001100` (without the U bit), showed that the old `0xFFFFFFFF` only agreed with QEMU by accident: the handler of `arch_test.h` reads the H bit (hypervisor) of `misa`, which QEMU 8.2 enables by default. `scripts/arch-test.sh` therefore runs QEMU without H.

None of these findings is a divergence between the Verilog and the specification.

## 7. What this says, and what it does not

**Says**: on these executions, the generated Verilog, with the RAM of `system.v`, retires exactly instructions that the specification of the theorems allows. It writes the same values into the registers and stores the same bytes at the same addresses. It raises the same traps, faults and interrupts, and produces the same output. It is a mitigation of T3, by co-simulation against the specification itself and not against an independent model. On 44 architecture tests (I, M and misaligned accesses), the specification produces the same signatures as QEMU: a mitigation of T2. On the `privilege` suite, the hardware takes the same traps as QEMU (`ecall`, `ebreak`, misaligned targets: cause, `mepc`, `mtval`).

The loop closes on the output. The replay shows that the simulated Verilog follows, retirement by retirement, a computation of `exec_steps`. `KSpecRun.spec_run_output` proves that every computation of `exec_steps` from the verified image writes only a prefix of the message. The hardware already proved it through `KHwOut.hw_output`; here, it is the very program the driver runs (up to the instances) that inherits it.

**Does not say**:

- anything beyond these executions: it is a test, not a proof. MMIO reads and timer interrupts are not covered, for lack of a comparator in the FE310 platform;
- the registers the hardware does not announce are only checked through their effects, at the next read or through the control flow;
- the trace is read on internal signals of the Verilog whose field positions are assumed by `verif/lab/tb_lab.v`. `scripts/lab-trace.py` validates them, and the agreement confirms them;
- the laws of `map.ok` are not proved for the `PositiveMap` instance. It only serves the check;
- Rocq's extraction and the OCaml compiler are trusted for this check (T1).

## 8. Reproducing

In a built clone (`scripts/j0-build.sh`, then `scripts/mk-priv-bridge.sh` and `make` of the `processor` folder, and the Verilog `hw/rtl/generated-iaddr12` for the random programs):

```bash
scripts/spec-check.sh ~/risc-v
```

```bash
GEN_TRAP=1 scripts/spec-random.sh ~/risc-v 20 600 1
```

```bash
GEN=hw/rtl/generated-iaddr12 CODE_LIMIT=16384 SPEC_RUN=~/risc-v/tmp/spec/spec-run scripts/arch-test.sh
```

```bash
EXTS="I M privilege" MISALIGN=1 GEN=hw/rtl/generated-iaddr12 CODE_LIMIT=16384 SPEC_RUN=~/risc-v/tmp/spec/spec-run scripts/arch-test.sh
```

With the `privilege` suite, the script exits with a failure because of `misalign-jal-01` (absolute address, §5) and, before `misa-fence`, of the ten tests outside the specification's domain (`misa`, §6): read the summary, not only the exit code.

The first script replays `lab/traces/demo.trace` and `lab/traces/securite.trace`; with `STAMP=1`, it writes into every trace that agrees the header line `# spec …` that Aizelin Lab displays. Other traces can also be passed as arguments. It also builds `spec-run` in `tmp/spec`. The second builds the driver through the first, unless `SC` gives an already built driver, and replays the requested seeds. The third runs riscv-arch-test on the hardware, QEMU and the specification (prerequisites: `riscv64-unknown-elf-gcc`, `qemu-system-riscv32`, the test repository in `~/arch/riscv-arch-test`).

## 9. Pitfalls

- riscv-coq's `Memory.load_bytes` is a **notation** (`fun m a => match load_Z m a n with …`), not a constant. A pattern `context [Memory.load_bytes …]` finds nothing after reduction: destruct `coqutil.Map.Memory.load_Z m a n`.
- After `Require Import riscv.Platform.MetricRiscvMachine`, `withRegs`, `withMem`, etc. refer to the versions on `MetricRiscvMachine`. Write `RiscvMachine.withMem`, `MinimalMMIO.updatePc`.
- `FE310_mmio` is a global instance (`Hint Resolve`): without `Context {mmio_spec}`, `interpret_action` picks it.
- OCaml: without the interface, the extracted values that are not used keep a weak type and the module is refused. With it, only `coq_Monad_free` is a problem (see §3).
- The `.hex` files of `gen.py` only have the length of the program; `lab-trace.py` expects 8,192 lines per lane. `scripts/spec-random.sh` pads them with zeros, which the RAM of `system.v` holds anyway.
- riscv-arch-test, `privilege` suite: pass the `def X=True` of `RVTEST_CASE` with `-D` (otherwise no trap handler), compile with `-march=rv32im_zicsr`, run QEMU without C. The repository's test model prints the signature from `RVMODEL_HALT`: a test that does not reach it produces none.
- Choosing the outcome at the first agreement, with a single retirement of look-ahead, is not enough: an interrupt and a trap lead to the same pc. Keep all the outcomes, but try the timer interrupt only as a last resort (see §4); `SPEC_DEBUG=1` prints the set when it has more than one state.

**Verified from a fresh clone, first step** (`~/risc-v-fresh12`, commit `7497ea2`): `scripts/mk-priv-bridge.sh` installs `SpecExec.v` into `processor/`, incremental `make` of the `processor` folder (rc=0, only `SpecExec.vo` built), then `scripts/spec-check.sh`: the three `Print Assumptions` give `functional_extensionality_dep` only, both traces agree (7 min). Merged into `main`.

**Verified from a fresh clone, second step** (`~/risc-v-fresh12`, commit `65514f6`): `scripts/mk-priv-bridge.sh`, incremental `make` of the `processor` folder (rc=0; only `SpecExec.vo` rebuilt, at the first pass on `c9e3574`, the next commit only changing the driver), `scripts/spec-check.sh` (six `Print Assumptions`: `functional_extensionality_dep` only; both traces agree, stores compared on the bus included, 7 min), then `scripts/spec-random.sh` on the five variants, 20 seeds each: 100 / 100 agree, at most 2 states followed (6 min). Merged into `main`.

**Verified from a fresh clone, third step** (`~/risc-v-fresh12`, commit `3a09aa4`): `scripts/mk-priv-bridge.sh`, incremental `make` of the `processor` folder (rc=0), building `spec-check` and `spec-run` through `scripts/spec-check.sh`, then `scripts/arch-test.sh` with `SPEC_RUN`: 38 signatures identical to QEMU on the hardware and on the specification, 9 tests skipped (4 min). Merged into `main`.

**Verified from a fresh clone, fourth step** (`~/risc-v-fresh12`, commit `515223a`): building `spec-run`, then `EXTS="I M privilege" MISALIGN=1 scripts/arch-test.sh` with `SPEC_RUN`: hardware = QEMU on 53 tests out of 54, specification = QEMU = hardware on 44, 10 tests outside the specification's domain (4 min). Merged into `main`.

**Verified from a fresh clone, Aizelin Lab's “# spec” line** (`~/risc-v-fresh12`, commit `eb6ab07`): `STAMP=1 scripts/spec-check.sh` on copies of both traces stripped of their `# spec` line: the traces produced are identical byte for byte to those of the repository (7 min). Merged into `main`.
