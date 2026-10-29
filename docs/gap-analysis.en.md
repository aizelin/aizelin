# Gap audit (J1, reading the code)

[Français](gap-analysis.md) · **English** — translation of the French document, which remains the reference. It is a reading audit from the start of the project (2026-10-09, updated 2026-10-13): most of the “No” cells below have been filled since (M extension, Zicsr, traps, interrupts, U mode, PMP: see [README.en.md](../README.en.md)).

Question: for each feature a microkernel needs, what do the ISA spec (riscv-coq) and the processor (Kami `p4mm`) already cover?

**Method and limits.** Reading of the source code only, done on 2026-10-09 without compiling or running anything (WSL not installed). Versions read: bedrock2 `f3d6551`, including `deps/riscv-coq` `45dc8df` and `deps/kami` `9217329` (the commits pinned in `env/versions.env`). The `file:line` references hold for these commits; paths relative to `deps/bedrock2/`, `RC` = `deps/riscv-coq/src/riscv`, `K` = `deps/kami/Kami/Ex`. What was **not** read is listed at the end of the document: a “No” cell means “absent where I looked”, not “proved absent everywhere”.

## Matrix

| Feature | riscv-coq (spec) | Kami `p4mm` (hardware) | Needed by the kernel | Remaining work |
|---|---|---|---|---|
| Base RV32I | **Yes**: `RC/Spec/ExecuteI.v` (272 l.) | **Yes, with reservations**: LUI, AUIPC, JAL, JALR, branches, loads/stores, OP-IMM, OP (`K/IsaRv32.v:371-443, 481-514`). Refinement proof against `iset := RV32I` (`processor/src/processor/KamiRiscvStep.v:462`) | yes | FENCE/ECALL/EBREAK are mentioned in the header comment (`IsaRv32.v:106-107`) but no code handles them |
| M extension (mul/div) | **Yes**: `RC/Spec/ExecuteM.v` (103 l.), `supportsM` (`RC/Spec/Decode.v:427`) | **Yes since 2026-10-14** (J3a, [j3a-extension-m.en.md](j3a-extension-m.en.md)): `rv32DoExec` handles `funct7 = 1`, refinement proof against `RV32IM`. Before: **No**: constants `funct7_MUL…` defined and never used; `K/Multiplier32.v` and `K/Divider32.v` exist but no other file references them | **yes**: CompCert 3.18's RISC-V backend emits `mulw/divw/remw…` (`riscV/Asm.v:161-166`) | **Done** (frequency 5.9 MHz, see j3a) |
| A extension (atomics) | Written (`ExecuteA.v`, 165 l.) but **disabled**: `Execute.v:22` raises “illegal instruction” | No | no (single core) | None |
| Zicsr (CSRs) | **Yes**: the 6 instructions + permission check (`ExecuteCSR.v:37-88`), M/S/U CSRs (`CSR.v`, `CSRGetSet.v`) | **No**: `funct3_CSRR*` defined, never used | yes | Hardware + proof; on the spec side, choose which CSRs to keep |
| `ecall` / `ebreak` | **Yes**: code 8/9/11 depending on the mode, 3 for ebreak (`ExecuteCSR.v:89-96`) | **No** | yes (system calls) | Hardware + proof |
| Trap entry (`mtvec`, `mepc`, `mcause`, `mtval`) | **Partial**: `raiseExceptionWithInfo` (`RC/Spec/Machine.v:112-123`), see “Faithfulness gaps” | **No** | yes | Fix the spec, then hardware + proof |
| `mret` | **Yes**: `ExecuteCSR.v:97-113` (requires M mode, restores MPP/MPIE/MIE/MEPC) | **No** | yes | Hardware + proof |
| Illegal instruction / misaligned access | Illegal: **yes** (`Execute.v:20`, code 2 + info). Misaligned: **function present but inactive** (`Machine.v:130-134`; the default instance checks nothing, `Machine.v:136-141`) | **No**: an unknown opcode gives the default value `rv32_undefined`, not an exception (`IsaRv32.v:368-369`) | yes | Decide the intended behaviour, implement it on both sides |
| Timer interrupt (`mtime`/`mtimecmp`) | **Not modelled**: the CSR fields `MIE/MIP/MTIE/MTIP` exist (`CSRField.v`) but `run1` (`RC/Platform/Run.v`) never tests for a pending interrupt; no occurrence of `mtimecmp`; `getCSR_Time/Cycle/InstRet` raise an exception (`Machine.v:143-146`) | **No** | yes (preemption) | Spec: add the interrupt test to `run1` + an MMIO timer; hardware + proof |
| M/U modes | **Specified but never instantiated**: type `PrivMode` (`Machine.v:11`), `getPrivMode/setPrivMode`. The platforms read neutralise them: `Minimal.v:100-101` fails, `MinimalCSRs.v` always returns `Machine` and only accepts `Machine` on write | **No** | yes | A platform with a real U mode + hardware + proof |
| PMP | **Absent**: no `pmp*` CSR, `VirtualMemory.v` is 3 lines. Natural hook: `translate` (`Machine.v:78-86`) | **No** | yes (isolation) | Everything: CSRs, access check, proof |
| `fence` / `fence.i` | `fence.i` = no-op (`ExecuteI.v:246`); `fence` calls the primitive `fence` (`ExecuteI.v:245`), which `Minimal.v:102` and `MinimalCSRs.v` make fail | Not handled | depending on the memory model (without cache or multicore: a specified no-op suffices) | Specify the chosen behaviour |
| Precision of exceptions in the pipeline | – | **Not relevant today**: the core has no exception. `p4mm` is a 4-stage pipeline with a BTB (`processor/src/processor/KamiProc.v:276-289`) proved against `scmm` (`K/ProcMemCorrect.v:208`) | yes | The most costly point, see go/no-go |
| RVFI port for riscv-formal | – | **No**: no occurrence of `rvfi` in bedrock2 and its submodules | yes (T3) | Write the RVFI port on the generated Verilog |

## Faithfulness gaps of the riscv-coq spec

Read in `RC/Spec/Machine.v:112-123` (`raiseExceptionWithInfo`, whose comment says the spec “only supports machine mode and no interrupts”):

1. `MPP` is always forced to `Machine`, never to the current mode: an exception raised from U mode does not remember that it came from U.
2. `MPIE` is set to 0 instead of receiving the old value of `MIE`, and `MIE` is not cleared.
3. The parameter `isInterrupt` is ignored: the interrupt bit of `mcause` is never set.
4. The jump goes to `MTVecBase * 4`: the field `MTVecMode` is not consulted (no vectored mode).
5. `translate_with_alignment_check` (`Machine.v:130-134`) always raises code 4 (misaligned load), whatever the type of access.

Consequence: to have processes in U mode, the spec must be **fixed** before adding hardware, and these fixes touch a file on which the whole proof of the bedrock2 compiler depends. It is spec and proof work, not only hardware. (What was done: the privileged specification is written in the project, `proofs/priv/`, on top of riscv-coq; see [tcb.en.md](tcb.en.md), T2.)

## End-to-end statement, paraphrased

`end2end_lightbulb` (`end2end/src/end2end/End2EndLightbulb.v:170-175`):

> For every initial memory `mem0` that holds, at address 0, the bytes of the compiled “lightbulb” program, and for every execution `t` (`Behavior`) of the 4-stage Kami processor `p4mm` starting with `mem0`, there exists an abstract trace `t'` of MMIO events (name, address, value) such that `t` corresponds to `t'` (`KamiLabelSeqR`) and `t'` is a prefix (in the temporal sense) of a trace of `goodHlTrace`, the high-level specification of the lightbulb protocol.

What it guarantees: the only observations of the outside world, the MMIO accesses, stay within the spec, **for every execution** of the processor. What it does not say: nothing about the ISA beyond RV32I, nothing about interrupts, exceptions or modes, which do not exist in this model. The kernel and preemption are therefore entirely outside this theorem.

## Go/no-go J3: opinion (provisional of 2026-10-09, updated on 2026-10-13)

**To be confirmed in J1 by a build and by reading `ProcThreeStage.v` and the invariants.** What is established by reading:

- The Kami core has **no** mechanism for exceptions, CSRs or privilege; everything is to be written.
- The proof `KamiRiscvStep.v` (3,549 lines) links the core to `run1 RV32I` on a machine without exceptions. Any exception changes the spec `scmm` of which `p4mm` must remain a refinement, so every refinement proof of the pipeline would have to be redone.
- On the spec side, most instructions already exist (Zicsr, `ecall`, `mret`, modes); the work is to fix the faithfulness of the trap entry and to add interrupts and the PMP.

Working hypothesis, not settled: the fallback (**a core without a pipeline for the privileged part**) is probably less risky than precise exceptions in the 4-stage pipeline with a BTB, because it avoids redoing the refinement proofs of the stages. It remains to check that the single-cycle core `scmm` synthesises as is and can be extended without touching `p4mm`.

### Update of 2026-10-13: what reading the pipeline changes

Read that day (still **without** compiling or modifying them): `K/ProcThreeStage.v` in full, `K/ProcMemCorrect.v:120-221`, `processor/src/processor/KamiProc.v:221-303`, the headers of `K/SC.v`, `K/ProcDec.v`, `K/IsaRv32.v`. References relative to `deps/bedrock2/deps/kami/Kami/Ex/` (`K/`).

1. **The refinement chain is parametric.** `p4mm <<== scmm` is proved by `p4st ⊑ p3st ⊑ pdec ⊑ pinst` (`ProcMemCorrect.v:179-195`), all **generically** in three abstract records `AbsFetch`, `AbsDec`, `AbsExec` (`SC.v:24-124`). Only the last step, `scmm` ⊑ riscv-coq, is specific to RV32I (`KamiRiscvStep.v`, 3,812 lines). Direct consequence: **any addition that stays within the three existing classes of instructions (load, store, “Nm” computation) does not touch the pipeline proofs**, only `rv32DoExec` and `KamiRiscvStep.v`. The M extension (mul/div/rem are operations of Kami's own syntax, `Syntax.v:317-319`) falls in that case: bounded work, to be confirmed by a build.
2. **A single validation point, in order.** In `p3st` all instructions commit at the write-back stage (`wb`, `ProcThreeStage.v:498-657`): register file write, memory request, and `commitPc` (`:484-496`), which compares the computed next PC with the predicted PC and, if they differ, flips the epoch and feeds the right PC back into the fetch stage. Wrong-path instructions are dropped by the rule `wrongEpoch` (`:503-520`). A precise trap therefore has exactly the shape of a misprediction: at the validation point, the faulting instruction does not commit, we redirect to `mtvec` and drop everything in flight. **The core's structure is favourable to precise exceptions; what will be costly is the proof, not the microarchitecture.**
3. **What is missing for a trap**: (a) CSR state in the core, whereas `getNextPc` only receives (register file, PC, instruction) (`NextPcT`, `SC.v:116`); (b) a fourth class of instruction, “system” (`opType` is on 2 bits, one value is free), that serialises the pipeline; but each level of the chain (`pinst`, `pdec`, `p3st`, `p4st`) enumerates its rules by class (`SC.v:386-471`, `ProcDec.v:106-219`, `ProcThreeStage.v`), so each refinement and each invariant (`ProcThreeStInv.v`, 897 lines) is to be redone; (c) the extension of `scmm` and `KamiRiscvStep.v` to CSRs and traps, after fixing the spec (gaps 1 to 5 above).
4. **Another constraint discovered: the program memory.** The core does not read its instructions from RAM: at power-on it copies `2^iaddrSize` words into a vector register `pgm` (`ProcThreeStage.v:283`, rules `pgmInit*`), then only reads that copy. No self-modifying code, no dynamic program loading after power-on, and a kernel plus its processes must fit in the copied image (1,024 words in the lightbulb demo). For several processes this memory will have to be enlarged (a RAM block: possible, see `docs/j2-synthese-ecp5.md`) or the loading mechanism changed.
5. **The branch predictor is in the spec as a non-deterministic choice** (`Nondet npc`, `ProcThreeStage.v:368, 398, 430`): every prediction is correct since it is checked at retirement. The BTB of `p4mm` therefore adds no proof obligation of its own.

**Updated opinion (still to be confirmed by a build):**

- **Go for J3a, M extension**, a safe first step: bounded, useful (CompCert emits `mul/div/rem`), and it exercises the whole loop “modify the core → recompile the proofs → regenerate the Verilog → resynthesise”. Hardware point of attention: a 32-bit combinational divider is large and slow; its effect on the critical path will have to be measured (35.88 MHz today for 35 targeted).
- **Zicsr + precise traps: conditional go.** My provisional opinion of 2026-10-09 (leaning towards the fallback without a pipeline) is **weakened**: the reading shows that the pipeline naturally accommodates redirections at the validation point. The dominant risk becomes the volume of proof (a fourth class of instruction over four refinement levels), not feasibility. Decision to be taken after J3a, with an estimate based on the real cost of J3a. The fallback remains available: a `scmm` core (single-cycle) extended with traps does not require touching the pipeline proofs, at the price of a lower frequency.
- **PMP and U mode: unchanged**, after the traps.

## Not read (to do before concluding)

- `RC/Spec/ExecuteI.v` and `ExecuteM.v` in detail (only the `fence` lines were seen).
- `RC/Platform/MinimalMMIO.v`: what behaviour the platform used by the end-to-end theorem has for CSRs and the mode.
- `K/ProcThreeStage.v`, `ProcFourStDec.v`, `ProcFDCorrect.v`, the `*Inv.v` and `*Inl.v` files: the real operation of the pipeline (flush on misprediction, order of the stages).
- `processor/src/processor/KamiRiscvStep.v` beyond grep: the exact form of the invariants to extend.
- `compiler/`: which instructions the bedrock2 compiler really emits (the end-to-end theorem uses `RV32I`, `End2EndPipeline.v:271`).
- The builds: nothing was compiled, so none of the claims above was checked by Rocq.
