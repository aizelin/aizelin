# J8 — the final theorem: from the reset state to the running system

[Français](j8-theoreme-final.md) · **English** — translation of the French document, which remains the reference.

Status on 2026-11-10. This document gathers what milestones J4 to J8 established, where it lives in `proofs/`, under which assumptions, and what remains. The trust gaps are kept up to date in [tcb.md](tcb.en.md); the logs of each step are [j4-modele-noyau.md](j4-modele-noyau.en.md), [j5-micronoyau.md](j5-micronoyau.en.md), [j6-programmes-utilisateur.md](j6-programmes-utilisateur.en.md) and [c4-isolation-memoire.md](c4-isolation-memoire.en.md) (in French).

> **Scope.** The `KHw*` theorems of this document hold on the version before interrupts were added (tag `v0.5-t9-abi`); `kernel-build.sh` excludes them from the default build. Current theorems: `KStepIG.hw_system_Q_iso` and `KOutQD12.hw_system_Q_out_D` (output, no hypothesis), see [tcb.en.md](tcb.en.md) T16. They link only the log to the processor: memory isolation is proved on the specification machine.

## 0. The hardware theorem

`KHw.hw_system` (`proofs/kernel/KHw.v`, 2026-10-25):

```
forall (t : list LabelT) (mFinal : KamiImplMachine),
  Behavior (p4mm 12 15 _ _ img_vec) mFinal t ->
  exists t' s, KamiLabelSeqR t t' /\ HInv s /\ traces_related t' (getLog s)
```

Reading: take the pipelined processor `p4mm` — the one whose Verilog is extracted —, with an instruction memory of 2^12 words and a memory of 2^15 bytes (the configuration of `scripts/demo.sh`), initialised with the bytes of the image (`img_vec`, the files `program0..3.hex`). For every finite execution from power-on, the sequence of its labels is a sequence of MMIO inputs/outputs, and it is the log of a privileged machine `s` that satisfies `HInv`: there exists a “shadow” machine `s0` (the same, with only the code addresses executable) such that **every execution from `s0` reaches a good state of the system** (`KHwInv.SysInv`, hence `LiveC`: as many complete phases as one wants), that the executable bytes of `s0` are those of the image, and that interrupts are disabled. Axioms: `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` — the same as `end2end_lightbulb`.

Composition: T-priv on every execution (`KamiPrivEnd.p4mm_priv_sound`) with the invariant `HInv`, preserved by every step (`hinv_step`) and true at Kami's reset (`hinv_reset`). `hinv_step` assembles: the step invariant taken from the software theorem (`KHwInv.sysinv_step`), the simulation on the executable addresses (`KernelXLe.step_irq_xle`), the preservation of the executable bytes (`KernelUnch.sat_unch`), the absence of writes to `mie` by the instructions of the image (`KHwIrq.static_ok`, by computation; `KernelIrq.NoF_execute`, `KernelIrqRun.run1_irq`), hence the absence of interrupts for every value of the timer wire. `hinv_reset`: `KHwMem.riscvMemInit_img` (Kami's memory is `img_mem`), `prelated_init` and `sysinv_reset`.

**With the abstract link**: `KHwL.hw_system_abs` (`proofs/kernel/KHwL.v`, 2026-10-25) has the same form, with `HInvL` instead of `HInv`: every execution from the shadow machine reaches a good state **whose abstract state is reached from `cs_img` by an execution `KIso.CRun`** (`Good2L imgP cs_img`), where `cs_img` is the abstract state of the first user state (contexts and queues of the image, process 0). It is the same abstract execution for all phases: `KChain10.good2L_step` (a user phase then a kernel cycle lead back to `Good2L P cs`, the `CRun`s concatenate) and `KChain10.boot_good2L` (the first user state, empty abstract execution). `KFinal.abs_isolation` (non-interference of `KIso.isolation_concrete`) therefore applies to the abstract states of the good states reached by the processor. Same three axioms.

**With memory isolation**: `KHwIso.hw_system_iso` (`proofs/kernel/KHwIso.v`, 2026-10-25), same form with `HInvI`: from the shadow machine, every execution reaches a good state `g` (abstract link included) from which **every complete phase leads to a good state that differs from `g` above 0x4000 only in the stack of the current process** (`KIsoMem.PhaseIso`): on the specification machine, a process never writes into the other's stack nor anywhere else in user RAM (`KIsoMem.good2L_iso_step`; details and scope: [c4-isolation-memoire.md](c4-isolation-memoire.en.md) §10). Same three axioms.

### 0 bis. What the system writes (C6, 2026-10-25)

`KHwOut.hw_output` (`proofs/kernel/KHwOut.v`):

```
forall (t : list LabelT) (mFinal : KamiImplMachine),
  Behavior (p4mm 12 15 _ _ img_vec) mFinal t ->
  exists t' s j, KamiLabelSeqR t t' /\ HInvO s /\ traces_related t' (getLog s) /\ getLog s = outlog j
```

`outlog j` is the expected log after `j` characters: the writes to the port 0x1001200c of `msg[0] << 16`, `msg[1] << 16`, …, `msg[(j − 1) mod 20] << 16` (the most recent first; `msg` = “Hello from CompCert\n”), and no other input/output event. Every trace of the processor from power-on is therefore a prefix of the repeated message. Safety only: nothing says that `j` grows. Chain and automaton of the values: [c6-sortie.en.md](c6-sortie.en.md). Axioms: the three of `hw_system`.

### 0 ter. The output moves forward (C7, 2026-10-25)

`KLive.system_output` (`proofs/kernel/KLive.v`):

```
forall s, St (Wd 0) regs img_mem xs_img2 nil h s ->
  SysInvO s /\ (forall n, runsTo XS s (fun s' => logOf s' = outlog n))
```

From every reset state (empty log), the output invariant holds (in every state reached, the log is an `outlog j`) and, for every `n`, every execution of the specification machine reaches a state where `n` characters have been written. Measure: `KOut.mu`, at most four phases per character (twelve with the three processes added later). Axioms: `propositional_extensionality`, `functional_extensionality_dep`. Limit: the statement is about the specification; the progress of the Kami processor is `p4mm_output_progress`, below; details [c7-vivacite.en.md](c7-vivacite.en.md).

Seen from the processor, `KHwLive.hw_output_live` (`proofs/kernel/KHwLive.v`):

```
forall t mFinal, Behavior (p4mm 12 15 _ _ img_vec) mFinal t ->
  exists t' s j, KamiLabelSeqR t t' /\ HInvO s /\ traces_related t' (getLog s) /\ getLog s = outlog j /\
    forall n, runsTo XS s (fun u => exists k, n <= k /\ getLog u = outlog k)
```

For every trace of the processor from power-on: the log is a prefix of the message (C6) and, whatever point the hardware is at, every execution of the specification from that point writes at least `n` characters, for every `n`. Axioms: the three of `hw_system`. That the processor actually executes instructions (T14 of [tcb.md](tcb.en.md), closed) is the next statement; the hardware gaps of § 4 remain.

On the pipelined processor itself, `KHwProg.p4mm_output_progress` (`proofs/kernel/KHwProg.v`, T14.5, 2026-10-27):

```
forall n o t, Behavior (p4mm 12 15 _ _ img_vec) o t ->
  exists o' t' t2 j, Multistep (p4mm 12 15 _ _ img_vec) o o' t' /\
    KamiLabelSeqR (t' ++ t) t2 /\ traces_related t2 (outlog j) /\ n <= j
```

Every trace of the processor from power-on extends, through a finite sequence of steps of Kami's semantics, to a trace that writes at least `n` characters of the message and no other event; `hw_output_progress` joins this progress and the safety of `hw_output` on the same trace. Axioms: the three of `hw_system`. Limits: Kami steps, not cycles (no time bound); the form “every long enough trace” remains false, Kami's semantics admitting an empty step in every state ([t14-progres-pipeline.md](t14-progres-pipeline.en.md) §9).

## 1. The statement

`KFinalC.system_from_reset_C` (`proofs/kernel/KFinalC.v`):

```
forall (h : HW) (regs : Registers),
  hw_ok h -> regs_initialized regs ->
  RTs (St (Wd 0) regs img_mem xs_img2 h) (fun s0 => forall n, LiveC imgP n s0)
```

Reading: take any reset state of the privileged machine — pc 0, M mode, CSRs `h` arbitrary but valid (`hw_ok`: 32-bit words, aligned `mepc`, `mpp` ∈ {U, M}), registers `regs` arbitrary but defined, RAM equal to the system image `img_mem`, executable code addresses `xs_img2`. Then every execution from that state (`RT`, “runs to”: all paths, the machine being non-deterministic) reaches a state `s0` such that, for every `n`, `LiveC imgP n s0`: `s0` is good and every execution from `s0` makes a user phase up to a trap, then a kernel cycle that reaches a new good state, and so on `n` times (`KChain9.LiveC`). A complete phase = a user execution in U mode that ends with a trap at one of the four `ecall`s, then the kernel cycle (entry, trampoline, compiled kernel, exit) that hands back to a process in U mode, in a state that is “good” again. The `n` phases are those of the execution itself: every link is a `UT` or an `RT` (“runs to” on the machine), without an existential quantifier between them.

**History (finding of 2026-10-24, corrected the same day).** The previous statement, `KReset.system_from_reset`, concluded `forall n, Live imgP n s0`, weaker than it looks: `KChain6.Next` quantifies existentially over the entry state of the compiled kernel and the next user state (`exists b1, … RT (b1 …) (fun s => exists b' sf, … /\ G sf /\ …)`), without linking them to the execution; `Live` therefore only linked the first phase to the execution. `LiveC` corrects that: `KChain9.good2_step` (from every good state, every execution reaches a trap from which every execution reaches a good state) assembles `KernelUSysR.user_UTR` (the user phase, with the state before the trap linked to the starting state), `KernelUSysR.UT_RM` (defined registers preserved) and `KChain9.KSafeG` (the kernel, from the real trap, returns a good state; chain in introduction form `KRTEmbedQ` with an arbitrary postcondition). `system_from_reset`, `Live`, `LiveA` remain in the repository; `system_from_reset_C` is the one to cite.

The following statements remain useful on their own:

- `KFinalC.system_runs_hex_C`: the same conclusion from the arrival state of the `mret` of `boot.s` (`StRet`), without speaking of the boot code;
- `KFinal.system_runs_abs_hex`: moreover, there is an initial abstract state `cs` such that every phase is a `CUser` step then a `CTrap` step of `KIso` (`LiveA`); `KFinal.abs_isolation` then applies `KIso.isolation_concrete` (non-interference on the contexts and queues per domain). `LiveA` is built on `Live` and therefore has the same weakness; the linked version is `KChain10.good2L_step` (every phase of the execution extends the same `CRun`), composed with the processor in `KHwL.hw_system_abs` (§ 0).

What this software statement does **not** say on its own: nothing about the Kami processor (that is the subject of § 0, through T-priv, [j3b-zicsr-traps.md](j3b-zicsr-traps.en.md)), nothing about liveness in bounded time (the timer is an oracle), nothing about what the programs compute beyond their safety (`UT`) and the message exchanged.

## 2. The chain, from the bottom up

| Layer | Files | What is established |
|---|---|---|
| Privileged machine | `proofs/priv/PrivPlatform.v`, `CsrSpec.v`, `PmpSpec.v`, `KernelModel.v`, `KernelRT.v` | semantics of traps, CSRs, PMP; `RT`, `St`, `StRet` |
| Stubs in M mode | `KernelEntry.v`, `KernelExit.v`, `KernelTramp.v`, `KernelBoot.v`, `KernelMT.v`, `KernelMT2.v`, `KernelBootRT.v` | `trap_entry`, `trap_exit` (with the process's `pmpcfg0`), trampoline, `boot.s`: elimination (`Trip`) and introduction (`RT`) forms |
| bedrock2 kernel | `proofs/kernel/AbsKernel.v`, `KSend.v`, `KRecv.v`, `Kernel.v`, `KIso.v` | `send`/`recv`/`syscall`/`kernel_trap` against the abstract specification; abstract isolation |
| Compiled kernel | `KCompile.v`, `KLink.v`, `KEnd.v`, `KChain.v` | `compiler_correct_wp` instantiated; `kernel_roundtrip`, `tramp_kernel_exit` |
| Trap cycle | `KChain2.v`, `KChain3.v` | `trap_cycle`, `user_trap_cycle` |
| U-mode confinement | `KernelConf*.v`, `KernelPhase.v`, `KernelProt.v`, `KConf.v`, `KChain4.v` | `user_phase_cycle`: a user phase does not touch the kernel (PMP) and ends with a trap |
| Boot | `KernelBoot.v`, `KChain5.v`, `KChain7.v` | `boot_correct`, `boot_phase_cycle`, `boot_good` |
| Chaining | `KChain6.v`, `KChain8.v` | `Good`/`Good2`, `loop_step2`, `live_all2`, `LiveA`, `boot_live2`, `boot_liveA` |
| User programs | `KernelUT.v`, `KernelProgs.v`, `KernelUProd.v`, `KernelUCons.v`, `KernelUSys.v`, `KernelPmpProc.v` | `UT` of the two binaries under their PMP configuration; `user_store_confined` |
| Kernel safety | `KernelEmbedS.v`, `KernelFrame.v`, `KernelGateImg.v`, `KRTEmbed.v`, `KSafeImg.v`, `KRTEmbedQ.v`, `KChain9.v` | `KSafe imgP`: the kernel cycle is safe (introduction form); `KSafeG imgP`: it returns, in the execution, a good state |
| Linked phase | `KernelUSysR.v`, `KChain9.v` | `user_UTR` (state before the trap linked to the starting state, `RamOnly`), `UT_RM`, `good2_step`, `LiveC`, `liveC_all` |
| Image | `KLayout.v`, `KImageLayout.v`, `KImageStat.v`, `KExist.v`, `KImageMem.v`, `KImageBoot.v`, `KImageEx.v`, `KImageWords.v`, `KImageHex.v`, `KImageHex2.v` | real layout (`imgP`, `Stat2`), real bytes (`img_mem`), `DynBoot`/`UHi` on these bytes |
| Final statement | `KFinal.v`, `KReset.v`, `KFinalC.v` | `system_runs`, `system_runs_hex`, `system_runs_abs_hex`, `system_from_reset` (with `Live`); **`system_runs_hex_C`, `system_from_reset_C`** (with `LiveC`, linked to the execution) |
| Linked abstract link | `KChain10.v`, `KHwL.v` | `good2L_step` (every phase extends the same `CRun`), `boot_good2L`, `system_from_reset_L`, `SysInvL`, `HInvL`, **`hw_system_abs`** |
| Memory isolation | `KernelUSysR.v`, `KIsoMem.v`, `KHwIso.v` | `RamOnly c` (own stack), `ksafeH_img` (`HighSame`), `good2L_iso_step` (`PhaseIso`), **`hw_system_iso`** |
| Kami processor | `KamiPrivEnd.v`, `KHwInv.v`, `KHwMem.v`, `KernelXLe.v`, `KernelIrq.v`, `KernelIrqRun.v`, `KernelUnch.v`, `KHwIrq.v`, `KHw.v` | `p4mm_priv_sound`, `SysInv`, `riscvMemInit_img`, `step_irq_xle`, `run1_irq`, `sat_unch`, `static_ok`, **`hw_system`** |

## 3. The invariants

| Name | Where | Meaning |
|---|---|---|
| `Params` / `imgP` | `KChain6.v`, `KImageStat.v` | the constants of the image: kernel 0x280, stack 0x1000–0x1800, `cur` 0x800, contexts 0x840, queues 0xA00, tables 0xA40/50/60, entry 0x100, 2 processes, 2 queues of capacity 4, `lo` = 0x4000 |
| `Stat2 P` | `KChain8.v` | arithmetic conditions on the layout, `lo ≤ 0x4000`, `R00` = the message; proved for `imgP` by computation (`stat2_img`) |
| `Fk` | `KChain4.v` | the kernel's footprint: compiled code, stack, arguments, message, entry/exit/trampoline code, user code (`RexE`), `cur`, contexts, queues, tables |
| `DynBoot P curp ctxs qs R m` | `KChain7.v` | the memory of `m` is `Fk * R`, sizes of the contexts and queues, kernel stack in each context, executable code addresses, defined registers, no MMIO in memory nor in the executable addresses |
| `Dyn` / `Good` / `Good2` | `KChain6.v`, `KChain8.v` | `DynBoot` plus the CSRs of the current process (`mscratch`, vector, per-process PMP `PmpDyn`), plus the expected user state (`USt3`, `CtxAll`, `PmpPc`) |
| `UHi mem` | `KChain8.v` | the user RAM [0x4000, 0x8000) is present and the port 0x1001200c absent from memory (it is a peripheral) |
| `KSafe P` | `KChain8.v` | from every good state and every trap, the kernel cycle leads without a fault to a non-M state; proved for the image (`ksafe_img`) |
| `Live P n s` | `KChain6.v` | `n` complete phases from `s` — only the first one is linked to the execution (see § 1) |
| `LiveC P n s` | `KChain9.v` | `s` is good and every execution from `s` chains `n` complete (linked) phases |

## 4. Assumptions and axioms

Rocq axioms (`scripts/kernel-build.sh` prints them): `system_runs*`, `live_all2`, `boot_live2`, `ksafe_img`, `system_from_reset`, `system_from_reset_C` depend on `propositional_extensionality` and `functional_extensionality_dep`, which come from the bedrock2 compiler; the image lemmas (`img_bytes_segs`, `img_mem_boot`, `dynboot_hex`, `img_CodeAt`) have no axiom; `boot_RT` only has `functional_extensionality_dep`.

Assumptions of the final theorem, and what they are worth:

| Assumption | Status |
|---|---|
| `hw_ok h` at power-on | **proved from Kami's initial state**: `KamiPrivEnd.prelated_init` links the processor's reset state to the machine `s_reset` (CSRs `h_reset` all zero, M mode, pc 0), `s_reset_facts` gives `hw_ok h_reset`; composed with the software theorem in `KHw.hw_system` (§ 0) |
| `regs_initialized regs` | **proved likewise** (`riscvRegsInit`, registers 1 to 31 defined); same remark |
| RAM = `img_mem` | `img_mem` is the transcription of the four files `program0..3.hex` by `scripts/hex-to-coq.py`; the faithfulness of the transcription is checked (`--check`, replayed by `scripts/demo.sh`), not proved |
| `xs_img2` executable | modelling assumption of the base platform (riscv-coq materialises the executable addresses): the code and the boot stub |
| `Hled` | **proved** (`Hled_img`): 0x1001200c is in the GPIO0 range of the FE310 platform |
| `Stat2 imgP`, `KSafe imgP`, `DynBoot`, `UHi`, `CtxAll` | **proved** for the image |

Above this layer, the hardware assumptions of [tcb.md](tcb.en.md) remain: T-priv links Kami to this privileged machine under its own conditions; T2 to T6 (faithfulness of the specification, extraction, synthesis, place and route, peripherals); the U-mode fetch checked by the PMP is the subject of C4b.

## 5. Reproducing

```
scripts/kernel-build.sh ~/risc-v          # builds proofs/kernel against a built bedrock2 tree, then Print Assumptions
scripts/demo.sh                           # image + check-image.py + hex-to-coq.py --check + Verilator simulation
python3 scripts/hex-to-coq.py FOLDER --check proofs/kernel/KImageWords.v
```

If the image changes (new kernel, new program, new layout), regenerate `KImageWords.v` (`hex-to-coq.py FOLDER proofs/kernel/KImageWords.v`), then adapt `img_segs`/`pieces` in `KImageHex.v` and `KImageHex2.v` (the bounds of the segments) and the constants of `KImageStat.v`/`KImageBoot.v`.

Proof pitfalls met on the image (details in entry A2 of [tcb.md](tcb.en.md)): never leave a list of 32,768 bytes in a goal (`vm_compute` on a boolean only); never compare `img_mem` or `instrs_kernel` with anything else in a unification (`Opaque` is not enough); no setoid rewriting inside a deep `sep`.

## 6. What remains

- **Done on 2026-10-25 (A5)**: the link between the Kami processor and the reset machine, `KHw.hw_system` (§ 0). The hardware trust assumptions remain (privileged specification, extraction, synthesis, external memory and its initialisation, timer wire: [tcb.md](tcb.en.md)); `hw_system` is about execution prefixes (safety); the progress of the processor is `KHwProg.p4mm_output_progress` (T14, 2026-10-27, § 0 ter). The abstract link of every phase, composed with the processor, is `KHwL.hw_system_abs` (done the same day); the modelling assumption of `KIso` remains (tcb.md, A4: `CUser`, an abstract user step only changes the context of the current process).
- The limits of the isolation between processes: since C4c (2026-10-25) the code of each process is no longer readable nor executable by the other (per-process PMP, addresses included); the confinement of reads and of fetch remains a local lemma about the PMP, see [c4-isolation-memoire.md](c4-isolation-memoire.en.md) §12.
