# C6 — correctness of the output: the system prints “Hello from CompCert” (scoping, 2026-10-25)

[Français](c6-sortie.md) · **English** — translation of the French document, which remains the reference.

> **Scope.** Holds for the version without interrupts (tag `v0.5-t9-abi`). On the current image, output safety is `KOutQD12.hw_system_Q_out_D`.

**Goal.** The current theorems (`KHw.hw_system`, `KHwL.hw_system_abs`, `KHwIso.hw_system_iso`) say that the log of every execution of the processor is that of a safe, isolated specification machine that chains its phases; **none says what the system writes on the output port**. Target: every trace of `p4mm` from power-on contains only writes to the port 0x1001200c, and the values written are, in order, a prefix of `msg[0] << 16, msg[1] << 16, …` repeated (`msg` = “Hello from CompCert\n”).

**Why it is true.** Every trap switches process (`curp' = curp + 1 mod 2`): the producer sends `msg[i]` (trap, switch to the consumer), the consumer receives it (trap), the producer computes `i + 1` and yields (trap), the consumer writes the received character then yields (trap). The queue never holds more than one element; no character is lost.

**Obstacle.** The input/output log (`getLog`) is not tracked by any proof: `USt` (programs), `St`/`StRet` (kernel stubs) leave it free; only `KPostM` says that the compiled kernel does not change it.

**Steps.**
1. **Programs**: `USt` carries the log; the `UT_*` rules preserve it, `UT_sw_mmio` adds the write to it; `user_UTR` returns the log at the trap (unchanged, or an event of the port for the consumer's phase that follows `recv`).
2. **Kernel cycle**: the log does not change from the trap to the next good state (entry and exit stubs, trampoline, PMP routines, compiled kernel) — variants of the `MT_*` rules and of the `KRTEmbedQ` chain that carry the log.
3. **Values**: an invariant at good states linking the producer's index, the queue of endpoint 0, the consumer's `recv` return register and the log (a four-state automaton); preserved by every phase (strengthened `good2L_step`).
4. **Processor**: monotonicity of the log, existence of an execution (non-vacuity), composition with `p4mm_priv_sound` like `hw_system`.

**Estimated cost.** Several long sessions (steps 1 and 2: redesign of the state predicates; step 3: proofs about the values). Started on 2026-10-25.

## Progress

- **Step 1 (done, 2026-10-25)**: `TrapState` says that the trap does not change the log; `USt pc regs mem xa lg h` carries the log, the `UT_*` rules preserve it and `UT_sw_mmio` adds the write to it (`mmioStoreEvent`, at the head like `withLogItem`); `TrapAt … lg h` and `TrapAny lg h` carry the log at the trap. The consumer resumed after `recv` (0x3068) writes `cons_out v lg` (`KernelUCons`): nothing if `v = −1`, otherwise the write of `v << 16` to 0x1001200c; `user_UT`/`user_UTR` return `phase_log pc regs lg` (`KernelUSys`). On the kernel side, `KSafe`/`KSafeG`/`KSafeH` quantify over the log of the trap (no use yet).
- **Step 2 (done, 2026-10-25)**: `St pc regs mem xa lg h` and `StRet regs mem xa lg h` carry the log, all the rules of the stubs (`TripE_*`, `Trip_*`, `MT_*`, PMP routines, trampoline, entry, exit, `boot.s`) preserve it; `ExitFinalA` links it to the machine returned by the kernel; `KChain.kernel_trap_compiled_log`: the compiled kernel returns the starting log (`KPost`). `KChain9.KSafeG` now says: from the arrival state of a trap with log `lg`, every execution of the kernel reaches a `Good2L` state **with log `lg`** (`logOf s = lg`); `ksafeG_img` proved. The theorems from reset start from the empty log.
- **Step 3 (done, 2026-10-25)**:
  - *Values at the trap*: `UEnv` and `MsgR00` carry the exact bytes of `msg` (`KernelProgs.msgz`); the phases of the two programs return the registers the kernel needs at the `ecall` — `SendV s` (s0 = s, a0 = 0, a1 = `msgw s`), `YieldV s` (s0 = next index, `nextz`), `RecvV` (a0 = 0, a1 = −1); `KernelUSysR.user_UTRV` adds `TrapVal` (address of the `ecall`, site predicate, values) to `user_UTR`.
  - *After the kernel*: `KChain8.good2_after_cycle_w` exposes the witnesses of the next good state; `KChain9.NextW`/`KSafeGW` (`ksafeGW_img`) link that good state exactly to the trap: next process, abstract step `AbsKernel.step` on the entry contexts, exit contexts (`ctxs_trap`), pc and registers taken from the context of the next process.
  - *The automaton* (`proofs/kernel/KOut.v`): `outlog k` (the expected log after `k` characters); `Auto` with six states (A: the producer starts; B: the consumer starts, `msg[0]` in the queue; C: the producer resumes after `send`, the consumer has received `msg[i]`; D: the consumer resumes after `recv` with `msg[i]`; E: the producer resumes after `yield`; F: the consumer resumes after `yield`, `msg[i]` in the queue), with `i = k mod 20`; `GoodO k`; `auto_next` (the six transitions, with `decode_send`/`recv`/`yield` and `agree_send`/`recv`/`yield` for the abstract step); **`goodO_step`**: from `GoodO k`, every execution makes a user phase up to a trap then a kernel cycle and reaches `GoodO k` or `GoodO (k + 1)`; **`system_from_reset_O`**: from reset, every execution reaches `GoodO 0`.
- **Step 4 (done, 2026-10-25)** (`proofs/kernel/KHwOut.v`, generic lemmas at the end of `KernelUSysR.v`): `sat_step_LE` (every step extends the log: new events at the head), `sat_step_nv` (every step has an outcome: `nonmem_load` requires a readable value); `SysInvO s` (every execution from `s` reaches a `GoodO k`) is preserved by every step and true at reset; **`sysinvO_log`**: the log of every state that satisfies `SysInvO` is an `outlog j` (it is a suffix of the log of a `GoodO k` reached); `HInvO`, `hinvO_step`, `hinvO_reset` as in `KHwL`.

## Result

**`KHwOut.hw_output`**: for every trace `t` of the pipelined Kami processor `p4mm` from power-on (memory initialised with the image), there exist a trace of events `t'` (`KamiLabelSeqR t t'`), a machine `s` (`HInvO s`) and an integer `j` such that `t'` is linked to the log of `s` (`traces_related`) and that log equals `outlog j`: exactly the writes to the port 0x1001200c of `msg[0] << 16`, `msg[1] << 16`, …, `msg[(j − 1) mod 20] << 16` (`outlog_S`, `outev`), in order, and no other input/output event. Axioms: `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` (like `hw_system`). Verified from a fresh clone on 2026-10-25 (`~/risc-v-fresh12`, commit `0d4bb9a`: incremental `make` rc=0, `scripts/kernel-build.sh` 47 files without an error, same axioms; details in [docs/tcb.md](tcb.en.md)).

**What the theorem does not say.** It is a safety property: the observed output is a prefix of the expected output; it does not say that `j` grows (no liveness, no latency; liveness is C7, [c7-vivacite.en.md](c7-vivacite.en.md)). The port is a peripheral of the platform (`isMMIOAddr`/`isMMIOAligned` at 0x1001200c, `KImageHex2.Hled_img`); its hardware model remains gap T6 of [docs/tcb.md](tcb.en.md). The value written is the word `msg[i] << 16` (the character in byte 2), as the CompCert consumer stores it; what the serial transmitter makes of it is not proved.

**With three processes** (branch `n3-etape2`, [scoping](n-processus-cadrage.en.md) §6): `Auto` has nine states (A–F plus GB, GD, GF: process 2 after B, D, F); the statement of `hw_output` is unchanged.
