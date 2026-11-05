# Aizelin roadmap

[Français](PLAN.md) · **English** — translation of the French document, which remains the reference. The milestone checklists (J0–J9) keep the wording of the original plan; the current status is in the sections “End-of-project plan” and “Assessment” further down, and in [README.en.md](README.en.md).

Plan written on 2026-10-09, updated on 2026-10-17 (assessment, limits and leads at the end of the document). Each milestone delivers something usable on its own. J0–J2 already give a chain “verified CPU → logic gates”. J3–J8 form a long-haul research project (the PLDI'21 work we start from is a team's): the stopping points are deliberate.

## Architecture principles

1. **Non-preemptible kernel**: interrupts masked in M mode while in the kernel. For the user, an entry into the kernel is an atomic step; the bedrock2 compiler's theorem then applies unchanged between two events.
2. **Static kernel**: 2 to 4 fixed processes, fixed memory partitions protected by the PMP, no dynamic allocation, round-robin scheduler on the timer.
3. **Minimal system calls**: `yield`, `send`/`recv` on fixed endpoints, `uart_write`, `exit`. Each has an abstract spec.
4. **Assembly stubs** for trap entry/exit (~50 instructions) proved at ISA level on riscv-coq, then exposed to bedrock2 as specified external calls.
5. On the CompCert side, system calls are **external functions** with an event trace.
6. **Every CPU extension** (M, Zicsr, traps, timer, PMP) is added **with** its refinement proof, never afterwards.

## Deviations from the plan

The plan can be revised (user's agreement, 2026-10-09). Each deviation is dated and justified here.

| Date | Deviation | Reason |
|---|---|---|
| 2026-10-09 | WSL distribution on **C:** (no more D:), no export/import | The new PC has a single disk, a C: SSD, 155 GB free |
| 2026-10-09 | `.wslconfig`: 11 GB / **6** processors / 8 GB swap on `C:\WSL` | Core Ultra 5 226V: 8 threads, not 12; keep 2 threads for Windows |
| 2026-10-09 | GitHub (`kovarci/RISC-V`, private) becomes the reference repository, builds in `~/risc-v` | Replaces the Windows mount + `updateInstead`; makes it possible to work from any PC |
| 2026-10-09 | Rocq **9.2.0** / OCaml **4.14.2** chosen, not “Coq 8.12” | bedrock2's CI builds Kami `rv32i` with Rocq 9.2; CompCert 3.18 accepts it too. The assumption “Kami requires Coq 8.12” came from an out-of-date README (ADR-0001) |
| 2026-10-09 | Submodules **riscv-formal, sail-riscv, riscv-arch-test postponed** to J1/J2 | Useless before J1; they weigh down the clone; the `riscv-arch-test` repository changed its default branch (`act4`) and choosing its version requires reading before pinning |
| 2026-10-09 | The J1 audit (matrix + end-to-end statement) is done **before** J0, by reading the code | It needs neither Linux nor a build; WSL not being installed, it was the work that could progress. The claims remain “read, not compiled” |
| 2026-10-10 | **Milestone J1b added**: close T11/T12 before extending the CPU | The first real `Print Assumptions` shows that the published `end2end_lightbulb` depends on the axiom `cheat` (Kami proofs disabled) and on 4 lemmas admitted deliberately by the author in 2025. Extending an unverified foundation would make no sense |
| 2026-10-09 | bedrock2 pinned at `f3d6551` (2026-09-18), not at the tip of `master` | Last commit whose Rocq 9.2 and `master` CI jobs are both green |
| 2026-10-14 | M extension done **before** Zicsr/traps, with a single-cycle combinational division | The most bounded first step of J3 (the pipeline's refinement chain is generic in `AbsExec`, so only the last proof step changes). A multi-cycle divider requires stalling the execute stage, hence redoing the pipeline proofs: postponed, and the frequency (5.9 MHz) is its price |
| 2026-10-16 | A3 (timer) in **three steps** (interrupt CSRs, interrupt entry from the software source `MSIP`, then external timer + wire `MTIP`); the timer `mtime`/`mtimecmp` is an **external peripheral** and its wire is an **oracle** in the specification; the hardware only takes an interrupt **before an instruction without memory access** | riscv-coq models no interrupt and has no `mtimecmp` CSR; intercepting the comparator in the core or taking the interrupt before a `lw`/`sw` would require a second hook in `reqLd`/`reqSt` (memory invariants of `ProcThreeStInv.v`). The permissive specification allows the delay; cost: latency bounded by a sequence of memory accesses, no liveness guarantee (`docs/j3b-zicsr-traps.md` §8) |
| 2026-10-14 | **Option A** (hardware traps in the Kami pipeline) chosen for the privileged part, instead of the fallback without a pipeline | J1's go/no-go leaned towards the fallback; steps A1 and A2 showed that the hook (`privIs`/`privVal`/`privNpc`/`privNext` in `AbsExec`) holds without touching the pipeline's generic proofs. Fallback criteria B/C kept (ADR-0005) |
| 2026-10-14 | **Two theorems** (T-user unchanged, T-priv new) | Keep the demo's theorem intact; the privileged platform (`proofs/priv/`) wraps `MinimalMMIO` without modifying it |
| 2026-10-17 | Interface of the timer wire: **register `mtip` + silent rule `irqSample` (`Nondet`) + one more argument to the `priv*` functions** (E5), instead of `Call irqPoll` (E2) or an input method (E1) of the scoping | No change to `KamiLabelR`, `mm` or `rv32PrivStr`; cost far below the abandonment criterion (one bullet per invariant lemma, an existence field, an instantiation). `docs/j3b-zicsr-traps.md` §8.10 |
| 2026-10-17 | `mip.MTIP` always reads 0 (the wire is an oracle, not a register) | Avoids an `r_mtip` field in the platform and one more gluing; deviation from the ISA recorded (`docs/tcb.md`) |
| 2026-10-18 | **riscv-coq patched** (`patches/riscv-coq/0001`) to know the PMP CSRs: its types `CSR`/`CSRField` are closed | The only ISA-conformant option (§9.5, option (a) chosen by the user); the base specification is no longer upstream's (gap T2 widened, `docs/tcb.md`) |
| 2026-10-17 | PMP (A4) proposed **without checking instruction accesses** (loads and stores only) | Avoids touching the fetch; to be validated with the user (`docs/j3b-zicsr-traps.md` §9) (fetch checked since, C4b) |
| 2026-10-25 | **C6 added** (correctness of the output: the port receives the repeated message), done before C1/C2 | No theorem said what the system writes; purely software work, possible without a board, offered as a recommendation and accepted (“keep moving forward”) |
| 2026-10-25 | **C7 added** (liveness of the output), done right after C6 | C6 only gave safety; the user asked “Yes, start C7”; the progress of the Kami processor remained out of reach (semantics without fairness) |
| 2026-10-27 | **Aizelin Lab, steps 1 to 4** done (`lab/`, `verif/lab/tb_lab.v`, `scripts/lab-trace.sh`), before C1/C2 | The user's goal “keep moving forward as much as possible”; the board is missing for C1/C2; the README announced the Lab as the next block, doable without hardware (Laboratory mode). No proof nor any file of the processor touched |
| 2026-10-28 | **Executable specification** added (`proofs/priv/SpecExec.v`, `verif/spec/`, `scripts/spec-check.sh`, [docs/spec-executable.en.md](docs/spec-executable.en.md)): the step of the privileged specification computed, proved to conform to `sat_step_irq`, extracted to OCaml and replayed against the Aizelin Lab traces, then (`spec-random`) against 100 random programs of `gen.py`; mitigates T3; then (`spec-arch`, `spec-priv`) the specification runs 44 riscv-arch-test tests with the same signatures as QEMU, and the hardware takes the same traps as QEMU on the `privilege` suite; mitigates T2 | The user's goal “keep moving forward as much as possible”; QEMU is not suitable (RAM base) and Spike is not installed (download to be validated by the user); comparing the simulated Verilog with the very specification of the theorems is stronger than with a reference simulator |
| 2026-10-28 | **`misa` and `fence` modelled** in the hardware and the specification (branch `misa-fence`, [docs/misa-fence-cadrage.en.md](docs/misa-fence-cadrage.en.md) §5): `fence` is a nop **in riscv-coq** (`patches/riscv-coq/0002`) and not in the privileged platform as the scoping planned; `misa` reads **`0x40101100`** (I, M **and U**) and not `0x40001100` (I and M) as requested | Requested by the user (“model misa (MXL=1, Extensions = I and M) and fence (nop)”); the nop in riscv-coq avoids the primitive `fence` everywhere (T-user and T-priv) without touching `SpecExec`; the U bit: the ISA sets it to 1 when user mode exists, which is the case of this core (J3b/A3.1); the scoping's variant had forgotten it. Going back to `0x40001100` only changes a constant. **Validated by the user on 2026-10-28** (“go continue then”, after comparing the two options) |
| 2026-10-28 | **Aizelin Lab, 3D view and bare programs** (`lab/vue3d.js`, `verif/lab/prog/`, `scripts/lab-prog.sh`) | The user's request: the Lab “remains too vague”; a clickable 3D FPGA board, a mode where each piece of information can be followed, a mode where each part of the processor lights up according to the program loaded. Visualisation only: no proof nor any file of the processor changes |
| 2026-10-28 | **Comparison with the official Sail model** (branch `spec-sail`, [docs/spec-sail.en.md](docs/spec-sail.en.md)): sail-riscv 0.16 downloaded (official binary) and configured like the core; riscv-arch-test, random programs and a directed catalogue (`verif/sail/ecarts-isa.S`) run on Sail, the hardware, QEMU and the specification | The user chose “Sail” among the tools proposed (Sail, Sail and Spike, nothing); it was the first weak point raised by the state of the art (T2). Result: agreement on the common domain, and seven deviations of the specification from the ISA not listed until then, recorded without being fixed (none is exercised by the system; can be fixed the way `misa-fence` was) |
| 2026-10-28 | **Deviations from the ISA found by Sail fixed in the hardware and the specification, proofs redone** (branch `isa-conf`, [docs/spec-sail.md](docs/spec-sail.en.md) §4) | The user's request, the way `misa-fence` was done. Fixed: reserved fields of `fence`/`fence.i`, `mtval` of a 16-bit instruction, non-existent CSRs trapping (map of Sail's 129 CSRs), existing CSRs without a register read as 0, `mtvec.MODE`, `pmpcfg` W without R, `mip.MSIP` read-only (the user's choice: no more software interrupt, the ISA allows it for a single core). Still recorded: `mcycle`/`minstret` read as 0 (the user's choice; real counters need a notion of cycle that the specification does not have), `sfence.vma`, `MPRV`/`TW`, the timer wire; and two choices the ISA leaves: `mtval` at 0 on a CSR access trap, `menvcfg.FIOM` frozen |
| 2026-10-30 | **isa-conf 2: remaining deliberate deviations** (branch `isa-conf2`, [docs/isa-conf2-cadrage.md](docs/isa-conf2-cadrage.en.md)), in three batches merged separately: A (`sfence.vma`, `uret`, `sret` illegal), B (`mstatus.TW` writable, the field `MPRV` added to the state), C (`MPRV` effective) | Proposed as a follow-up of `isa-conf`, announced, then accepted by the user (“Yes, isa-conf 2”). The catalogue extended to the SYSTEM space brought two more cases to light: `uret` without effect, and `sret` in M mode, which the specification did not define (riscv-coq read `SPP`, an absent field). `mtval` stays 0 on these traps, as on the CSR access traps (Sail puts the word there) |
| 2026-10-30 | **J9 reduced to an ASIC study** ([docs/j9-asic.en.md](docs/j9-asic.en.md)): LibreLane 3.0.16 instead of OpenLane 2, sky130 only, core with the 2^12-word instruction memory of the final theorem (not the 2^10 words of `hw/rtl/generated`), system RAM not laid out; KLayout DRC and XOR, neither Magic DRC nor LVS | No foundry and no purchase (the user asked for a study); OpenLane 2's successor is LibreLane; Magic exceeds the machine's memory (13 GB plus 8 GB of swap, shared) on this layout |

## Milestones

### J0 — Environment
- [x] WSL2 + Ubuntu 24.04 on C: ([docs/setup-wsl.en.md](docs/setup-wsl.en.md)), `.wslconfig` — done on 2026-10-10; system packages installed (Yosys 0.33, nextpnr-ecp5, Verilator 5.020, RISC-V gcc 13.2)
- [x] opam switch OCaml 4.14.2 + Rocq 9.2.0 (`env/setup-ubuntu.sh opam`) — done on 2026-10-10
- [x] Read bedrock2's CI; pin OCaml/Rocq in `env/versions.env` (Rocq 9.2.0, OCaml 4.14.2, on 2026-10-09)
- [x] Add as submodules (pinned commits): bedrock2 (recursive) and CompCert v3.18 — riscv-formal, sail-riscv, riscv-arch-test postponed (see “Deviations”)
- [x] bedrock2's `make` green: 615 `.vo`, no error, 1,796 s on 6 cores (2026-10-10, `make proofs`)
- [x] `Print Assumptions end2end_lightbulb` archived in [docs/tcb.md](docs/tcb-full.en.md) and [docs/axioms/](docs/axioms/) — **result: the published theorem is not clean** (axiom `cheat` + 4 admitted lemmas, T11/T12)
- [x] Experiment: re-enable the 19 disabled Kami proofs (`skip_proof.sh -r`) and re-read the axioms — done on 2026-10-10: 2 files broken by Rocq's change in hypothesis numbering, repaired (15-line patch), `cheat` gone

**Exit**: the foundation builds here and we know its axioms. Reached, with a finding that changes the plan: see “J1b”.

### J1b — Close the proof gaps of the foundation *(added on 2026-10-10)*
- [x] T11: the disabled Kami proofs compile under Rocq 9.2 after repairing `ProcDecSC.v` and `ProcThreeStInv.v`; `p4mm_correct` only has 2 standard axioms left (`patches/kami/`, applied by `scripts/j0-build.sh`)
- [x] T12: the 4 admitted lemmas are proved (`execLd`, `execLdZ`, `Consistency.fetch_ok`, `execSt`), patch `patches/bedrock2/` applied by `scripts/j0-build.sh`
- [x] `Print Assumptions end2end_lightbulb` only contains the 3 standard axioms (recorded on 2026-10-10, [docs/axioms/](docs/axioms/))

**Exit**: a really verified base to extend (J3+), instead of a base one only believes to be so. **Reached on 2026-10-10.**

### J1 — Reproduction and audit
- [x] Replay the lightbulb demo: Kami → Bluespec → `bsc` → Verilog → simulation — **done on 2026-10-12** ([docs/j1-demo-ampoule.en.md](docs/j1-demo-ampoule.en.md)): chain regenerated (`scripts/regen-verilog.sh`, `bsc` 2026.07.1) and compared with the 2020 shipped Verilog, 5,650 requests identical instant by instant; Verilator remained to be tried in J2
- [x] Read and paraphrase the statement of the end-to-end theorem (done by reading on 2026-10-09, in [docs/gap-analysis.en.md](docs/gap-analysis.en.md))
- [x] Fill the matrix of [docs/gap-analysis.en.md](docs/gap-analysis.en.md) (M, Zicsr, traps, privileges, PMP…) — **by reading only, without a build**; areas not read listed at the end of the document
- [x] **Go/no-go J3**: precise traps in the Kami pipeline — **go** (option A chosen on 2026-10-14, confirmed by A1 to A3.2: traps, interrupts and timer are in the pipeline, proofs done)

**Exit**: `docs/gap-analysis.md` complete.

### J2 — From RTL to gates
- [x] Yosys synthesis to ECP5, gate netlist — done on 2026-10-12 (`scripts/synth-ecp5.sh`: 41,121 LUT4, 2,493 flip-flops, fits in an 85k ECP5); **redone on 2026-10-17 with M, traps, interrupts and timer: 50,096 LUT4, 2,692 flip-flops, 10 MULT18X18D (≈ 60 %), place and route of the system 5.83 MHz**
- [~] **Formal RTL ↔ netlist equivalence** — **partial**: bounded check of 12 cycles on `mkTop` (`scripts/bmc-equiv.sh`, all inputs); the unbounded proof by induction did not succeed with Yosys's native flow; **with M (C3, 2026-10-23)**: `eqy` without an equivalence of `mkTop`, bounded check of 140 cycles from reset without a discrepancy (ABC bmc3), PDR, interpolation and rIC3 without a verdict, see [docs/j2-synthese-ecp5.en.md](docs/j2-synthese-ecp5.en.md) §2 ter; T4 stays open
- [x] Gate-level simulation — done on 2026-10-13 (`scripts/gate-sim.sh`, Verilator): 5,650 requests identical to the RTL; **redone with M**: netlist of the full system identical to the RTL (2026-10-25, `scripts/system-gate-sim.sh`), gate-level processor on the five bare programs of Aizelin Lab (2026-10-28, `scripts/prog-gate-sim.sh`) and on the random programs of `gen.py` in six variants, interrupts, U mode and PMP included (2026-10-29, `scripts/random-gate-sim.sh`), identical to the RTL
- [~] **riscv-formal** harness (RVFI port) and riscv-arch-test on the generated Verilog — **riscv-arch-test 3.9.1 done on 2026-10-14** (45 RV32I + RV32M tests identical to QEMU), **redone on 2026-10-17 on the Verilog with traps and timer: 38 identical, 0 failures, 9 skipped** (`scripts/arch-test.sh`, [docs/j2-synthese-ecp5.en.md](docs/j2-synthese-ecp5.en.md) §3 quater); **RVFI / riscv-formal: to do** (RVFI monitor in simulation done on 2026-10-29: `scripts/rvfi-sim.sh`, 307 runs without a discrepancy, `docs/c3-eqy/rvfi-evaluation.md`)
  - *Done as a partial replacement (2026-10-13)*: random differential test RV32I against an independent interpreter (`scripts/rv32i-random.sh`, 2,000 / 2,000 seeds); it revealed gap T13 (RAM of `system.v`), fixed at the source on 2026-10-25 (`patches/bedrock2/0008`). It replaces neither RVFI nor riscv-arch-test.
- [ ] UART “hello” on ULX3S (or simulation)

**Exit**: green equivalence logs; a running bitstream or an equivalent simulation.

### J3 — CPU extensions (the riskiest)
In order, each with its refinement proof:
- [x] M extension — done on 2026-10-14 ([docs/j3a-extension-m.en.md](docs/j3a-extension-m.en.md)): refinement proof against `run1 RV32IM`, `end2end_lightbulb` still at 3 standard axioms, RTL tested (4,000 random programs). **Cost: maximum frequency 5.9 MHz** (combinational division in one cycle), 45 % of the LUTs
- [x] **Zicsr + precise traps** (steps A0 to A2.3, 2026-10-14 to 2026-10-16, [docs/j3b-zicsr-traps.md](docs/j3b-zicsr-traps.en.md)): privileged platform (A0); privileged hook in `AbsExec` and Zicsr on five CSRs (A1); `ecall`, `ebreak`, `mret`, zero word, CSR permission (A2.1); jumps and branches with a misaligned target (A2.2); general illegal instruction, with `dec_inv_iff` (A2.3). T-user unchanged, T-priv proved, 3 standard axioms
- [x] **Timer and interrupts** (A3, 2026-10-16 to 2026-10-17, [§8](docs/j3b-zicsr-traps.en.md)): A3.0 CSRs `mstatus`/`mie`/`mip` (WARL fields, `wfi` and `sfence.vma` without effect); A3.1 interrupt entry from the `MSIP` source, U mode, invariant `priv_quiet` of T-user (patch `bedrock2/0004`); **A3.2 timer interrupt**: register `mtip` + rule `irqSample`, argument `mtip` of the `priv*` functions, cause MSI/MTI, assumption `∀ b` in T-priv, CLINT (`hw/rtl/clint.v`), extraction `irqIn` (patches `kami/0008`, `0009`, `bedrock2/0005`). Verified from a fresh clone, including an entirely pristine reproduction (3 standard axioms); tests `GEN_TIMER` 300/300
- [x] **A4 — Full U mode + PMP**: scoping written on 2026-10-17 ([§9](docs/j3b-zicsr-traps.en.md)); **A4.0 done on 2026-10-18** (§9.6, PMP CSRs, riscv-coq patched); **A4.1 done on 2026-10-18** (§9.7, `PmpSpec.v`, specification); **A4.2 done on 2026-10-19** (§9.9: checking of data accesses by the hardware, precise faults with causes 5 and 7, T-priv proved, `end2end_lightbulb` unchanged at 3 standard axioms); A4.3 (tests `GEN_PMP` 300/300, synthesis 50,196 LUT4 / 5.80 MHz, riscv-arch-test 38/0/9) done with A4.2. The fallback criterion (isolation in the memory glue, ADR-0005 option B) was not triggered. Pitfall at the end of the step: a scheduling cycle of `bsc` on `reqStF`, lifted by a method `sbNop` that changes no invariant

**Exit**: refinement theorem of the extended core, green architecture tests.

### J4 — Execution model of the kernel (design: [docs/j4-modele-noyau.en.md](docs/j4-modele-noyau.en.md))
- [x] J4.0 design (2026-10-19): decisions K1 to K6
- [x] J4.1 `proofs/priv/KernelModel.v` (`runs`, `runs_add`, `runs_step_embed`) and `proofs/priv/KernelCsr.v` (`step_csrrw_mscratch`, “elimination” form) done and compiled on 2026-10-19; the ordinary step remained to be done (see [docs/j4-modele-noyau.en.md](docs/j4-modele-noyau.en.md) §4)
- [x] J4.2 `trap_entry` proved at ISA level (2026-10-19): `KernelMem.v` (memory lemmas), `KernelTrip.v` (triples `Trip`/`St`), `KernelSaves.v` (`Trip_saves`), `KernelEntry.v` (`trap_entry_correct`, 42 instructions, only axiom `functional_extensionality_dep`), see [docs/j4-modele-noyau.en.md](docs/j4-modele-noyau.en.md) §5-7
- [x] J4.3 `trap_exit` proved (2026-10-19): `KernelLoads.v`, `KernelExit.v` (`trap_exit_correct`, 35 instructions, `mret` included), see [docs/j4-modele-noyau.en.md](docs/j4-modele-noyau.en.md) §8
- [x] J4.4 composition (2026-10-19): `KernelRT.v` (`RT`, `RT_embed`, `RT_after_embed`), `Trip` reworked on `RT`, `KernelRoundtrip.v` (`kernel_then_exit`), only axiom `functional_extensionality_dep`; the instantiation with `compiler_correct` for the real kernel is left to J5, see [docs/j4-modele-noyau.en.md](docs/j4-modele-noyau.en.md) §9

**Exit**: a trap entry/exit lemma composable with `compiler.Pipeline.compiler_correct`.

### J5 — Microkernel
- [x] Abstract spec and isolation theorem (2026-10-20): `proofs/kernel/AbsKernel.v`, see [docs/j5-micronoyau.en.md](docs/j5-micronoyau.en.md)
- [x] bedrock2 code: `send`, `recv`, `syscall`, `kernel_trap` (2026-10-20, `proofs/kernel/K*.v`)
- [x] Functional correctness against `AbsKernel.step`: `send_ok`, `recv_ok`, `syscall_ok`, `kernel_trap_ok` (0 axioms, [docs/j5-micronoyau.en.md](docs/j5-micronoyau.en.md) J5.3d); `compiler_correct` remained (J5.4)
- [x] Compiled kernel + exit (2026-10-20): `kernel_trap_compiled`, `kernel_roundtrip` (2 standard axioms, [docs/j5-micronoyau.en.md](docs/j5-micronoyau.en.md) J5.4); concrete isolation theorem `KIso.isolation_concrete` (J5.5, 0 axioms); the machine↔model link remained (assumption `CUser`, induction on machine executions) and J6

**Exit**: kernel proved against the abstract spec, with refinement on riscv-coq.

### J6 — User programs
- [x] Freestanding C compiled by CompCert (2026-10-20, `scripts/setup-compcert.sh`, `scripts/build-user.sh`, [docs/j6-programmes-utilisateur.en.md](docs/j6-programmes-utilisateur.en.md)); ABI: integers only, an anti-floating-point check
- [x] System call library (`sw/user/sys.s`, `syscall.h`)
- [x] **Translation validator** (2026-10-20, `proofs/user/Validate.v`, `scripts/validate-user.sh`): a Coq decoder from riscv-coq that checks the final binary against CompCert's `.s`
- [x] Demo (2026-10-20, `scripts/demo.sh`, [docs/j6-programmes-utilisateur.en.md](docs/j6-programmes-utilisateur.en.md)): 2 CompCert processes communicating through IPC via the bedrock2 kernel on the RTL (Verilator), output on the output port (LED register); limits listed in the doc
- [x] Cycle of a trap proved end to end on the kernel side (2026-10-20): `trap_cycle` (vector → kernel → exit) and `user_trap_cycle` (from the `ecall` in U mode, `KernelUser.v`, `KChain3.v`), see [docs/j6-programmes-utilisateur.en.md](docs/j6-programmes-utilisateur.en.md)
- [x] Confinement of user mode (2026-10-20): `KChain4.user_phase_cycle` (every RV32IM execution in U mode does not touch the kernel, thanks to the PMP, then the kernel's cycle applies); closes the assumption `CUser`; the chaining of phases (J8), user CSR instructions without a trap, global safety, the memory map checked on the image remained
- [x] `boot.s` proved (2026-10-20): `KernelBoot.boot_correct` (the 22 instructions `addi`/`lui`/`csrrw` then `mret` install `mtvec = 0x100`, `mscratch = 0x840`, `mepc = 0x2000`, the demo's PMP, `mstatus = 0`, and arrive in U mode at `0x2000`), machine words checked against the assembler (`scripts/check-boot.sh`); `KChain5.boot_phase_cycle` connects this state to `user_phase_cycle` (the assumptions on the CSRs disappear); the layout of the image (entry at `0x100`, context 0 at `0x840`, kernel below `0x2000`) and the points above remained
- [x] Chaining of phases (2026-10-21, partial J8): `KChain6.loop_step` (after a user phase and the kernel's cycle, the exit user state again satisfies the assumptions of `user_phase_cycle`), `Live`/`live_all`, `KChain7.boot_live` (from power-on, as many complete cycles as one wants under the layout assumptions `Stat`/`DynBoot` and the safety `UT` of good states); for that: kernel specification strengthened (`ctxs_rel`: the `ksp` words survive), entry code in `Rexec`, registers defined after `trap_exit`; `UT` (J7), `Ph_other`, the layout checked on the image remained
- [x] `Ph_other` closed (2026-10-21): a user-level CSR instruction without a trap is an ordinary step of the phase (`Ph_oth`, `PC_OtherNext`); no core CSR (PMP, trap vector) is accessible in U mode (`cfive_machine`); `UT` (J7) and the layout of the image remained

**Exit**: demo on FPGA or in simulation, kernel compiled by bedrock2, users by CompCert.

### J7 — CompCert ↔ riscv-coq bridge *(extended, research)*
- [ ] Simulation theorem CompCert `Asm` → riscv-coq, or a validator per program if the general proof is too expensive
- [x] Step 1 (2026-10-21, scope “binary of the two programs”): introduction rules `UT_*` (`KernelUT.v`), machine code of the programs (`KernelProgs.v`), phases of the producer (`KernelUProd.v`) and of the consumer (`KernelUCons.v`) up to each `ecall`; PMP with non-writable code (`pmpcfg0 = 0x0B0B0D08`, `lo = 0x4000`, stacks in the RAM 0x4000–0x8000)
- [x] Step 2 (2026-10-21): system invariant (`Good2`, `CtxAll`), `user_UT`, `loop_step2`, `live_all2`, `boot_live2`; kernel safety `KSafe` (assumption) and the verification from a fresh clone remained

**Exit**: gap removed from [docs/tcb.md](docs/tcb-full.en.md).

### J8 — End-to-end theorem
- [ ] Composition: kernel isolation + CompCert + CPU refinement (done since: `KHw.hw_system` and its variants, see “End-of-project plan” A5 and [docs/j8-theoreme-final.en.md](docs/j8-theoreme-final.en.md))
- [ ] `Print Assumptions` without an unexpected axiom (done: the 3 standard axioms for `KHw.hw_system`)

**Exit**: `proofs/system/` compiles.

### J9 — ASIC *(extended)*
- [x] ~~OpenLane 2~~ LibreLane 3.0.16 (its successor), sky130 — **study done (2026-11-02)**, [docs/j9-asic.en.md](docs/j9-asic.en.md): core (`mkTop`, 16 KiB instruction memory in 8 SRAM macros) placed and routed, 5.83 mm², 7.3 MHz at the typical corner
- [x] Gate-level simulation: routed netlist identical to the RTL over 3,000,000 cycles (bus and output of the demonstration)

**Exit**: a GDS that passes DRC/LVS. **Partly reached**: KLayout DRC and XOR without errors; neither Magic DRC nor LVS (Magic exceeds the machine's memory); no fabrication.

## Assessment on 2026-10-21

| Step | Date | Result |
|---|---|---|
| J0–J2 | 10-10 to 10-13 | Environment, really verified foundation (3 standard axioms), regenerated Verilog, ECP5 synthesis, gate-level simulation |
| J3 | 10-14 to 10-19 | M extension, Zicsr, traps, interrupts, timer, PMP; T-user unchanged, T-priv proved |
| J4 | 10-19 | `trap_entry`, `trap_exit` proved at ISA level |
| J5 | 10-20 | bedrock2 microkernel proved and compiled, isolation |
| J6 | 10-20 to 10-21 | CompCert programs, validator, RTL demo, `trap_cycle`, confinement by the PMP, `boot.s` proved, chaining of phases, `Ph_other` |
| J7 | 10-21 | `UT` proved on the machine code of both programs (`KernelUT/UProd/UCons/USys`), invariant `Good2`, `loop_step2`, `live_all2`, `boot_live2` |

**Decisions of the period (2026-10-21).** (1) Scope of J7 = binary of the two programs, no general simulation theorem. (2) PMP with non-writable code (`pmpcfg0 = 0x0B0B0D08`, `lo = 0x4000`, stacks in RAM) so that the user code enters `Rexec` and remains executable after the kernel; the price is recorded in `docs/tcb.md` (range `[0x4000, 0x10012000)` writable). (3) The kernel guarantees saved `pc` + 4 (`ctxs_trap`). (4) Kernel safety remains an explicit assumption (`KSafe`) (proved since: `KSafeImg.ksafe_img`, B3).

## End-of-project plan (2026-10-21)

Each line: what is needed, difficulty, dependency. “Done” = committed and verified from a fresh clone.

**A. Close the assumptions of the chaining theorem (software, doable here)**
1. **A1 — Layout of the image by computation**: instantiate `Params` with the real addresses of `scripts/mk-image.py` (entry 0x100, kernel 0x280, contexts 0x840, stacks 0x1000–0x1800, user code 0x2000–0x3080) and prove the arithmetic conditions of `Stat`; `Hklt` (the kernel's footprint is below `lo`) by computing footprints. Medium difficulty (≈ 300–500 lines of Coq). Depends on nothing.
2. **A2 — Boot state (done on 2026-10-24: `KImageHex2.dynboot_hex` proves `DynBoot`/`UHi` for the RAM filled with the real bytes of `program0..3.hex`, transcribed into Coq by `scripts/hex-to-coq.py` in `KImageWords.v`; `check-image.py` is now only an independent check)**: prove `DynBoot`, `UHi` and the initial `CtxAll` for the image of `mk-image.py` (contents of the contexts, empty queues, RAM present). Medium difficulty. Depends on A1.
3. **A3 — Final J8 statement (done: `KFinal.system_runs`, then `system_runs_hex` on the real image and `KReset.system_from_reset` from the reset state on 2026-10-24, `Hled` proved, `boot.s` in introduction form `KernelBootRT.boot_RT`; `hw_ok` at reset and defined registers remained)**: a single theorem `system_runs` (from the reset state, as many cycles as one wants) with its list of axioms and the only assumptions `KSafe`, `Hled`, reset. Low difficulty. Depends on A1, A2.
4. **A4 — Link with abstract isolation (done: `LiveA`, `system_runs_abs`, `abs_isolation`; version linked to each phase and composed with the processor on 2026-10-25: `KChain10.good2L_step`, `KHwL.hw_system_abs`; the modelling assumption `CUser` remains)**: each cycle of the system refines a step of `AbsKernel.step` (already in `KPostM`); state that the sequence of abstract states is a `CRun`, which applies `isolation_concrete` to the real executions. Medium to high difficulty (strengthen `Live`). Depends on A3.
4bis. **A5 — Link between the Kami processor and the reset machine (added on 2026-10-24; **done on 2026-10-25: `KHw.hw_system`**, 3 standard axioms; steps: `proofs/priv/KamiPrivEnd.v`, `prelated_init`, `p4mm_priv_sound`)**: T-priv on every execution of the pipelined processor from power-on, for every step invariant of the privileged platform; `hw_ok` and the defined registers proved from Kami's initial state. Finding on the way: `Live` only links the first phase to the execution (`Next` quantifies existentially over the kernel's entry and the next state); **A5.1 done on 2026-10-24**: `KChain9.good2_step`, `LiveC`, `KFinalC.system_from_reset_C` (linked phases). Then remained composing `system_from_reset_C` with `p4mm_priv_sound`: a step invariant derived from `RT`, exclusion of interrupts (no write to `mie`/`mip`), the equality `riscvMemInit` = `img_mem`, the simulation `kamiXAddrs` ⊇ `xs_img2`, instantiation of the maps. High difficulty (several days). Depends on A3.

**B. Kernel safety `KSafe` (the big work)**
5. **B1 — Introduction rules for M mode (done: `KernelMT.v`, `KernelMT2.v`; stubs `tramp_RT`, `trap_exit_RT`, `trap_entry_RT`)** for the ≈ 90 instructions of the stubs (`csrrw`, `csrrs`, `lw`, `sw`, `addi`, `jal`, `mret`…), on the model of `KernelUT.v`. Medium difficulty (long, repetitive).
6. **B2 — Accesses of the compiled kernel (done: `RT_embed_S`, `RT_frame`, `gate_img`, `RT_embed_restricted`; applied to `compiler_correct_wp`)** (obstacle of `docs/tcb.md`): either prove that every access of the generated code is aligned, or remove the requirement by making M mode insensitive to PMP boundaries (touches T-priv). High difficulty: an architecture decision. **Blocking for `KSafe`.**
7. **B3 — done on 2026-10-22 (`ksafe_img`, `KRTEmbed.v`, `KSafeImg.v`)**: termination of the kernel's cycle (already provided by `compiler_correct_wp`), assembling `RT t PostU`. Depends on B1, B2.

**C. Hardware and synthesis chain (requires a board or tools)**
8. **C1 — Test on a board**: pinout of the purchased board (`UART_PIN`), check the frequency, display the message. Depends on the purchase.
9. **C2 — `DP16KD` model** confronted with the real component (through the behaviour on the board). Depends on C1.
10. **C3 — Unbounded RTL↔netlist equivalence (`eqy`)**, RVFI + riscv-formal. **Attempted on 2026-10-23/24, did not succeed**: eqy (111 partitions out of 261, counterexamples of undetermined origin), ABC's PDR/interpolation, rIC3 (IC3 and k-induction) without a verdict; the only positive result: no difference over 140 cycles from reset with M (ABC's BMC). RVFI evaluated, not done (update of 2026-10-29: Aizelin Lab's bench provides almost all the port; obstacle, loading the program at reset, to be worked around by a graft). Possible next step: hand-written pipeline invariants (long, uncertain). Details `docs/j2-synthese-ecp5.md` §2 ter.
11. **C4 — Memory isolation between the two processes and fetch checking**: **done** (theorem in the execution on 2026-10-25: `KIsoMem.good2L_iso_step`, `KHwIso.hw_system_iso`; C4a on 2026-10-23: per-process PMP written by the exit stub, `user_store_confined`; C4b on 2026-10-24: fetch fault with cause 1 in the core, T-priv extended, tests `GEN_PMP`; C4c on 2026-10-25: per-process PMP addresses included, setting routines called by the exit stub, the code of each process is no longer readable nor executable by the other, `user_load_confined`/`user_fetch_confined`). Details [docs/c4-isolation-memoire.en.md](docs/c4-isolation-memoire.en.md).
12. **C5 — ASIC (J9)**: out of reach without access to a foundry; only studies. **Study done on 2026-11-02** ([docs/j9-asic.en.md](docs/j9-asic.en.md)): LibreLane 3.0.16 and sky130, 5.83 mm² core of which 2.28 mm² of SRAM, 7.3 MHz at the typical corner (3.6 MHz at the slow corner), 6.7 mW, routing and KLayout DRC without errors, gate-level simulation identical to the RTL; Magic DRC and LVS not done (memory).
13. **C6 — Correctness of the output** (added and done on 2026-10-25, [docs/c6-sortie.en.md](docs/c6-sortie.en.md)): `KHwOut.hw_output` — every trace of `p4mm` from power-on is linked to the log `outlog j`: the writes to the port 0x1001200c of `msg[0] << 16`, `msg[1] << 16`, …, in order, and nothing else (safety; 3 standard axioms). The input/output log is now tracked by all the proofs (programs, stubs, compiled kernel); automaton of the values `KOut.Auto`.
14. **C7 — Liveness of the output** (added and done on 2026-10-25, [docs/c7-vivacite.en.md](docs/c7-vivacite.en.md)): `KLive.system_output_live` — from reset, for every `n`, every execution of the specification machine reaches a state with log `outlog n` (measure `KOut.mu`: at most four phases per character); 2 standard axioms. Complement `KHwLive.hw_output_live` (same day, branch `c7-hw`): for every trace of the processor, the linked machine has log `outlog j` and, for every `n`, every execution of the specification from it writes at least `n` characters (3 standard axioms). No progress proved of the Kami processor itself (semantics without fairness; gap T14 of `docs/tcb.md`).
15. **T14 — Progress of the Kami pipeline** (scoped and measured on 2026-10-25, [docs/t14-progres-pipeline.md](docs/t14-progres-pipeline.en.md), **done on 2026-10-27**): target statement `p4mm_output_progress` (every trace of `p4mm` extends to a trace that writes `n` characters); five steps, 6 to 10 weeks, high risk (state relation `p4mm` ↔ `proc` to export from Kami's proofs, building `Step` in a symbolic state); measurement: on the demo, never more than 8 cycles without a retired instruction over 10,000,000 cycles (`verif/demo/tb_retire.v`). **T14.2 done on 2026-10-25** (“Yes, start T14.2”): `KamiProgress.proc_progress` — from every reachable state of the specification `proc` linked to a machine of the privileged platform, a finite sequence of steps leads to a state linked to an outcome of the step `run1` (Kami steps built explicitly, program loading included; T-priv's axioms). **T14.3 done on 2026-10-26** (on explicit decision): `KamiPipeRelD.p4mm_proc_stepSim`, `p4mm_step_rel`, `PipeRS_table` — the state relation between the pipeline `p4mm` and `proc` is exported from Kami's proofs (rule-by-rule simulations replayed, composed by a step simulation; no Kami file modified; same axioms): every step of `p4mm` is a step, possibly empty, of `proc`, and the rule of `proc` reads from the name of the rule of `p4mm` ([docs/t14-progres-pipeline.md](docs/t14-progres-pipeline.en.md) §7; estimate 2 to 4 weeks, actual: 1 day). **T14.4 done on 2026-10-26** (“Yes, start T14.4 here”): `KamiPipeProg.p4mm_progress` — from every reachable state of the pipeline `p4mm`, a built sequence of steps (at most 11 service steps once the program is loaded) retires an instruction, and `p4mm_progress_rel` reads it in `proc` as empty steps then an execution rule (Kami steps built explicitly, Kami's invariants carried by the relation of T14.3, two progress invariants added in Kami's style, a decreasing measure; [docs/t14-progres-pipeline.md](docs/t14-progres-pipeline.en.md) §8; estimate 2 to 4 weeks, actual: 1 day). **T14.5 done on 2026-10-27** (the user's goal: “keep moving forward as much as possible on the project”): `KHwProg.p4mm_output_progress` — every trace of the pipelined processor from power-on extends, through a finite sequence of Kami steps, to a trace whose MMIO events are exactly the first `j ≥ n` characters of the message, for every `n`; `hw_output_progress` joins the safety of C6 to it. Generic hardware part `KamiHwProg.p4mm_spec_progress` (T14.4 iterated, read in `proc` through T14.3 then in the specification through T-priv, a measure of program loading), kernel part through `KHwProg.liveI_ev` (the liveness of C7 with interrupts, on the shadow machine); [docs/t14-progres-pipeline.md](docs/t14-progres-pipeline.en.md) §9; estimate 2 to 3 days, actual: half a day. The target statement of T14 is proved; out of reach remain real time (Kami steps, not cycles) and the scheduler of `bsc` (T3).

**Order of execution**: A1 → A2 → A3 → A4, then B1 (pending the decision on B2), C3; C1/C2/C4 when the board is available. **Assessment on 2026-10-25**: A1–A5, B1–B3, C4, C6, C7 done (A5: the system composed with the Kami processor, `KHw.hw_system`, and with the abstract link of every phase, `KHwL.hw_system_abs`); C3 attempted without a verdict; T14 closed on 2026-10-27 (T14.2 to T14.5 done: the specification `proc` progresses, the relation `p4mm` ↔ `proc` is exported, the pipeline always retires an instruction, and the output of the pipelined processor progresses, `KHwProg.p4mm_output_progress`); C1/C2 (board) and C5 remain.

## Known limits

See [docs/tcb.md](docs/tcb-full.en.md) ([English summary](docs/tcb.en.md)). In short: unproved tools (Rocq, Bluespec, Yosys, nextpnr, assembler, CompCert); privileged specifications written here; external memory and its initialisation by the `.hex` files modelled (`img_vec`); timer wire as an oracle; the memory isolation proved in the execution (`hw_system_iso`) is about writes and goes through the proofs of the two binaries, the confinement of reads and fetch is local (`user_load_confined`, `user_fetch_confined`); interrupts modelled but disabled by the image (`IrqOff`, no preemption); ≈ 6 MHz, no test on a board.

## Possible improvements

- **Frequency and area**: multi-cycle divider; reduce the LUTs before the PMP.
- **Interrupts**: readable `mip.MTIP`, vectored `mtvec` (A3.3), interrupt before a load/store (shares the PMP's second hook), `MEIP`.
- **Proofs**: selections by structure rather than by hypothesis number; persistent `rocq repl` sessions for the bridge proofs (15 to 35 min per build otherwise); split `KamiRiscvStep.v`.
- **Verification**: `eqy`, RVFI + riscv-formal (port and the obstacle of loading at reset recorded on 2026-10-29, `docs/c3-eqy/rvfi-evaluation.md`), ULX3S board; executable specification (done on 2026-10-28, stores compared on the bus, 1,100 random programs, `misa` and `fence` modelled, Sail comparison done): traces with timer interrupts (comparator outside the FE310 platform); hand-written `system.v` formally verified (done on 2026-10-30, `scripts/formal-system.sh`: RAM ≡ Kami's memory, CLINT, decoding, serial transmitter, `FIFO2` queues of `Top.bsv`, protocol of the generated processor); stages of the generated processor confronted rule by rule with the ISA, Kami's rules and the privileged specification, epoch invariant by induction (done on 2026-10-31, `docs/t3-m-formel.en.md`: T3 mitigated).
- **Tooling**: idempotent `j0-build.sh`; a single script that regenerates all the patches (pitfalls met: files ignored by `.gitignore`, order of the patches); continuous integration (**light, done on 2026-10-31**: `.github/workflows/verif-legere.yml`, on every push to `main`, bilingual documentation, the ten formal tasks of `system.v` and, since the same day, the tasks of `mkTop.v` under one minute on the frozen copy `verif/formal/gen/` and the M extension compiled by the published `bsc`, with OSS CAD Suite, about two minutes; Rocq builds, synthesis and simulations stay outside CI).
- **Isolation**: more PMP regions.

## Risks

| Risk | Countermeasure |
|---|---|
| Drift of Rocq/Coq versions (Kami is old) | Versions pinned in `env/versions.env`, never `opam upgrade`; Kami only used through bedrock2's vendored copy |
| Long builds, 15.7 GB of RAM | `.wslconfig` 11 GB for WSL, `make -j6` (`JOBS=` adjustable) |
| Precise traps in a Kami pipeline | **Lifted** (A1 to A4.2 done, 2026-10-14 to 2026-10-19): traps, interrupts, timer and PMP access faults |
| CompCert assumes RV IMFD + hard-float ABI (ILP32D), the CPU has no F/D | Integer programs only; ABI checked in J6 |
| Disk (C: 155 GB free, single SSD) | WSL distro on C:, regular purging of build artefacts |
| CompCert licence (non-commercial for the free version) | Research/educational use; to review before any commercial distribution |
| Chip area (≈ 60 % of the ECP5-85k) and frequency (≈ 6 MHz) | Measure at every step; reduce before the PMP; multi-cycle divider |
| Fragile bridge proofs (hypothesis numbers) and long builds | Selections by structure, opaque `quiet_prop`, `rocq repl` sessions; reproduction from a fresh clone before every merge |
| PMP: second hook in the pipeline's memory accesses (A4.2) | **Lifted** on 2026-10-19 (A4.2 done); the fallback criterion of the scoping (§9.4) was not used |
