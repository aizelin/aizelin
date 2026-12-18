# The core and its specification checked against the official Sail model

[Français](spec-sail.md) · **English** — translation of the French document, which remains the reference.

2026-10-28, branch `spec-sail`. Gap targeted: **T2** of [tcb.md](tcb.en.md) ([English summary](tcb.en.md)), the faithfulness of the specification to the RISC-V ISA. The privileged specification is written in this repository (`proofs/priv/`) on top of riscv-coq, itself patched; it had only been cross-checked by QEMU and by interpreters written here. Sail is the reference model of RISC-V International ([sail-riscv](https://github.com/riscv/sail-riscv)): comparing it with the hardware and with the specification of the theorems answers the first objection a reviewer would raise ([etat-de-l-art.en.md](etat-de-l-art.en.md)). These cross-checks are tests; an equivalence proof with the Rocq output of the same model has been started (2026-11-10, computational instructions): [spec-sail-preuve-cadrage.en.md](spec-sail-preuve-cadrage.en.md).

## 1. The tool

`sail_riscv_sim`, the official binary of version **0.16** (16 October 2026), downloaded with the project owner's agreement (`sail-riscv-Linux-x86_64.tar.gz`, sha256 `f9bb8a32b8f3eddbdf69b3a29d96dff4ba1e77f45877165e0478418367da6bee`), installed under WSL in `~/ext/sail-0.16`; it only depends on the C library.

**Configuration of the core**: `scripts/sail-config.py` starts from Sail's default RV32 configuration (`--rv32 --print-default-config`) and restricts it to what the core implements. Resulting ISA string: `rv32im_zicsr_zifencei`.

| Parameter | Value | Reason |
|---|---|---|
| extensions | I, M, Zicsr, Zifencei; M and U modes; no A, C, F, D, V, B, S, H, no counters | the core; `misa` = `0x40101100`, read-only |
| `mtvec` | direct only | deliberate deviation already listed |
| PMP | 16 entries, 4 of them usable, TOR only | `pmpcfg0`, `pmpaddr0..3` of the core |
| memory | 32 KiB RAM at address 0, output port and SPI as I/O memory | `system.v`, `verif/arch-test/link_hw.ld` |
| CLINT | absent | in the core, the timer wire is an oracle (`mip.MTIP` reads 0); Sail's CLINT would set MTIP right from reset (`mtimecmp` = 0) |
| `mtval` of `ebreak` | 0 | a choice left by the ISA; the core, like QEMU, puts 0 there |
| `wfi` | nop | deliberate deviation already listed |

## 2. Architecture tests

`scripts/arch-test.sh` with `SAIL` has Sail run each test **on the hardware's binary** (linked at address 0), up to the final loop `arch_halt_loop`, and compares its signature with those of the hardware, QEMU and the specification extracted from Coq (`SPEC_RUN`). Suites I, M and `privilege` (`MISALIGN=1`):

| | Tests | Sail = hardware = specification | Sail = QEMU |
|---|---|---|---|
| I (including `fence-01`) | 32 | 32 | 32 |
| M | 8 | 8 | 8 |
| `privilege` | 15 | 15 | 14 |

The only difference with QEMU, `misalign-jal-01`, is the absolute address that QEMU, linked at 0x80000000, stores in the signature: Sail, linked at 0 like the hardware, gives the signature of the hardware and of the specification. **On the 55 tests, the official model, the simulated Verilog and the specification of the theorems produce the same signature.**

## 3. Random programs

`scripts/sail-random.sh` has Sail run every program of `verif/rv32i-random/gen.py` (ELF linked at 0 through `.incbin`, stop on the final loop `jal x0, 0`, RAM dump) and compares its final memory (data area, trap log, registers and CSRs stored at the end of the program) with `expected.txt`, the final memory of `gen.py`'s interpreter, which the hardware reproduces (`scripts/rv32i-random.sh`).

The programs of `gen.py` also exercise behaviours where the core departs from the ISA, or makes a choice the ISA allows differently from Sail (§4). The mode `GEN_SAIL=1` excludes them, and only them: no CSR access trap (non-existent CSR or write to a read-only CSR: the core sets `mtval` to 0, Sail puts the word there), no `mcycle`, `minstret` and their high halves (read as 0 by the core), no `sfence.vma`, no write to `menvcfg` (`FIOM` frozen at 0 by the core), and legal values for `mstatus` (`MPP` in {U, M}; `TW` and, with `GEN_TRAP`, `MPRV` writable since `isa-conf2`), `mcause` (existing codes), `pmpcfg0` (neither the `L` lock nor `NA4`/`NAPOT`, absent from the core) and `pmpaddr` (30 bits). Since `isa-conf`, it keeps what the fixes brought into the common domain: any `mtvec` (`MODE` legalised), `pmpcfg0` with W without R (legalised), writes to `mip` (`MSIP` read-only), existing CSRs without a register (read as 0), illegal instructions that a 16-bit encoding designates, `fence`/`fence.i` with reserved fields (executed). The rest is unchanged: RV32IM computation, loads and stores, jumps and branches (including to a misaligned target), the core's CSRs, `ecall`, `ebreak`, `mret`, blocks in U mode, PMP on data and on fetch.

Campaign (seeds 1 to 200 of each variant, 600 instructions): see §6.

To find the cause of a divergence, the trace alignment tool `scripts/sail-diff.py` (reference step by step against `--trace-instr --trace-reg --trace-csr`, register files compared after every step) was used to classify every case; it also showed that the reference and Sail count a refused fetch differently (a step of its own, or attached to the previous instruction), which is not a discrepancy.

### 3 bis. Aizelin Lab programs

`scripts/sail-lab.py TRACE ELF SAIL CONFIG` checks a Lab trace (instructions retired by the Verilog) against Sail running the same ELF: one instruction per step, address and full register file after every step, up to the final loop. On the five bare programs (`verif/lab/prog`, 2026-10-28): 48,347 identical instructions (`bonjour` 2,636, `ampoule` 2,791, `calcul` 13,500, `tri` 11,173, `trap` 18,247 including 4 traps in M mode), the misaligned `lw` of `trap.s` included (Sail, configured like the core, performs the access). The Lab's local service (`scripts/lab-serve.py`, variables `SAIL` and `SAIL_CONFIG`) makes the same check for a program written in the page; a program that reads a non-existent CSR used to show the deviation of §4 there (the core read 0xffffffff, Sail raises an illegal instruction), displayed at the top of the trace; since `isa-conf`, both raise the illegal instruction, and only `mtval` differs (0 for the core, the word for Sail: a choice the ISA leaves).

## 4. Deviations of the core from the ISA brought to light

The directed test `verif/sail/ecarts-isa.S` (`EXTS="" EXTRA=verif/sail/ecarts-isa.S scripts/arch-test.sh`) triggers each case and stores what it observes; the hardware and the specification of the theorems give the same result everywhere (they are linked by T-priv): **these deviations were in the specification itself**, not only in the Verilog. The project owner asked to fix them in the hardware and the specification, proofs redone (branch `isa-conf`, 2026-10-28, the way `misa-fence` was done); the middle column says what the core and the specification do since.

| Case | ISA (and Sail) | Core and specification | Fix |
|---|---|---|---|
| Non-existent CSRs: `ustatus` (0x000), `sedeleg` (0x102), `sstatus`, `sie`, `sip` (no S mode), any address outside the map | illegal instruction | **fixed**: illegal instruction (before: read `0xFFFFFFFF` or 0, write ignored) | map of the existing CSRs taken from Sail (`csr_exists`, 129 addresses), checked by riscv-coq's `ExecuteCSR.checkPermissions` (`patches/riscv-coq/0004`) and by the hardware (`rv32CsrExists`, `patches/kami/0015`) |
| Existing CSRs without a register in the core: `mhpmcounter3..31` and their high halves, `mhpmevent3..31`, `mcounteren`, `menvcfg(h)`, `mstatush`, `pmpcfg1..3`, `pmpaddr4..15`, `mvendorid`, `marchid`, `mimpid`, `mconfigptr` | read as 0 | **fixed**: read as 0, write ignored (before: `mhpmcounter3` read `0xFFFFFFFF`, the others read -1 or undefined in the specification) | read 0 by default in `CSRGetSet` (`patches/riscv-coq/0004`), class `CZero` of `CsrSpec` |
| `mip.MSIP` | read-only, set by an `msip` register in memory; a single-core system may freeze it at 0 (ISA, §3.1.9) | **fixed**: read-only, always 0 (before: set and cleared by a CSR instruction); no more software interrupt | the project owner's choice; `regs_set MSIP` without effect, `rv32NxMsip` |
| `mtvec.MODE` = 1 (vectored, not implemented) or reserved | legalised (reads back 0) | **fixed**: reads back 0 (before: read back as written, traps still going to the base) | `mtvec` aligned on 4 on write |
| `fence` with non-zero `rd`, `rs1` or `fm`; `fence.i` with a non-zero immediate, `rs1` or `rd` | executed (reserved fields, to be ignored) | **fixed**: executed without writing `rd` (before: illegal instruction) | riscv-coq's decoder (`Decode.v`, `patches/riscv-coq/0003`) and Kami's, `rv32GetDst` (x0 for MISC-MEM, `patches/kami/0014`) |
| `mtval` of an illegal instruction whose two low bits are not 11 | the 16 bits of the instruction (encoding of a 16-bit instruction) | **fixed**: the 16 bits (before: the 32-bit word) | riscv-coq's `Execute.v`, `CsrSpec` and Kami |
| `pmpcfg` with W without R (reserved) | legalised (Sail: R, W and X cleared) | **fixed**: R, W and X cleared (before: kept) | `pmp_legal` (`PmpSpec`), `rv32PmpLegal` |
| `mcycle`, `minstret` and their high halves | count | read as 0, write ignored (before: read -1 or undefined) | **remaining deviation**, the project owner's choice: real counters need a notion of cycle that the specification does not have |
| `sfence.vma` without S mode | illegal instruction | **fixed** (`isa-conf2`, 2026-10-30): illegal instruction, `mtval` 0 (before: nop, listed deliberate deviation) | `ExecuteCSR.execute` of riscv-coq (`patches/riscv-coq/0005`), `rv32TrapNow` (`patches/kami/0016`) |
| `uret` (N extension withdrawn from the ISA) | illegal instruction | **fixed** (`isa-conf2`): illegal instruction, `mtval` 0 (before: nop; brought to light by case 44 of the catalogue) | same; `uret` becomes a privileged word for the core (`rv32PrivIs`) |
| `sret` in M mode (no S mode) | illegal instruction | **fixed** (`isa-conf2`): illegal instruction, `mtval` 0, in both modes; before, the core already took this trap but the specification did not define the instruction (riscv-coq, raising nothing when the mode is at least S, read `SPP`, an absent field: case 55) | `patches/riscv-coq/0005` |
| `mstatus.TW` | writable (U mode exists) | **fixed** (`isa-conf2`, batch B): writable, read back at bit 21; `wfi` stays without effect, which the ISA allows when the instruction completes at once (Sail chooses the time limit 0 and raises the illegal instruction in U mode if TW = 1: a different, permitted choice) | `patches/kami/0017`, field `h_tw`/`r_tw` |
| `mstatus.MPRV` | writable and effective (U mode exists) | **fixed** (`isa-conf2`, batch C, 2026-11-03): writable, read back at bit 17; with MPRV = 1, the data accesses of M mode are checked by the PMP with mode `MPP`; an `mret` to U clears it (before: frozen at 0) | `patches/kami/0018`, `patches/riscv-coq/0006`, `PrivPlatform.data_mode` |
| `mip.MTIP` | reflects the CLINT's comparator | reads 0 | **already listed** (the timer wire is an oracle) |

Not deviations, the ISA leaving the choice: `mtval` at 0 on CSR access traps, non-existent CSRs included, and (since `isa-conf2`) on `sfence.vma`, `uret` and `sret` (Sail puts the word, the core puts it for an undecodable instruction: Sail has only one setting for both), a reserved code written into `mcause` (WLRL: the core keeps it, Sail keeps the old value), the bits of `pmpaddr` beyond 32 bits of physical address (the core keeps them, Sail reads them as 0), `menvcfg.FIOM` frozen at 0 (allowed without S mode; Sail keeps it writable), the `L` lock and the `NA4`/`NAPOT` modes of the PMP, absent from the core and read as 0 (the privileged ISA declares all the fields of the PMP CSRs WARL, which may be frozen at zero; Sail implements them), the absence of the counters `cycle`, `time`, `instret` (Zicntr), and the delay of an interrupt (the core does not take it before a load or a store).

**Scope.** No program of the system touches these cases: the image (boot, stubs, kernel, two CompCert binaries) only accesses `mstatus`, `mtvec`, `mscratch`, `mepc`, `mcause`, `mtval` and the PMP CSRs, with legal values, and contains no `fence`, no `sfence.vma`, no access to `mip`. The theorems therefore held as they were for the system, and the fixes do not change its executions; they change what can be claimed about the core's conformance to the ISA outside this system.

## 5. Reproducing

```bash
SAIL=~/ext/sail-0.16/x/sail-riscv-Linux-x86_64/bin/sail_riscv_sim SPEC_RUN=~/risc-v/tmp/spec/spec-run EXTS="I M privilege" MISALIGN=1 GEN=hw/rtl/generated-iaddr12 CODE_LIMIT=16384 scripts/arch-test.sh
```

```bash
SAIL=~/ext/sail-0.16/x/sail-riscv-Linux-x86_64/bin/sail_riscv_sim GEN_SAIL=1 GEN_PMP=1 scripts/sail-random.sh 200
```

```bash
SAIL=~/ext/sail-0.16/x/sail-riscv-Linux-x86_64/bin/sail_riscv_sim SPEC_RUN=~/risc-v/tmp/spec/spec-run EXTS="" EXTRA=verif/sail/ecarts-isa.S GEN=hw/rtl/generated-iaddr12 CODE_LIMIT=16384 scripts/arch-test.sh
```

The last one fails by construction (the catalogue differs from Sail): read the signatures in `tmp/arch-test/aizelin-ecarts-isa/` (`hw.sig`, `spec.sig`, `sail.sig`, `qemu.sig`, two words per case).

## 6. Results of the campaign

`GEN_SAIL=1`, seeds 1 to 200 of each variant, 600 instructions, development clone `~/risc-v-mf` (Verilog of `misa-fence`):

| Variant | Sail = reference | Hardware = reference |
|---|---|---|
| base (RV32IM, memory, jumps) | 200 / 200 | 200 / 200 |
| `GEN_CSR` | 200 / 200 | 200 / 200 |
| `GEN_TRAP` | 200 / 200 | 200 / 200 |
| `GEN_IRQ` (blocks in U mode, `ecall` from U) | 200 / 200 | 200 / 200 |
| `GEN_PMP` (PMP regions, data and fetch faults in U mode) | 200 / 200 | 200 / 200 |
| **total** | **1,000 / 1,000** | **1,000 / 1,000** |

On this domain, the official model, the reference interpreter and the simulated Verilog leave the same final memory, trap log included (`mepc` and `mcause` of every trap). Sail runs in about 35 s for 200 programs. Outside this domain, the divergences of the first attempt (without `GEN_SAIL`), analysed one by one with the alignment tool, about twenty seeds of the four variants, all fall under a case of §4, or under Sail's CLINT before it was removed from the configuration (MTIP set right from reset).

**After `isa-conf`** (2026-10-29, regenerated Verilog of the branch, domain of `GEN_SAIL` widened to the fixed cases, §3): the same table, redone, still gives 1,000 / 1,000 on Sail and 1,000 / 1,000 on the hardware. Without `GEN_SAIL`, the hardware agrees with the reference on 1,000 / 1,000 seeds (and 200 / 200 with `GEN_TIMER`), the specification extracted from Coq on 120 / 120 (`scripts/spec-random.sh`, seeds 1 to 40 of `GEN_TRAP`, `GEN_IRQ`, `GEN_PMP`); riscv-arch-test: 55 signatures Sail = hardware = specification; catalogue of §4: hardware = specification on the 43 cases, Sail different on the 16 expected ones. The first run only agreed with Sail on 41 seeds out of 800 in the variants with CSRs: the generator, widened by this work, drew `pmpcfg0` on 32 bits, hence with the `L` lock and the `NA4`/`NAPOT` modes, and wrote `menvcfg.FIOM`; `scripts/sail-diff.py` showed the last three divergences on the write to `menvcfg`. These choices allowed by the ISA (§4) are excluded from `GEN_SAIL`. Verified from a fresh clone (`~/risc-v-fresh14`, commit `476bf77`): seeds 1 to 50 of the five variants, 250 / 250 on Sail and 250 / 250 on the hardware; riscv-arch-test and catalogue as above.
