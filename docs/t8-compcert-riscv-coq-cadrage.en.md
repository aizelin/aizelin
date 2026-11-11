# T8 — from CompCert's Asm to riscv-coq: scoping and first step (2026-11-10)

[Français](t8-compcert-riscv-coq-cadrage.md) · **English**

T8 ([tcb.en.md](tcb.en.md)): the semantics of CompCert's RISC-V `Asm` is not related to the execution of the binary by riscv-coq, which the repository's theorem uses. This document says what separates the two, what the two user programs really use, what has been checked since 2026-11-10 (`scripts/t8-validate.sh`) and what remains. Sources read: CompCert's `riscV/Asm.v`, `Asmexpand.ml`, `TargetPrinter.ml`, `AsmToJSON.ml` (`~/compcert`, the command reports 3.17); riscv-coq's `Spec/Decode.v`. See also [t9-abi.en.md](t9-abi.en.md).

## 1. What the two programs use

Taken from the `.s` files produced by `ccomp -O1 -S -fno-fpu` (`sw/user/producer.c`, `consumer.c`), not assumed. One function each (`main`):

| `Asm` form | Printed text | Real instructions after `as`/`ld` | Producer | Consumer |
|---|---|---|---|---|
| `Pmv` | `mv` | `addi rd, rs, 0` | 1 | 1 |
| `Paddiw` | `addi` | `addi` | 5 | 4 |
| `Pslliw` | `slli` | `slli` | 0 | 1 |
| `Pluiw` | `lui` | `lui` | 0 | 1 |
| `Paddw` | `add` | `add` | 2 | 0 |
| `Plbu` (`Ofsimm`) | `lbu` | `lbu` | 2 | 0 |
| `Psw` (`Ofsimm`) | `sw` | `sw` | 3 | 3 |
| `Pbeqw` | `beq` | `beq`, displacement resolved by `as` | 1 | 1 |
| `Pj_l` | `j .Lnnn` | `jal x0, displacement` | 2 | 1 |
| `Pjal_s` | `call f@plt` | `jal ra, f` (the linker relaxes the `@plt`) | 2 | 2 |
| `Ploadsymbol` | `lla rd, msg` | `auipc rd, hi`; `addi rd, rd, lo` | 2 | 0 |
| `Plabel`, `Pcfi_adjust`, `Pcfi_rel_offset` | `.Lnnn:`, `.cfi_*` | none | yes | yes |

`Pallocframe` and `Pfreeframe` do not appear in the text: `Asmexpand.ml` has already replaced them (`mv x30, x2; addi x2, x2, -16; sw x30, 0(x2); sw x1, 4(x2)`…). There is no `Pbuiltin`, no indirect call, no floating-point instruction, no `Pcsel`, no 64-bit code. `sys.s` and `crt0.s` are hand-written and do not go through CompCert (their footprint is `KernelAbi`, T9).

## 2. What separates the two semantics

| Point | CompCert (`Asm.v`) | riscv-coq (`Execute`) |
|---|---|---|
| Memory | blocks and offsets (`Mem`), values `Vint`/`Vptr`/`Vundef` | flat bytes, 32-bit words |
| Registers | `regset : preg -> val`; `Vundef` for a pseudo-instruction's temporaries; `X31`, `X30` reserved | 32 word registers |
| Program counter | `PC` is a value (`Vptr` in a code block), `goto_label` looks up the label | a word; `jal` adds a displacement |
| Pseudo-instructions | executed as one step (`Ploadsymbol` writes `symbol_address`) | do not exist |
| External calls | `exec_step_external` through `Events.external_functions_sem` (a parameter, not instantiated here) | `ecall`: kernel trap |
| MMIO write | integer-to-pointer cast, event | write to an I/O address |
| Floating point | `Pfld`…, absent from the programs (`-fno-fpu`) | absent from the processor |
| `Pcfi_adjust` | not modelled (`Stuck`), exists only in the text | — |

A simulation lemma between the two therefore needs a state relation that places each CompCert block in flat memory (the linker's symbol graph), treats pseudo-instructions as sequences, and instantiates `external_functions_sem` for the `ecall`. That is the remaining work (§5–6).

## 3. State of the art (searched 2026-11-10)

- **CompCertELF** (Wang, Xu, Wilke, Shao, OOPSLA 2020): verified assembler and linker to ELF object files, **for x86**; not RISC-V.
- **Verified assemblers for CompCert**, a framework for the ELF format (APLAS 2023): applied to CompCert's x86 and RISC-V, improving CSLED for RISC. I have not read the code nor checked that it is published or merged into CompCert; it does not mention riscv-coq.
- **AbsInt post-linking validation**: `ccomp -sdump` exists ("save info for post-linking validation"), but in the upstream build `riscV/AsmToJSON.ml` is an empty function (23 lines, no JSON produced, checked). Since lot L4, `patches/compcert/0001-riscv-asmtojson.patch` (applied by `scripts/setup-compcert.sh`) fills it in, modelled on `arm/AsmToJSON.ml`: `ccomp -sdump` writes `<source>.json`, holding every `Asm.instruction` of the `Asm.program` after `Asmexpand` (constructor, registers, immediates, labels, symbols) and the global variables. Constructors outside the integer RV32IM subset are marked `Unsupported`.
- Study of CompCert's trusted computing base (arXiv 2201.10280): the GNU assembler and linker are outside the proof there; a general verified ELF linker remains unsolved.
- I found no work relating CompCert's `Asm` to riscv-coq.

## 4. First step done: translation validation `Asm` → binary

Route (b) of the scoping, chosen because it gives a complete statement about the two real binaries without the memory/event part.

Established (Rocq, `proofs/compcert-bridge/T8Validate.v`, generated files `T8Producer.v`, `T8Consumer.v`):

- for each program's `main`, the words of the linked binary, decoded by `decode RV32IM`, are **equal, instruction by instruction and immediates included**, to the expansion `expand` of the list of `Asm.instruction` that CompCert emitted (local labels and the symbols `msg`, `sys_send`, `sys_recv`, `sys_yield` resolved with the ELF symbol table; `lla` = `auipc`+`addi` with `hi + lo = target − pc`);
- the bytes of `msg` (`.rodata`) are those of the assembler's `.byte` lines;
- **full counter-test**: every single-bit alteration of every byte of `main`'s code (and of every byte of `msg`) is rejected (`flips_rejected_sound`; 8 × 88 + 8 × 21 cases for the producer, 8 × 56 for the consumer); in addition, four script-level mutations (one binary bit, one constant of the `.s`, one data byte, one consumer byte) make the Rocq compilation fail;
- axioms: `Print Assumptions` reports only `Archi.ptr64` (a CompCert `Parameter`, appearing in the statements as the hypothesis `Archi.ptr64 = false`).

Replay: `scripts/t8-validate.sh [bedrock2-root]` (builds the programs, generates, compiles, lists axioms, runs the counter-tests; about 30 s once bedrock2 and CompCert are built).

### Per-instruction simulation (`proofs/compcert-bridge/T8Sim.v`)

For nine of the eleven forms (all but `lbu` and `sw`): `Pmv`, `Paddiw`, `Paddw`, `Pluiw`, `Pslliw` (registers), then `Pj_l`, `Pbeqw` (taken and not taken), `Pjal_s` and `Ploadsymbol` (program counter: `lla` = two cycles, `auipc` then `addi`), one step of `Asm.exec_instr` on registers holding `Vint` values and the execution by riscv-coq of the instruction `expand` associates with them (`ExecuteI.execute`, the repository's monadic program, interpreted by `run` on a machine reduced to registers and pc) give related registers: the CompCert register holding `Vint n` corresponds to the word `ZToReg (Int.unsigned n)`. The `expand_*` lemmas show these are the instructions the validator expects. Axioms listed: `Archi.ptr64`, `Asm.high_half`/`low_half` (CompCert Parameters), the library's classical axioms (`functional_extensionality_dep`, `classic`).

CompCert's `PC` is a pointer `Vptr b o`; the relation `srel` ties it to riscv-coq's `pc` (cycle: `npc := pc + 4`, `setPC` writes `npc`, `pc := npc`) through an address function `addr` (block, instruction index → flat address) that the lemmas take as a parameter. Their hypotheses on `addr` (a size-1 instruction advances by 4, `Ploadsymbol` by 8, a label's address is the jump's, 4-byte alignment) are what `layout` in `T8Validate.v` computes; that link is proved in `T8Link.v` (below). The `expand_*` lemmas relate the simulated instructions to `expand`.

### Link with the code layout (`proofs/compcert-bridge/T8Link.v`)

`iaddr` gives the address of the instruction at index `i` of a function (4 bytes per real instruction of the expansion, 0 for `Plabel` and `Pcfi_*`). `layout_label` proves that the label addresses in `layout` are `iaddr` at the position `label_pos` returns (the one CompCert's `goto_label` uses); `expand_code_at` that every instruction of `expand_code` is expanded at address `iaddr`. `sim_instr` puts it together: for any instruction of a validated function (`layout` and `expand_code` succeed, 32-bit aligned addresses) whose form is among the nine and whose operands are `Vint`, the `Asm.exec_instr` step and riscv-coq's execution of its expansion (`steps`, one cycle per real instruction) give `srel`-related states. The generator proves for each program's `main` that these hypotheses hold (`*_link_hyps`). Remaining hypotheses of `sim_instr`, explicit in `ops_ok`: symbol blocks are placed as the ELF symbol table says (`addr bs 0 = a`, `addr bs z = a + z` for data) and `lla` offsets are below 2^31.

Findings on the real code, which bound what CompCert guarantees:
- **Stack frames.** `Asm.v` executes `Pallocframe`/`Pfreeframe` by allocating a memory block; the binary contains their expansion by `Asmexpand.ml` (`mv x30, x2; addi x2, x2, -16; sw x30, 0(x2)` plus `.cfi_adjust_cfa_offset`). `Pcfi_adjust` has no semantics in `exec_instr` (the case is "not modelled", hence stuck): CompCert's theorem is about the Asm before that expansion, which is in T7. Linking the binary to that guarantee requires simulating `Pallocframe` itself by these four instructions, with the stack block ↔ RAM range relation.
- **Write to the output port.** `consumer.c` writes through `*(volatile unsigned *) 0x1001200c`. In `Asm.v`, `exec_store` calls `Mem.storev` on a `Vint` address, which is `None`, hence stuck; on the source side, `volatile_store_sem` (`Events.v`) requires `Vptr b ofs`. CompCert thus gives this write no meaning: for that instruction CompCert's theorem says nothing, only the byte check (T8Validate) covers it.

### Memory accesses (`proofs/compcert-bridge/T8Mem.v`)

`Plbu` against `Lbu`, `Psw` against `Sw` (integer: `sim_sw`; pointer: `sim_sw_ptr`, the word's bytes are then pointer fragments that CompCert never reads back as integers) and `Pallocframe` against `mv x30,x2; addi x2,x2,-sz; sw x30,pos(x2)` (`sim_allocframe`) are proved, not yet folded into `sim_instr`. riscv-coq's flat byte memory is stored in the register function, at indices `MB + address`; the relation `mrel` says every byte CompCert can read (`Mem.load Mint8unsigned`) is the same in flat memory at address `addr b o`. For `sw`, the four bytes written are those of `encode_val Mint32` (little-endian, `Archi.big_endian = false`) and `mrel` is preserved for every other readable byte. Explicit hypotheses: `addr` is linear modulo 2^32 on the accessed block, two distinct valid pointers have distinct addresses modulo 2^32 (separation), the written word does not exceed 2^32. `Lbu`/`Sw` go through riscv-coq's `translate`, which is the identity in the default instance used here (no MMU or PMP in this reduced model).

`sim_allocframe` ties the block allocated by `Mem.alloc` to the RAM range just below the old `sp` (hypothesis `addr stk 0 = addr old_sp − sz` modulo 2^32, plus linearity and separation on the memory after allocation); `mrel` is preserved by the allocation (the new block's contents are never readable as bytes) and by the write of the old `sp`. This is the level CompCert's theorem covers (`Pallocframe`, before `Asmexpand.ml`'s expansion): the binary's four instructions are its image, checked here by the simulation and by `T8Validate` for the bytes.

### Unification and composition (`T8Step.v`, `T8Run.v`)

The generator folds the `.s` text's prologue `mv x30, x2; addi x2, x2, -N; .cfi_adjust_cfa_offset N; sw x30, ofs(x2)` into `Pallocframe N ofs` (any mismatch between `N` and the directive makes the reading fail); `expand` gives the three real instructions and `isize` 3. `sim_instr_all` unifies `sim_instr` with the memory cases: for any instruction of a validated function whose operands are in the fragment (`ops_ok` or `memops_ok`), CompCert's step and the execution of the expansion give related states, registers, program counter and memory. `sim_run` composes: for a CompCert execution `run_ok` (a sequence of steps each with operands in the fragment), if the start state is related to a riscv-coq state, there is a sequence of instructions (the concatenation of the expansions) that, executed cycle by cycle, reaches a state related to the arrival state. Hypotheses of `run_ok` to supply for a concrete execution: each step's operands (`Vint`/`Vptr` values, successful memory accesses) and the `addr` layout (linearity, separation, frame below the old `sp`).

### External call (`proofs/compcert-bridge/T8Ext.v`)

CompCert executes `call sys_send` by `exec_step_external`: registers undefined except `sp` and the callee-saved ones (`undef_caller_save_regs`), result in `loc_external_result`, `PC := RA`, memory and trace given by `external_call`. The binary goes through `li a7,k; ecall; ret` (plus `mv a0,a1` for `sys_recv`). `sim_ext_void` (send, yield) and `sim_ext_recv` (receive) prove: if the states are related at the call point, then **for every** `ecall` arrival state allowed by the contract `ecall_contract`, executing the routine reaches a state related to the arrival state of CompCert (`Vint`/`Vptr` registers preserved, `pc` = return address, result in `a0`, memory). The contract is the interface with the kernel (`Kernel.ctxs_trap`, `KernelAbi`, C4 isolation): on resumption only `a1` and the counter change, and the program's memory is preserved. It is consistent with the registers the routines write (`a0`, `a1`, `a7`, all destroyed by the call according to CompCert), which T9 already established on the code; here the consequence is stated in the same state relation as the other steps.

Requirements on the instance of `external_functions_sem` (a CompCert `Parameter`, supplied at extraction only): memory is not modified by the three calls, and `sys_recv`'s result is `Vint n` with `n` the value the kernel deposits in `a1`. They appear as hypotheses of the statements (`Hw`, unchanged memory), not proved. Out of scope: the proof that the kernel satisfies `ecall_contract` (in its own proofs, with their hypotheses), and the correspondence between CompCert events and kernel messages.

`T8Run2.v`: `runx_ok` extends `run_ok` with the two forms of external step (no result; integer result in `a0`) with the premises of `exec_step_external` (external block, `extcall_arguments`, `external_call` with unchanged memory); `sim_runx` composes ordinary steps and external calls into a sequence of riscv-coq instruction segments, independent of the riscv-coq state, valid for every `ecall` behaviour allowed by `ecall_contract`. The axioms listed for `sim_runx` include CompCert's two `Parameter`s `external_functions_sem` and `inline_assembly_sem`: the statement is relative to their instance.

Not simulated: `Pfreeframe` (never executed: `main` does not return), the write to the output port (meaningless in CompCert). Memory accesses are in `T8Mem.v`; the relation does not cover values other than `Vint` and `Vptr`. The interpretation `ia` is not the MinimalMMIO/PrivPlatform one used by `KHw`: their register and `pc` actions coincide by reading, with no lemma.

## 5. What this step does not give

- **T8 is not closed.** The link between `Asm.exec_instr` and `Execute` exists only for nine forms, with the address hypotheses derived from `layout`; `lbu`/`sw` are proved separately, without the stack frame: `Pallocframe`, `Vundef`, external calls, MMIO remain unrelated. The step only shows "the binary is the expected translation of CompCert's Asm"; the semantics of that Asm remains CompCert's.
- **`expand` is hand-written** (eleven forms): it is the specification of `as`/`ld` that the check confronts with the bytes, not a theorem about those tools. It is exact on these two binaries; a mistake of mine coinciding with an assembler mistake would pass.
- **AST read, printer cross-checked (lot L4).** `scripts/t8-asm-to-coq.py` reads the JSON of `ccomp -sdump` by default, no text at all; strict reading (constructor outside the whitelist, unexpected argument, any `Init_*` other than `Init_int8`: failure). The `.s` text is only a cross-check (`--s`): `t8-validate.sh` requires the text printed by `TargetPrinter.ml` to say the same as the AST (functions, instructions, symbols, bytes of `msg`), up to label renumbering (the printer renumbers through `transl_label`: `.L100` for AST label 14). Result on the two programs: no difference; the expected differences in form are labels, the `@plt` suffix on calls and `lla` for `Ploadsymbol`, which the script normalises. Still unchecked: the `AsmToJSON.ml` dumper itself (Aizelin patch, unverified; a dumper and reader failing the same way would pass, but the dumper shares no code with the printer), the assembler and linker (`expand`, see above), the agreement between the dumped `Asm.program` and the one CompCert proves things about (it is the output of the extracted, unverified `Asmexpand.expand_program`), and what the JSON does not carry (alignments, `.globl`, sections).
- Only `main` is validated; `_start`/`_halt` (`crt0.s`) and the three calls (`sys.s`) are pinned by `KernelAbi`, not by this check.
- Each new program or instruction form requires extending `expand` (the check fails on an unknown form rather than ignoring it).
- Rocq 9.2 with CompCert 3.17 (the tag pinned by `setup-compcert.sh` is v3.18).

## 6. Remaining work and estimated cost

| Step | Content | Estimate |
|---|---|---|
| a. Per-instruction simulation and composition | done: every form of the two programs (`sim_instr_all`), their composition over a sequence of steps (`sim_run`) and the three external calls against `ecall` (`sim_ext_void`, `sim_ext_recv`); remaining: integrate the external step into `run_ok`, instantiate on a concrete execution of `main` (CompCert initial states: genv, `.rodata` memory, `sp`), then move to the MinimalMMIO/PrivPlatform interpretation | 2–4 weeks |
| b. Memory | block ↔ flat-bytes relation for `main`'s `lbu`/`sw` accesses and the symbol graph (`msg` in `.rodata`, stack) | 3–5 weeks |
| c. External call and MMIO | done on the routine side (`T8Ext.v`); remaining: prove `ecall_contract` from the kernel theorems (`KernelUSys`, `ctxs_trap`, C4), relate CompCert events to kernel messages, and the output port (meaningless in CompCert: requires changing the source program or excluding it from the scope) | 4–8 weeks |
| d. Printer | done for these two programs (L4): dumped AST read instead of the text, text cross-checked; a proof about the dumper or verifying the assembler via the CompCertELF / APLAS 2023 route remains | more for a proof |

Estimates by the author of this step, not measured; the total is of the order of three to six months of research work.
