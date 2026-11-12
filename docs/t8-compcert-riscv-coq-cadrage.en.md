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

Requirements on the instance of `external_functions_sem` (a CompCert `Parameter`, supplied at extraction only): memory is not modified by the three calls, and `sys_recv`'s result is `Vint n` with `n` the value the kernel deposits in `a1`. They appear as hypotheses of the statements (`Hw`, unchanged memory), not proved. The proof that the kernel satisfies `ecall_contract` is partly in `T8Kernel.v` (§ L2 below); out of scope: the correspondence between CompCert events and kernel messages.

`T8Run2.v`: `runx_ok` extends `run_ok` with the two forms of external step (no result; integer result in `a0`) with the premises of `exec_step_external` (external block, `extcall_arguments`, `external_call` with unchanged memory); `sim_runx` composes ordinary steps and external calls into a sequence of riscv-coq instruction segments, independent of the riscv-coq state, valid for every `ecall` behaviour allowed by `ecall_contract`. The axioms listed for `sim_runx` include CompCert's two `Parameter`s `external_functions_sem` and `inline_assembly_sem`: the statement is relative to their instance.

Not simulated: `Pfreeframe` (never executed: `main` does not return), the write to the output port (meaningless in CompCert). Memory accesses are in `T8Mem.v`; the relation does not cover values other than `Vint` and `Vptr`. The link of `ia` with MinimalMMIO/PrivPlatform is in the next section (L3).

### Concrete execution of the producer (`proofs/compcert-bridge/T8Prod.v`, lot L1 second half, branch `t8-concrete-run`)

`producer_run_sim` instantiates `sim_runx` on the execution of the producer's `main` from its entry to the return of the first `sys_send` (11 instructions of `code_main`, then the external step: 12 steps), with no assumption on the shape of the operands: `ops_ok` and `memops_ok` are proved on the actual values of the run (`h0` to `h10`). The states follow the forms of `Asm.exec_instr` (`producer_runx`, `step0` to `step10`).

- **Program and memory.** `prog` is built in the file: `main` = `code_main` of `T8Producer.v`, `msg` = 21 `Init_int8` (the bytes checked against the binary), `sys_send` and `sys_yield` external (`EF_external`); `ge = Genv.globalenv prog`. The initial memory is that of `Genv.init_mem prog`: its existence comes from `Genv.init_mem_exists` (`producer_init_mem`) and its properties from `Genv.init_mem_characterization(_2)`, not from computation (`vm_compute` is blocked by the accessibility proofs in `Mem.drop_perm`). Blocks are 1 (main), 2 (msg), 3 (`sys_send`), 4 (`sys_yield`), 5 (`main`'s frame).
- **Start state.** It is NOT `Asm.initial_state`, which sets `sp` and `ra` to `Vnullptr`: it is "`main` called by a caller", as at hardware start (`crt0.s`). `sp = Vptr bstk 0` (empty caller block, flat address `__stack_top = 0x6000`), `ra = Vptr bcrt 0` (flat address of `_halt`, `0x200c`), `pc = Vptr bmain 0` (`0x2018`). Flat placement (`symaddr`): `msg` at `0x20a0`, `sys_send` at `0x2070`, `sys_yield` at `0x2090`, `main`'s frame at `0x6000 - 16`.
- **Initial flat memory.** `s0`: the bytes of the binary image from `0x2000`, `ra` and `sp` at their values. `mrel0 : mrel addr m0 s0` is proved for all blocks and offsets: only `msg` is readable in `m0` (functions: permission `Nonempty`; other blocks: invalid), and its bytes are those of the image (`img_msg`, checked by computation, equivalent to `Producer_msg_data`).
- **Separation and linearity.** The valid pointers of every memory of the run lie in `{main 0, sys_send 0, sys_yield 0, msg 0..20, frame 0..15}` (invariant `Vinv`, preserved by `Mem.alloc` and `Mem.store`); `sep_of` derives `Hsep` (distinct flat addresses modulo 2^32); `lin` gives linearity of every block other than `main`.
- **Lemma extensions.** `sim_add_ptr` (`Paddw` pointer + integer, `Val.add (Vptr b o) (Vint n) = Vptr b (o + n)`) and `sim_sw_undef` (`Psw` of a `Vundef` register: `Undef` bytes are never read back as `Vint`) in `T8Mem.v`; `memops_ok` and `sim_instr_all` (`T8Step.v`) include them (two alternatives added; the other lemmas are unchanged).
- **Hypotheses of the theorem** (all stated, none hidden): `Archi.ptr64 = false`; `Hext : external_call ef_send ge [Vint 0; Vint 72] mD t Vundef mD` — the instance of `external_functions_sem` (a `Parameter`) leaves memory unchanged and returns `Vundef`; `stubv`, which requires the binary's bytes at the addresses of `sys_send`/`sys_yield` to decode to `li a7,1/0 ; ecall ; ret` (proved by computation, see below); the result holds for every `w` (the value the `ecall` deposits in `a1`) and, like `sim_runx`, for every behaviour allowed by `ecall_contract` (proved up to `Hsp` and `Hmem`, § L2).
- **Axioms** (`t8-validate.sh`): those of `sim_runx` — `Archi.ptr64`, `Asm.high_half`/`low_half`, `external_functions_sem`, `inline_assembly_sem` — and the library's classical ones; `srel0` has only `Archi.ptr64`.
- **What it is not**: `producer_run_sim2` goes on to the return of `sys_yield` (20 steps: the first loop turn, with `Pbeqw` not taken, `Pj_l`, a second `external_call` with unchanged memory and result `Vundef` as hypothesis); the execution stops there (not the next turn, nor the consumer and `sys_recv`); `prog` is written here, not read from the dumper (order of definitions, identifiers and `symaddr` chosen; agreement with `symtab` checked for the three symbols by `ops_ok`); the stack placement (`0x6000 - 16`) is not tied to the kernel's (`Hsp`, L2); `ecall_contract` is not proved here.

### Continuation of lot L1 (`T8Prod.v`, `T8Cons.v`)

- **`sys_*` routine bytes.** `stubv` and `stubr` are no longer posited predicates: they require that the binary's bytes at the external block's address, decoded by `decode RV32IM`, be `void_code k` (`li a7,k ; ecall ; ret`) or `recv_code` — proved by computation (`stub_send_ok`, `stub_yield_ok`, `stub_recv_ok`); what stays outside these files is the link between CompCert's external block and the address (placement `symaddr`, through `ops_ok` on `symtab`).
- **Producer loop turns (`producer_run_loop`).** A turn is an invariant: `Inv i` (`pc` at label 14, `x8 = i`); `tour`: from `Inv i` to `Inv (nxt i)` in 15 steps (`head`, `tail_n` or `tail_w` for the NUL byte, `yield_part`), with no other assumption on registers than `Inv`; `tours` by recursion on the number of turns (continuation); the theorem holds for every `k`: after start-up (6 steps) and `k` turns, `Inv (k mod 20)` and the riscv-coq run is related to CompCert's. Each external call has its own value `wf c` in `a1` (any function `wf`). Hypotheses: for each byte `i` of `msg` an `external_call` of `sys_send` leaving memory unchanged with result `Vundef`, and one of `sys_yield`.
- **Consumer (`consumer_run_sim`).** Same method (`T8Cons.v`, sp = `0x8000`, ra = `0x300c`, no data: no readable byte in `m0`); `sys_recv` returns `NO_MSG = 0xFFFFFFFF` (`runx_ok.XOR`, `nn = Int.mone`), `Pbeqw` is taken, `sys_yield` returns: 11 steps. **Bound**: the branch with a message ends on a `sw` to `0x1001200c` (a `Vint` address, meaningless in CompCert, excluded by decision L5); it is not executed here and is not a theorem. Hypotheses: `external_call` of `sys_recv` (result `Vint 0xFFFFFFFF`, memory unchanged) and of `sys_yield`.
- **Consumer turns (`consumer_run_loop`).** On the same path, a turn is an invariant (`pc` at label 9, no other register constrained): `ctour` (8 steps), `ctours` by recursion, theorem for every `k` (4-step start then `k` turns). Hypotheses: one `external_call` of `sys_recv` (result `Vint 0xFFFFFFFF`) and one of `sys_yield`, memory unchanged.
- **Not done**: the message branch; `ecall_contract`; the `external_functions_sem` instance; stack placement and `Hsp`.

### Concrete instance of `external_functions_sem` (`proofs/compcert-bridge/T8Sem.v`)

`Events.external_functions_sem` is a CompCert `Parameter` (never defined): T8Prod.v and T8Cons.v therefore took the hypothesis `external_call ef ge args m t res m'` as a variable. `sys_sem : string -> signature -> extcall_sem` defines it for the three names and `sys_sem_properties : forall name sg, extcall_properties (sys_sem name sg) sg` is **proved** (this is the condition of CompCert's axiom `external_functions_properties`, which makes the instantiation legitimate):

- `sys_send` (signature `[Xint; Xint] -> Xvoid`) and `sys_yield` (`[] -> Xvoid`): memory unchanged, result `Vundef`, **empty trace** (the effect of a send on the kernel is not modelled: the correspondence between CompCert events and kernel messages is not done);
- `sys_recv` (`[Xint] -> Xint`): memory unchanged, result given by the event `Event_syscall "sys_recv" [EVint a] res` (`eventval_match ge res Tint vres`), like CompCert's inputs — an "arbitrary" result without an event would make `ec_determ` false;
- any other (name, signature) pair: the empty relation (trivially satisfies the properties); a listed name with another signature has no execution.

The hypotheses of T8Prod/T8Cons become lemmas for this instance: under `Hinst : external_functions_sem = sys_sem`, `send_call`, `yield_call`, `recv_call`, then `producer_run_loop_sys` and `consumer_run_loop_sys` (same statements as `producer_run_loop` and `consumer_run_loop`, with no `external_call` hypothesis left to provide; the result of `sys_recv` is `Vint 0xFFFFFFFF`, given by the event).

**What this changes**: "relative to an arbitrary instance of `external_functions_sem`" becomes "relative to `sys_sem`, which satisfies `extcall_properties`". **What it does not change**: `external_functions_sem` stays a `Parameter` in CompCert's statements (the instantiation happens at extraction: `Hinst` is a hypothesis); the correspondence between events and kernel messages is not done; `ecall_contract` and the stack placement stay as before.

### Covered instruction forms (state of the widening)

Simulated against riscv-coq under `srel`/`mrel` (`T8Link.sim_instr`, `T8Step.sim_instr_all`), `Vint` operands unless noted: `mv`, `addi`, `add`, `sub`, `and`, `or`, `xor`, `andi`, `ori`, `xori`, `slt`, `sltu`, `slti`, `sltiu`, `slli`, `srli`, `srai`, `sll`, `srl`, `sra` (shift amount in [0, 32) required), `lui`, `lla`, `beq`, `bne`, `blt`, `bge`, `bltu`, `bgeu`, `j`, `call`, `lbu`, `sw` (integer, pointer, `Vundef`), `Pallocframe`, pointer + integer `add`.

Remaining, without simulation: `mul`, `mulh*`, `div*`, `rem*` (M extension, division corner cases), `lb`, `lh`, `lhu`, `lw`, `sb`, `sh` (block memory ↔ flat bytes relation), `jalr`, `Pfreeframe`. A function containing one of them does not enter the translation validation (`expand` returns `None`).

### Census on test programs

`tests/t8/gcd.c`, `bits.c`, `cmp.c` (integer-only C leaves, `ccomp -O1 -fno-fpu`) and `scripts/t8-forms-census.sh`: on these three programs the only uncovered forms are `lw` (reload of `ra` at each function exit, 9 occurrences) and `jr` (return, 9 occurrences). None of these programs therefore enters the translation validation yet. `lw` requires extending `T8Sim.ia` (word load) and hence `T8Real` (lot L3); not done.

### Restriction of `ia` to the riscv-coq interpretation (`proofs/compcert-bridge/T8Real.v`, lot L3, branch `t8-kernel-link`)

`Rm Dom s b` relates the reduced state `s` to a real machine `b` (`RiscvMachine`): registers 0..31 are those `MinimalMMIO.getReg` reads, `pc` and `npc` coincide, every byte of the map memory `getMem` is the one in `s`'s flat memory, and the domain `Dom` (addresses the computation may touch) is inside the domain of `getMem`. Proved, no axiom: `ia_restriction` (for `GetRegister`, `SetRegister`, `GetPC`, `SetPC`, `LoadByte`, `StoreWord`, if `Rm` and the guard `Grd` hold and `ia` satisfies `P`, `MinimalMMIO.interpret_action` satisfies the same postcondition on a related final state); `run_restriction` (every free-monad computation, hence every `execute i`, that succeeds in `ia` with its guards at each step succeeds in MinimalMMIO); `ia_restriction_priv`, `run_restriction_priv` (same statement for `PrivPlatform.interpret_priv`, the one `KHw` uses, with the PMP guard `pmp_gate = true` on the access, in the current mode and CSRs, which the reduced primitives do not change); `translate_is_return` (`translate` is `Return` in the repository's instance); `cycle_restriction` (one cycle: `execute i` then `endCycleNormal`, from `Rc` to `Rc`, where `Rc` is `Rm` on `start s`).

Measured gap between `ia` and riscv-coq, all carried by the guards (hypotheses on the trace, not consequences of `ia`):
- memory: `ia` answers for every address; riscv-coq fails, or reads MMIO, outside the domain of `getMem` (guard `Dom`); `ia` ignores the access source (guard: `Execute`); a store invalidates executable addresses in the real machine, which `Rm` does not describe (a fetch after a write is not covered);
- registers: `ia` reads and writes at any index, riscv-coq reads 0 and ignores the write outside `[0, 32)` (guard on the number);
- `translate`: neither a primitive nor an alignment check in the instance (a misaligned access goes through without a trap on both sides);
- PrivPlatform: the PMP is added; in U mode the guard `pmp_gate` is a real hypothesis on each access of `main`, not proved here; CSRs and mode are touched by none of the six primitives.

Also done: `run1_restriction` (the full `run1` cycle, instruction fetch included: word read at `pc` in memory, executable address, a leakage program reading only registers, proved for the ten forms: `leak_addi`…). Not done: the converse `T8Sim.step i s P` ⇒ `stepG Dom i s P`: done for `Addi`, `Add`, `Lui`, `Slli`, `Auipc`, `Lbu`, `Sw`, `Jal`, `Jalr`, `Beq` (`stepG_addi`…), i.e. every form of T8Step.v; MetricMinimalMMIO and the metric PrivPlatform separately (same actions plus the metrics update); accesses of other sizes.

### From the kernel round trip to `ecall_contract` (`proofs/compcert-bridge/T8Kernel.v`, lot L2)

Proved: `ecall_contract_from_roundtrip` (if `s` and `s'` are related to the machine at the `ecall` `b` and the machine at the resumption `b'`, and `RoundTrip` holds between them — registers 0..31 except `a1`, `a1 = w`, `pc + 4`, memory of the user region — then `ecall_contract` holds); `reduce_Rm` (every real machine has a related reduced state, so the final state T8Ext.v quantifies over exists); `ctxs_roundtrip` (on the context arrays: after the trap of `p` then that of another process, `p`'s block holds its saved registers except `a1` and its `pc` + 4; `Kernel.ctxs_trap` twice, `KChain8.nth_entry_*`); `roundtrip_regs` (the same on machines, from two consecutive `KChain9.NextW`, which `ksafeGW_img` establishes for the image; two processes); `ecall_contract_from_kernel` (the assembly). A gap in `ecall_contract` itself: it demands equality of every slot `0 <= x < MB`, including `32..MB-1` which the real machine does not fix; handled by the hypothesis `Rz` (those slots are zero, an invariant of `setr` and `storew`).

`ecall_contract_from_kernel` keeps two hypotheses (`Hsp`, `Hmem`) because `NextW` says nothing about `sp` and `HighSame` and `PhaseIso` are statements separate from `NextW`. They are discharged in `proofs/compcert-bridge/T8KernelSp.v`, without touching the kernel proofs: `KSafeGWS` (a copy of `ksafeGW_of_dom` with a richer postcondition: `NextW`, `SpResume`, `HighSame` for the same resumed state; `ksafeGWS_img`), `phaseS` (a complete phase with explicit witnesses, with `PhaseIso`), `ecall_exec_img` (in `runsTo XS`: phase of `p`, kernel cycle, phase of the other process, kernel cycle, up to the resumed state of `p`, whose machine `m2` has, relative to the machine `m` at the `ecall`, the `save_regs` registers except `a1`, the same `sp`, `pc + 4`, the same memory above `pr_lo P` outside the other process's stack), `ecall_contract_img` (`ecall_contract` between any reduced state related to `m` and any reduced state related to `m2`). Obstacle overcome: the existential `Good2L` of `good2L_iso_step` does not tie its witnesses to those of `NextW`; `phaseS` takes the witnesses as arguments. For `sp`, the resumed value is `ctxs[36 q + 2]` (read from memory by `dyn_ctx_load`, `ExitFinalA`), equal to that of `ctxs` before the trap (`nth_entry_other`, `ctxs_trap`) then to `sp` at the `ecall` (`nth_entry_2`). No axiom other than those of `ecall_contract` (`Archi.ptr64`, the library's classical axioms, `propositional_extensionality` from the kernel proofs).

Remaining, on the program and not on the kernel: `Hdom` (the region `URof P c1`, i.e. above `pr_lo P` and outside the other process's stack, is inside the real memory's domain) and `Hcov` (it covers every byte CompCert can read: `p`'s stack and data above `pr_lo P`, outside `OwnSt c1`, where `c1` is the other process's PMP configuration; that `c1` differs from `p`'s is not proved). More than two processes; the link between the value `w` of `a1` at the resumption and the message sent by the other process (T8Ext.v: `Hw` of `sim_ext_recv`); the alignment of the `ecall` `pc` is taken from `TrapSite`.

To reproduce: `scripts/t8-validate.sh <bedrock2>` with `KB` = the directory of kernel `.vo` built in the same `.vo` universe as `<bedrock2>` (`scripts/kernel-build.sh`); without `KB`, `T8Kernel.v` is not compiled and the script says so.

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
| a. Per-instruction simulation and composition | done: every form of the two programs (`sim_instr_all`), their composition over a sequence of steps (`sim_run`) and the three external calls against `ecall` (`sim_ext_void`, `sim_ext_recv`); remaining: integrate the external step into `run_ok`, instantiate on a concrete execution of `main` (CompCert initial states: genv, `.rodata` memory, `sp`), then move to the MinimalMMIO/PrivPlatform interpretation (done for the six primitives and the cycle, L3; remaining: instruction fetch) | 2–4 weeks |
| b. Memory | block ↔ flat-bytes relation for `main`'s `lbu`/`sw` accesses and the symbol graph (`msg` in `.rodata`, stack) | 3–5 weeks |
| c. External call and MMIO | done on the routine side (`T8Ext.v`); `ecall_contract` is proved for the image on the execution (`ecall_contract_img`, L2 above); remaining: `Hdom`, `Hcov`, more than two processes, relate CompCert events to kernel messages, and the output port (meaningless in CompCert: requires changing the source program or excluding it from the scope) | 4–8 weeks |
| d. Printer | done for these two programs (L4): dumped AST read instead of the text, text cross-checked; a proof about the dumper or verifying the assembler via the CompCertELF / APLAS 2023 route remains | more for a proof |

Estimates by the author of this step, not measured; the total is of the order of three to six months of research work.
