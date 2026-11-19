# T8: reading the Asm before `Asmexpand` (study)

[Français](t8-avant-asmexpand.md) · **English**

Written study, nothing is implemented or compiled. Estimates are not measured.

## Situation

CompCert's driver (`driver/Driver.ml`) applies `Compiler.transf_c_program` (the part extracted from Rocq, covered by CompCert's theorem) and then `Asmexpand.expand_program` (hand-written OCaml, 831 lines, outside the proof). The `-sdump` dumper writes the `Asm.program` **after** this second step. T8 therefore checks that the binary's bytes are the expansion (`T8Validate.expand`) of an `Asm` that CompCert's theorem does not cover: `Asmexpand` is in the trusted base (T7), and T8 simulates `Asm.exec_instr` on instructions CompCert has not proved, hence instructions its semantics blocks (`Pfence`, `Pcfi_adjust`) and volatile accesses already flattened into plain `lw`/`sw`.

## What the approach would remove

Reading the `Asm` at the output of `transf_c_program`, before `Asmexpand`:

- `Asmexpand` leaves the trusted base for these programs: its expansions (`Pallocframe`, `Pfreeframe`, `Pcsel`, `Pseqw`, `Psnew`, `Pbuiltin`) become obligations of `T8Validate.expand` checked against the binary instead of being believed; the gap “the dumped `Asm` is the output of the extracted, unverified `Asmexpand`” disappears.
- The simulation is about the `Asm` that CompCert proves: the `Pallocframe`/`Pfreeframe` steps are those of its semantics (blocks allocated and freed), not their three instructions.
- Volatile accesses and `fence` are `Pbuiltin`s with their event; they stop being blocked or flattened instructions. The output port (L5, option A kept) gains nothing: its address stays a `Vint` and `volatile_store_sem` requires a `Vptr`.
- Point 6 of [t9-abi.en.md](t9-abi.en.md) loses `Asmexpand`, and the stack point (frames) reduces to CompCert's semantics.

## What it would not remove

- `TargetPrinter.ml`, GNU `as` and `ld`: `expand` remains their hand-written specification, checked against the bytes.
- The dumper (OCaml, unverified) and the Python reading; the cross-check with the printed text keeps covering the printer.
- CompCert's `Parameter`s (`Archi.ptr64`, `high_half`/`low_half`, `external_functions_sem`) and, through them, every `Pbuiltin` that goes through `external_call` or `inline_assembly_sem`: the event exists but is not linked to the kernel's messages (points 1 and 2 of t9-abi.en.md).
- The unverified C front-end (`cparser`), outside T8.

## Estimated cost

- Dumper: write the pseudo-instructions (`Pallocframe`, `Pfreeframe`, `Pcsel`, `Pseqw`, `Psnew`, `Pbtbl`, `Pbuiltin`) and, for `Pbuiltin`, the external function and its `builtin_arg`/`builtin_res`: 1 to 2 days, plus the reading in `t8_asmread.py` and the cross-check (the printed text is post-expansion: the AST/text cross-check changes nature and goes through `expand`).
- The two programs: `Pallocframe` is already simulated (`sim_allocframe`); remaining are `Pfreeframe` (never executed) and the output port's `Pbuiltin` if the L5 decision changes: 2 to 3 days.
- General case: one simulation per builtin (`memcpy`, `annot`, `va_arg`, `vload`/`vstore`, `fence`…), each relative to the instance of `external_functions_sem`: of the order of one to two months, in proportion to the builtins the programs use.

## Obstacles

- `Asmexpand` changes the instruction count: addresses and labels are computed on the expansion; `layout`/`expand_code` already do so through `isize`, but `Pbuiltin` has a size that depends on the builtin and its arguments (aggregate copies, looped `memcpy`), hence a size specification per builtin.
- The CFI directives (`Pcfi_adjust`, `Pcfi_rel_offset`) are produced by `Asmexpand`: the printed text contains them, the earlier `Asm` does not; the text/AST cross-check must ignore them on the AST side.
- Once `Pbuiltin` is read, T8 depends on the semantics of CompCert's builtins (`Events.v`), not instantiated for these programs; without it the step is blocked like today's external calls.
- The dump point must be exactly the value of `transf_c_program`; the driver passes it to `expand_program` with no other transformation, but this is read in the driver's OCaml, not in a proof.

## Recommendation

Feasible in three to five days for the two programs if the output port stays out of scope (option A), for a real but bounded gain: `Asmexpand` leaves the trusted base, the `Parameter`s and the front-end stay. To be done after the memory simulations (`lw`, `lh`, `sb`…) and the M extension, which touch the same files (`T8Validate`, `T8Link`, `t8_asmread.py`); the general case is only justified if programs other than these two must be covered.
