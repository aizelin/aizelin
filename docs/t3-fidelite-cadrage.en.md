# T3: fidelity of the generated Verilog to the Kami module — scoping

[Français](t3-fidelite-cadrage.md) · **English**

Scoping of 2026-11-03, before any work: what "fidelity to `p4mm`" means, what is missing, a method, its cost and its
limits. It complements the `bsc` scheduler work, done in parallel on branch `t3-sched`.

**Status (2026-11-04)**: steps 1 and 2 are done (the 24 rules compared, §5); step 3 (Coq proof of the evaluator) is not done and its obstacle is described in §5.6.

## 1. The chain and its unproven links

The processor Verilog (`mkTop.v`) is produced as follows (`scripts/regen-verilog.sh`):

1. `p4st`, Kami's four-stage processor instantiated for RV32 in `Kami/Ext/Extraction.v`, is a Coq term of type
   `Modules`, with Kami's semantics (`Semantics.v`); the theorems are about a neighbouring instantiation,
   bedrock2's `KamiProc.p4mm` (`p4st` composed with memory, §3), linked to the specification by
   `KamiProc.proc_correct`, T-priv and T14.
2. `getModuleS` (`Synthesize.v`, 116 lines) puts it in a form with numbered variables: **no theorem**.
3. `ModulesSToBModules` (`Ext/BSyntax.v`) translates it into a Bluespec subset: **no theorem**.
4. Extraction to OCaml (`Target.ml`, 62,817 lines), then the `PP.ml` printer (1,073 lines, patched by
   `patches/kami/0002` and `0004`) writes `Proc.bsv`: **unproven**.
5. `bsc` compiles `Proc.bsv` with `Top.bsv`, `FRAM.bsv`, `MulDiv.bsv` (patched), `RegFileZero.bsv`, `SimpleBRAM.bsv`:
   it flattens the submodules, schedules the rules (several per cycle) and writes `mkTop.v`: **unproven**.

The properties in `verif/formal/` (T3 mitigated stage by stage, [t3-m-formel.en.md](t3-m-formel.en.md)) compare
`mkTop.v` with the ISA, with the privileged specification in Coq and, for a few stages, with Kami rules copied by hand
into the properties: they do not say that `mkTop.v` does what the processor of `p4mm` does. The `t3-sched` work
proves that one cycle of `mkTop.v` equals executing, one at a time, the rules it fires, in `bsc`'s order, each under
its guard. What remains is to prove that **each rule of `mkTop.v` is the rule of the same name of the processor of
`p4mm`**: same guard, same register updates, same external method calls with the same arguments. Together the two
results make `mkTop.v` a refinement of that processor at the level of rules, cycle by cycle.

## 2. Proposed method: one reference per rule, computed from the Kami term itself

The idea is to build the reference without going through any of links 2 to 5.

- **Flatten with Kami's proven tool**: `inlineF` (`Inline.v`) yields a flat module whose rules only call external
  methods; `InlineFacts.inlineF_refines` proves it refines the original. We therefore start from the processor part
  of `KamiProc.p4mm` flattened by `inlineF` (the T14 proofs already compute this term), without `getModuleS` or
  `BSyntax` (§3 for the gap with the `Extraction.v` term).
- **Symbolic evaluator in Coq**: a function that, for a flat rule, computes symbolic expressions (bit trees over the
  input registers and the external methods' responses) for the guard, each written register and each external call
  argument. Kami being PHOAS, the variable type is instantiated with these trees. A Coq theorem states that
  evaluating these trees concretely gives exactly what `SemAction` allows for that rule (same writes, same calls).
  This is the only new piece to prove.
- **Printing to SystemVerilog**: the trees become combinational SystemVerilog expressions. This translator is tiny
  (Kami bit operators to Verilog ones), reviewed, and checked with mutants. It stays in the trusted base, with
  SymbiYosys.
- **Comparison**: for each rule, a combinational miter of depth 1 between the reference and `mkTop.v` forced to fire
  only that rule (the `t3-sched` harness: registers as ports, `WILL_FIRE` decisions cut). The register name mapping
  (Kami `pc` ↔ Verilog `proc_m…_pc`) is a hand-written table, checked syntactically (each register of one side has a
  unique image on the other).

Outcome: each rule of `mkTop.v` equals the rule of the same name of the flattened processor of `p4mm`, hence of
`p4mm`, for every state. Links 2 to 5 (`getModuleS`, `BSyntax`, extraction, `PP.ml`, `bsc` apart from scheduling)
no longer need to be trusted for what each rule does.

## 3. Limits

- Still in the trusted base: the tree-to-SystemVerilog translator, the name table, SymbiYosys and Yosys (reading
  `mkTop.v`).
- The extracted term (`Extraction.v`) and the proven term (bedrock2's `KamiProc.p4mm`) are not written the same way:
  `p4mm` composes `p4st` with the memory module `mm` (`memInit`) and the MMIO interface, initialises `pc` and the
  register file to 0 explicitly (`procInit`) where `Extraction.v` writes `Default`, and justifies the instruction
  address width by `width_inst_valid` instead of a section hypothesis. The reference is therefore computed from the
  processor part of `KamiProc.p4mm`, the term the theorems name, not from `Extraction.v`: the gap between the two
  terms is then covered by the comparison itself. The `mm` module corresponds to the memory side of `system.v`,
  already verified separately (T6).
- The library modules written directly in Bluespec (`FRAM.bsv`, `RegFileZero.bsv`, `SimpleBRAM.bsv`, `MulDiv.bsv`,
  `Top.bsv`) do not come from Kami: their conformance to the corresponding Kami modules (register file, memory) is
  proven separately, as `MulDiv.bsv` already was (`formal-m.sh`).
- Real time and the clock stay out of reach; fidelity is at the level of rules and cycles.
- Registers and calls that exist only on the Verilog side (`WILL_FIRE` wires, `bsc` reset registers) must be
  neutral; this has to be checked.

## 4. Cost and risks

| Step | Content | Estimate |
|---|---|---|
| 1 | Symbolic evaluator and translator, unproven; reference for two simple rules (`modifyPc`, `wrongEpoch`) compared with `mkTop.v` | 1 day |
| 2 | All 24 rules, split per register if the solver does not conclude (`execNm`, `wbNm` are the largest) | 1 to 2 days |
| 3 | Coq proof of the evaluator against `SemAction` (expressions, structs, vectors, `IfElse`, calls) | 2 to 3 days |
| 4 | Bilingual docs, `docs/tcb.md`, fresh-clone verification, merge | half a day |

Total: **4 to 6 days**. Risks: computing the flattened module in Coq can be heavy (the T14 proofs already do it,
with `kinline_compute`); the large rules (division, traps) may require per-register splitting or `abc`; a difference
in form between Kami's bit operators (`ConstExtract`, `Trunc`) and Verilog's may require normalisation lemmas in the
step 3 proof. Step 1 is enough to measure these risks: it will be done before any commitment to the rest.

## 5. Results (2026-11-03 / 2026-11-04)

**Each of the 24 rules of the `p4mm` processor has its `mkTop.v` rule compared with the reference computed from Kami:
24 out of 24 accepted by SymbiYosys, with one refuted counter-test for each family of rules. The Coq proof of the
evaluator against `SemAction` (step 3) is not done (§5.6).**

### 5.1 Implementation

| Piece | Role |
|---|---|
| `proofs/fid/FidSym.v` | symbolic terms `SExp`, embedding `joinE` of Kami expressions, rule evaluator `symA` (guard, conditional writes and calls, native registers) |
| `proofs/fid/FidPrint.v` | SystemVerilog printing (one wire per node, writes merged per register, `Mul`/`Div`/`Rem` cut) |
| `proofs/fid/FidRun.v`, `FidExtract.v`, `fid_main.ml` | Kami term, flattening by `inlineF`, OCaml extraction of the computation (the 24 references in 85 s, 89,224 lines) |
| `proofs/fid/FidOps.v`, `FidOpsRun.v`, `scripts/fid-ops.sh` | check of the printing of each operator against `evalExpr` (§5.5) |
| `scripts/formal-fid.py` | miter of one rule: Kami register ↔ `mkTop` register table, assertions |
| `scripts/fid-gen.sh`, `fid-ns.sh`, `fid-miter.sh`, `fid-all.sh`, `fid-mut.sh` | generation of the references, `mkTop_ns.v`, one miter, the 24 miters (≈ 25 min), the counter-tests |

`mkTop_ns.v` (next-state function of `mkTop.v`, registers as inputs, only one rule allowed to fire) comes from
`scripts/formal-sched.py` of the scheduler work (`t3-sched`), which proves that a `mkTop.v` cycle is equivalent to
executing the rules one by one in `bsc`'s order. The two results together: `mkTop.v` refines the `p4mm` processor, cycle
by cycle, at the level of rules.

### 5.2 The reference term is the processor part of `KamiProc.p4mm`

`ProcMemCorrect.p4st` applied to the exact arguments of `KamiProc.p4mm` (`rv32Fetch` with `width_inst_valid`,
`getBTBIndex`, `getBTBTag`, `procInit`, instruction memory of 2^10 words): 24 rules, `inlineF` accepts
(`snd = true`). The references it gives are **identical file by file** to those of the `Extraction.v` term that the
Bluespec printer receives (`diff -r`, 89,224 lines): the gap between the extracted term and the proven term (§3) is
nil for the rules. The `processLd`/`processSt` rules of `mm` (the memory side of `system.v`, T6) are not compared here.

### 5.3 What "equal" means, rule by rule

For each rule, arbitrary state (`anyconst`), depth 1: (G) Kami's guard equals `bsc`'s decision when this rule alone
is a candidate; (W) under the guard, each Kami register has, after the rule, the value of its slice in `mkTop`; the
external calls (`enq_rqFromProc`, `deq_rsToProc`) enqueue or dequeue the same data in the `rqs`/`rss` queues of
`Top.bsv`. Twenty-one rules are equal without reservation (`modifyPc`, `wrongEpoch`, `decodeLd`, `decodeSt`,
`decodeNm`, `execBypass`, `execNm`, `reqLd`, `reqSt`, `reqLdF`, `reqStF`, `repLd`, `repLdZ`, `repSt`, `wbNm`, `wbNmZ`,
`pgmInitRq`, `pgmInitRqEnd`, `instFetchRq`, `instFetchRs`, `instFetchRsIgnore`); the other two, `pgmInitRs` and
`pgmInitRsEnd`, are equal up to one extra guard (§5.4), and `irqSample` is a refinement (§5.4). Miter conventions:

- Kami's one-element queues (`full.X`/`elt.X`) correspond to `bsc`'s `pff_rv` registers: the element is compared only
  if the queue is full after the rule; the environment calls a method of the `rqs`/`rss` queues only when it is ready;
- `mtip` is compared only for `irqSample` (it is written every cycle by `setMtip`);
- the `Mul`/`Div`/`Rem` operators are cut in both models (same operands compared; their value is that of
  `formal-m.sh`);
- **program memory** (`pgmInitRs`, `pgmInitRsEnd`, `instFetch*`): the native register `readVal.pgm`
  (`option (Bit 32)`) is read in two cases, `Some` under the validity variable (`proc_m1_readRq`, payload = data
  register of `mkBramInst`) and `None` under its negation; Kami's `bram.pgm` array (1,024 words) is `mkTop`'s `RegFile`
  bank, outside `mkTop_ns`: combinational read at the requested address (assumption), write compared word by word
  through an arbitrary index (never by copying the array). `RegFile.v` is proven separately: a word memory (`scripts/formal-regfile.sh`, §5.7).

### 5.4 Two gaps from Verilog to Kami, found and bounded

1. **`pgmInitRs`, `pgmInitRsEnd`: the Verilog is more restrictive than Kami.** Kami's Bluespec printer (`PP.ml`,
   `ppBram`) guards the BRAM's `putRq` method with `when (!readRq, noAction)` for a write as well as for a read,
   whereas `PrimBram.v` requires `readVal = None` only for a read. `mkTop`'s guard is therefore Kami's **and**
   `!proc_m1_readRq` (this is what the miter asserts for these two rules; without it, it finds the counter-example
   `readRq = 1`, `pinit = 0`). Refinement, not equality: every execution of `mkTop` is an execution of Kami. The
   difference is exercised in no reachable state: `readRq` is only set in `instFetchRq`, which requires `pinit`,
   whereas these two rules require `!pinit`.
2. **`irqSample`** has no `WILL_FIRE` signal (absent from `mkTop.order`): `bsc` reduced it to the unconditional write
   `mtip <= EN_setMtip && setMtip_v`. Kami reads a nondeterministic value and writes it into `mtip`; `mkTop` writes the
   one the environment presents to `setMtip` (the CLINT of `system.v`, the oracle of `docs/tcb.md`). The miter leaves
   `EN_setMtip` and `setMtip_v` free, ties Kami's read to `EN_setMtip && setMtip_v`, and asserts that `mtip` receives
   this value with no other register modified: a refinement of Kami's rule.

### 5.5 Counter-tests and check of the printing

`scripts/fid-mut.sh` falsifies the reference of one rule of each family (`sbFlags` update, `mtip` value, program
memory word read into `f2d`, `readVal` validity, `pinitRsOfs` step, word written into the program memory, `pinitRqOfs`
step): all seven mutants are refuted, each on the expected assertion (`a_sbFlags`, `a_mtip`, `a_elt_f2d`,
`a_readVal_v`, `a_pinitRsOfs`, `a_bram_wv`, `a_pinitRqOfs`).

The risk the miter cannot see is a printing error shared by `PP.ml` and `pw`. `scripts/fid-ops.sh` covers it: for each
Kami operator (booleans, `Inv`, `Neg`, extractions, extensions, `Add`, `Sub`, bitwise, shifts including amounts above
the width, `Sra`, `Concat`, `Lt`, `Slt`, `ITE`, `Eq`, read and update of vectors, structs and arrays), terms with
constant leaves are printed by `pw` and compared by Yosys with the value of Kami's `evalExpr` (54 assertions, all
proved). The five extensions, whose Kami definitions rest on opaque proofs that `vm_compute` cannot go through, and
vector equality are compared with a value read from their definition. One counter-test (`Sra` printed as a logical
shift) is refuted. Not covered: `Mul`/`Div`/`Rem` (cut) and out-of-range array indices.

### 5.6 What is not done: the proof of the evaluator (step 3)

The symbolic evaluator `symA` and the embedding `joinE` are **not** proven to conform to `SemAction`. The scoping (§2)
counted on an induction on the rule; it stumbles on the **parametricity** of Kami's PHOAS: a rule is a term
`forall ty, ActionT ty Void`, `symA` evaluates it at `ty := SExp` and `SemAction` at `ty := type`, and nothing in Coq
relates the two instantiations (`ActionEquiv` of `Wf.v` only relates the shapes of the actions, never the values of
their expressions). The ways forward are: (a) a logical relation `ActionRel R` proved term by term by a tactic, as
`kequiv` does for `ModPhoasWf`, on the normal forms of the 24 rules, then a general theorem by cases (guard, writes,
calls, `IfElse` through map union); (b) a parametricity axiom, refused here. Neither is done. The native registers
(`readVal.pgm`), whose type cannot be inspected, need separate handling in addition: `symA`'s `Some`/`None` choice goes
through three `Obj.magic` accessors at extraction (`FidSym.v`).

What therefore remains in the trusted base for T3, besides what was already listed (SymbiYosys, Yosys, the name
table): the evaluator `symA`/`joinE` and the printer `pw`, checked together by their agreement with `bsc`'s Verilog (a
misreading of Kami shared by `PP.ml` and `FidSym.v` would get through) and, for printing, by `fid-ops.sh`;
`formal-sched.py`; the model of the BRAM (`RegFile`, proven a word memory up to the data width, §5.7) and of the queues (`FIFO2`, proven in-order, T6).

### 5.7 The `RegFile` bank is a word memory (2026-11-04)

`scripts/formal-regfile.sh` (properties `verif/formal/regfile_props.v`, inserted into the `bsc` library module, frozen
copy `verif/formal/gen/RegFile.v`): for any address J, a read at J returns the last word written at J on all five ports,
whatever is written elsewhere; temporal induction by Yosys's SAT. Proven for the deployed address (10 bits, 1,024
words) with 1-bit words, and for 16 words of 8 bits; a write ignoring address bit 0 is refuted in both. **Caveat**:
32-bit words do not conclude (SAT beyond 100 s, no clear cause — 24 bits conclude, 16 do not; `yices` and `abc pdr`
did not conclude either). The step to 32 bits rests on reading the source: `arr[ADDR_IN] <= D_IN` and
`D_OUT = arr[ADDR]` copy whole words, the data bits are independent. Not in CI.

### 5.8 Proof of the evaluator: what is established (2026-11-04)

`proofs/fid/FidSound.v` (built by `scripts/fid-gen.sh`, no `Admitted`, only axiom `functional_extensionality_dep`, already
in the project's list) lays out route (a) of §5.6: `den` gives the value of a symbolic term; `ER` relates a Kami
expression instantiated at `SE` with the same one instantiated at `type`; **`joinE_sound`** proves that the embedding
`joinE` of related expressions has as value their evaluation by `evalExpr` (boolean and binary operators, `ITE`, `Eq`,
index, field and array reads, vector, struct and array constructors, updates, syntactic and native variables; the
constructors go through mutual relations `VR`, `AVR`, `SR` and a combined induction scheme, structs through
`functional_extensionality_dep`); `AR` relates two actions of the
same shape (call, `Let_`, nondeterministic read, register read and write, `IfElse`, `Assert_`, `Return`); `Shift` and its
lemmas describe the accumulation of effects. **Not proven**: the existence theorem for a
`SemAction` with its write and call maps (disjointness of writes across `IfElse`), the native-register case, and the
proof of `AR` for each of the 24 rules. The shifting of the accumulator by `symA` is proven (`symA_shift`: `ShiftFn`, `ShiftFn_pre`, `ShiftFn_bind`, all action
constructors, native registers included; it also relies on the three parameters `natSome`, `natIsSome`, `natPayload` of
`FidSym.v`, realized at extraction). The effects "enabled" under a valuation (`enW`, `enC`, `enN`) and the lemma `symA_off` (a path whose condition is false adds no enabled effect and leaves the guard unchanged) are proven, together with **`ar_exists`**, the existence theorem: for two actions related by `AR` (no native register), under a valuation `rho` giving registers their pre-state values, if the path is active, the guard true and the enabled writes and calls free of duplicate registers or methods, a `SemAction` of the concrete action exists whose return value is that of the symbolic term, whose writes are exactly the enabled writes and whose calls carry exactly the enabled methods (`M.add`, `M.union` maps, disjointness by `combine`). `proofs/fid/FidAR.v` proves `AR` (for every valuation) for 17 of the 24 rules of the flattened processor (19 with `proofs/fid/FidARwb.v`), by computing each rule's shape (`vm_compute`) and a tactic walking its constructors (325 s, 2.4 GB): `irqSample`, `execBypass`, `pgmInitRq`, `pgmInitRqEnd`, `wrongEpoch`, `decodeLd`, `decodeSt`, `decodeNm`, `modifyPc`, `execNm`, `reqLd`, `reqSt`, `repSt`, `repLdZ`, `repLd`, `reqStF`, `reqLdF`. The two large retirements `wbNmZ` and `wbNm` are proven separately in `proofs/fid/FidARwb.v`, kept out of `scripts/fid-gen.sh` because they are very heavy (4,787 s, 8 GB in total). Left: call arguments and return values in the existence statement, the converse direction (`ar_conv` of `proofs/fid/FidConv.v`, proven on 2026-11-05 without `Admitted`, covers actions without `ReadNondet` — among the 17 rules whose `AR` is proven without the retirements, only `irqSample` (the timer oracle sample) uses it: for every `SemAction` of an action related by `AR` and every valuation `rho` agreeing with the return values of the trace's calls (`Hc`), the guard is true, the enabled writes and calls are duplicate-free and equal to those of the trace, and the return value is that of the symbolic term; axioms beyond those of `ar_exists`: `eq_rect_eq`); such a `rho` exists: `proofs/fid/FidKind.v` proves decidable equality of Kami's `Kind` (`kdec`, written here; correction of 2026-11-05: Kami already provides `decKind` in `Syntax.v`, which could have been used, and the earlier mention "absent from the library" was wrong) and `proofs/fid/FidRho.v` builds the valuation of a trace (`rho_of`, reading names `r_<register>` in the old state and `c<n>_<method>` in the trace's calls) and proves `rho_exists` then the gluing `ar_conv_run`: for every trace of an action related by `AR` (for every valuation) and without `ReadNondet`, the trace's valuation yields the effects of the symbolic evaluator; no classical axiom (`eq_rect_eq` only, beyond those of `ar_exists`) [Plan for the converse direction (2026-11-05): `AR rho` relates the continuations of a call or nondeterministic read only for `v2 = den rho v1`, hence for a fixed valuation; the theorem is stated as `forall rho, P rho -> AR rho a1 a2` where `P` accumulates the assignments made so far (`rho (c<n>_<method>) = returned value`, `rho (nd<n>) = value read`), and concludes `exists rho, P rho /\ ...`; `rho` is built from a list of substitutions (default value elsewhere), names being pairwise distinct thanks to the counter `cnt`. Only the `irqSample` rule (the timer oracle sample) uses `ReadNondet` among the rules tested: the theorem is restricted to actions without nondeterministic reads, whose value is not recorded in the trace of a `SemAction`. `proofs/fid/FidGlue.v` derives the gluing `rule_conv` for a given rule from it (`AR` and `NoND` yield the symbolic effects of any trace), with `NoND` proven for every rule whose `AR` is proven except `irqSample` (16 rules by `FidGlue.v`, plus `wbNm` and `wbNmZ` by `FidGlueWb.v`, a light computation: the rules' shapes are already computed in `FidAR.v`; `rule_conv` therefore also applies to these two retirements with `ar_wbNm`/`ar_wbNmZ` of `FidARwb.v`); `irqSample` is handled by `proofs/fid/FidIrq.v` (`conv_irq`, a direct theorem: the value read is the one the trace writes into `mtip`, the valuation sets `nd0` to it; same axioms).], the native constructors of `AR` (five rules read or write a native `readVal.*` register: `instFetchRsIgnore`, `instFetchRq`, `instFetchRs`, `pgmInitRs`, `pgmInitRsEnd`); attempt of 2026-11-05: extending `AR` with an abstract native-value relation `Rn` is not enough, since these rules do a `match x with Some _ | None` on the native value inside the term itself (constant `Const (match x …)`): the option structure of the native value must be fixed in the relation and in `symA`, not left abstract, the gluing of these three theorems for a given rule. Even completed, that theorem does not close T3: the printer from `SExp` to SystemVerilog (`FidPrint.v`) stays unproven, checked operator by operator and rule by rule by Yosys. The T3 gap stays mitigated.

### 5.9 Native registers: decision (2026-11-05)

The five rules with a native register (`instFetchRsIgnore`, `instFetchRq`, `instFetchRs`, `pgmInitRs`, `pgmInitRsEnd`) handle a value of type `option (SExp (Bit 32))` on one side and `option (word 32)` on the other (the native kind depends on the instantiation), and the rule does a `match` on that value. Three ways: (A) axioms on `natSome`, `natIsSome`, `natPayload`; (B) rework `symA` (and the OCaml extraction) to fix the `option` structure; (C) an additive layer.

**Choice: (C), with no axiom and no change to `symA`, `AR` or the existing proofs.** A relation `ARN` with two distinct native kinds (`option (SExp (Bit 32))` against `option (word 32)`, `Some e` related to `Some w` when `den rho e = w`, `None` to `None`) is added, with its native read and write constructors, and the existence and converse theorems for these five rules, **conditional** on three section hypotheses describing the behaviour of the parameters `natSome`, `natIsSome`, `natPayload` on that kind alone (`natSome (option (SExp (Bit 32))) None e = Some e`, etc.), true by the OCaml realization (`fid_native.ml`). Reasons: (A) widens the trusted base with axioms we forbid ourselves; (B) changes `symA` and invalidates `symA_shift`, `symA_off`, `ar_exists`, `ar_conv` and the 19 `AR` proofs (over 80 minutes of recompilation for `FidARwb.v` alone); (C) touches nothing already proven and makes explicit what stays a hypothesis. What (C) does not close: the three section hypotheses remain a contract with the extraction; they will appear in `docs/tcb.md` if the layer is completed. Estimated work: several hours (the two-branch read case `rvv`/`rvd` in existence and converse); nothing over 3 GB of memory (the rules' shapes are already computed). The printer `FidPrint.v` comes next.

**Step 1 done (2026-11-05)**: `proofs/fid/FidARN.v` defines `ARN` (the `AR` relation plus native read, write of `None` and of `Some x`, native values related by `RnO`) and proves `ARN` for the five native rules (`instFetchRsIgnore`, `instFetchRq`, `instFetchRs`, `pgmInitRs`, `pgmInitRsEnd`), for every valuation, with `functional_extensionality_dep` as the only axiom and no section hypothesis on `natSome`/`natIsSome`/`natPayload` (those only serve the existence and converse theorems, step 2). Width conversions (`width_inst_valid`) are settled by uniqueness of equality proofs on `nat` (`Peano_dec.UIP_nat`). The relation is thus established for all 24 rules of the flattened processor: `AR` for 19, `ARN` for 5. Step 2 remains: existence and converse for the native ones, conditional on the three section hypotheses.

**Step 2, converse direction done (2026-11-05)**: `proofs/fid/FidConvN.v` proves `ar_convN`, the converse for `ARN` (native registers included, without `ReadNondet`): for every trace of an action related by `ARN`, the agreeing valuation yields the guard, the return value, the calls and the writes (syntactic or native, described by membership: the trace contains exactly the enabled entries). `proofs/fid/FidGlueN.v` builds the valuation (`rho_ofN`, reading `rvv_<r>` and `rvd_<r>` from a function `xs` of the native values) and derives `rule_convN` for the five native rules (with `NoND` proven for each). Hypotheses, a **contract with the extraction** (`fid_native.ml`), not axioms: `natSome (option (SExp (Bit 32))) None e = Some e`, `natIsSome … (Some e) = true`, `natIsSome … None = false`, `natPayload … (Some e) d = e`; plus `WFN` (the native registers of the pre-state have the value `xs r`). They appear in `docs/tcb.md`. **Existence is done too**: `proofs/fid/FidExN.v` proves `ar_existsN` (extension of `ar_exists` to native registers: if the path is active, the guard true and the write and call keys duplicate-free, a trace exists whose writes, syntactic or native, and calls are exactly the enabled effects), and `rule_existsN` (`FidGlueN.v`) instantiates it for the native rules, under the same four equations (contract with the extraction) and a `HoldN` hypothesis on the pre-state of the native registers (declared in `ndecl`, added to `ARN`). Same axioms as `ar_exists`. Both directions of the conformance are thus proven for the 24 rules of the flattened processor (without `ReadNondet`, except `irqSample` by `conv_irq`); the printer `FidPrint.v` remains.

### 5.10 The printer `FidPrint.v`: what is provable (2026-11-05)

The printer turns a symbolic term `SExp` into SystemVerilog text (one wire `tN` per node). Proving it against the semantics of SystemVerilog is impossible in this project: there is no SystemVerilog model in Rocq, and writing a faithful one (widths, extensions, precedence, signedness) would amount to assuming it. What is provable is an intermediate step, which shrinks the trusted base without closing it: (1) go through an intermediate **SV syntax tree** (wires, concatenations, bit selects, operators, ternary, comparisons) equipped with a **bit-vector semantics** written here; (2) prove that the translation from `SExp` to that tree preserves `den` (same value under every valuation), rule by rule like the current printer (one wire per node); (3) leave in the trusted base only the **displayer** of the tree as text (parenthesization, names) and the semantics of SystemVerilog itself, which Yosys already exercises on every rule. Cost: rewriting `FidPrint.v` (242 lines) to go through the tree, a proof of `den` preservation per operator (some sixty cases), a Yosys recheck that the printed text is unchanged; several hours, under 3 GB. This does not close T3: the displayer, the semantics of SystemVerilog, `bsc` and Yosys remain in the trusted base (see `docs/tcb.md`).

**Step 1a done (2026-11-05)**: `proofs/fid/FidSV.v` defines a bit-vector semantics over `Z` (a value of width `w` lies in `[0, 2^w[`, operators by modular arithmetic: `sv_add`, `sv_sub`, `sv_neg`, `sv_inv`, `sv_and`, `sv_or`, `sv_xor`, `sv_sll`, `sv_srl`, `sv_sra`, `sv_lt`, `sv_slt`, `sv_concat`, `sv_slice`, `sv_zext`, `sv_sext`) written here, independently of Kami's `Zmod`, and proves that Kami's operators (`evalUniBit`, `evalBinBit`, `evalBinBitBool`) conform to it for `Add`, `Sub`, `Neg`, `Inv`, `Band`, `Bor`, `Bxor`, `Sll`, `Srl`, `Sra`, `Lt`, `Slt`, `Concat`, `ConstExtract`, `Trunc`, `TruncLsb` (no axiom beyond the library's). Remaining: the extensions `ZeroExtendTrunc`/`SignExtendTrunc` (casts), boolean operators, constants, equality, `Mul`/`Div`/`Rem` (cut by the printer: free inputs), then the SV tree, the translation from `SExp` and the preservation of `den`, then structures, vectors, arrays, write merging and names.

**Step 1b done (2026-11-05)**: `FidSV.v` also covers `ZeroExtendTrunc` and `SignExtendTrunc` (casts settled by a lemma `unsigned_eq_rec'`), the boolean operators (`sv_notb`, `sv_andb`, `sv_orb`) and equality on `Bit n` and `Bool`: every scalar operator of Kami conforms to the bit-vector semantics, except `Mul`/`Div`/`Rem` which the printer cuts into free inputs. Remaining: the SV tree, the translation from `SExp` and the preservation of `den` (step 2), then structures, vectors, arrays, write merging and names.

**Step 2 done (2026-11-05)**: `proofs/fid/FidSVTree.v` defines the SV tree of the scalar fragment (`sv`: variables, literals, boolean and bit-vector operators, concatenation, slice, extensions, multiplexer, equality, comparisons), its semantics `evs` (through the operators of `FidSV.v`), the translation `tosv` from `SExp` (which does not translate `Mul`/`Div`/`Rem`, cut by the printer, nor structures, vectors and arrays) and proves **`tosv_sound`**: for every translated scalar term, the value of the tree under the environment giving each variable its encoding is the encoding of `den`. Only axiom: `functional_extensionality_dep`. Remaining: the extension to structured kinds (structures, vectors, arrays: field offsets, concatenations, masked `upd`), then the printer itself going through the tree (wires, write merging, names).

**Step 3a done (2026-11-05)**: `proofs/fid/FidSVK.v` defines the flat encoding `encK` of the values of every Kami kind as the printer lays them out in a wire (first structure field at the high bits, vector and array elements of increasing index at increasing weight), proves its bound (`encK_range`), the field placement (`field_bound`) and **`field_ok`**: the encoding of field `i` of a structure is the `kw`-wide slice at `field_off` of the structure's encoding (no axiom). `FidSVTree.v` now uses `encK`: `tosv` also translates variables of any kind and `SReadField`, and `tosv_sound` covers that case (only axiom: `functional_extensionality_dep`). Remaining: `SReadIndex` and `SReadArrayIndex`, `SBuildVector`, `SBuildStruct`, `SBuildArray`, `SUpdateVector`, `SUpdateArray` (concatenations in `interleave` order, masks of `upd`), constants of structured kind, then the printer itself going through the tree (wires, write merging, names).

**Step 3b done (2026-11-05)**: `FidSVK.v` proves `packN_slice` (element `j` of a packed sum is the slice at its rank) and **`vec_index_ok`** (the encoding of a vector element is the slice `y[x*w +: w]` of the vector's encoding, for every index of the domain), without axiom; the SV tree gains the node `VIndex` (dynamic shift, `sv_index`) and `tosv_sound` covers `SReadIndex`. Remaining: `SReadArrayIndex` (an out-of-range index reads `x` in SystemVerilog and is brought back by `natToFin` in Kami: a bound hypothesis must be added), `SBuildStruct`, `SBuildVector`, `SBuildArray` (concatenations in `interleave` order: the proof of `tosv_sound` must move from a plain induction to a nested recursion on the element lists), `SUpdateVector`/`SUpdateArray` (masks of `upd`), constants of structured kind, then the printer itself going through the tree (wires, write merging, names).

**Step 3c done (2026-11-05)**: `tosv_sound` became a `Fixpoint` (recursion on the term, with a nested recursion on the list of typed elements, stated on `tosv (SBuildStruct il)` itself) and covers `SBuildStruct`: the translation concatenates the fields (first field at the high bits) and the tree's value is the flat encoding of the built structure. Only axiom: `functional_extensionality_dep`. Remaining: `SBuildVector` and `SBuildArray` (`interleave` order, link with `evalVec`), `SUpdateVector`/`SUpdateArray` (masks of `upd`), `SReadArrayIndex` (bound hypothesis), constants of structured kind, then the printer itself going through the tree.

**Step 3d done (2026-11-05)**: `proofs/fid/FidSVV.v` proves that the `j`-th element of the interleaving of the halves of a `Vec` (`interleave`, `vec_elems`) is `evalVec` at index `natToWord m j` (`interleave_nth`, `natToWord_odd`, `natToWord_tl`, `vec_elems_nth`, and the generic version `interleave_word`), without axiom; `FidSVTree.v` translates `SBuildVector` (`sv_pack`: elements as a concatenation, index 0 at the low bits) and `tosv_sound` covers it by a nested recursion on the `Vec`. Only axiom: `functional_extensionality_dep`. Remaining: `SBuildArray`, `SUpdateVector`/`SUpdateArray` (masks of `upd`), `SReadArrayIndex` (bound hypothesis), constants of structured kind, then the printer itself going through the tree.

**Step 3e done (2026-11-05)**: `proofs/fid/FidSVU.v` proves the bit lemmas of a sum `a + 2^k·b` (`tb_add`, `tb_small`) and `upd_slot` (the mask `(y & ~(ones << s)) | (x << s)` replaces exactly one slice), `FidSVUp.v` derives `packN_split`, `packN_update` and **`vec_update_ok`** (the mask update of a vector element is the encoding of the updated vector), without axiom; the SV tree gains `VUpdV` and `tosv_sound` covers `SUpdateVector`. Remaining: `SBuildArray`, `SUpdateArray` and `SReadArrayIndex` (the index is brought back by `natToFin` in Kami: bound hypothesis), constants of structured kind, then the printer itself going through the tree.

**Constants (2026-11-05)**: `tosv` now translates every constant, of any kind, into a literal `VLit (kw k) (encK k (evalConstT c))`: `tosv_sound` covers it trivially, and **the printing of the literal** (`pconst`: order of the fields of a structured constant, of the elements of a vector) therefore remains with the displayer, checked by Yosys. Remaining: `SBuildArray`, `SUpdateArray` and `SReadArrayIndex` (bound hypothesis: Kami brings an out-of-range index back onto the last element through `natToFin`, SystemVerilog reads something else; arrays serve the constant decode tables of `IsaRv32.v`), then the printer itself going through the tree (wires, write merging, names).

**Step 3f done (2026-11-05)**: `tosv_sound` covers `SBuildArray` (elements as a concatenation, index 0 at the low bits; nested recursion on the element `Vector.t`, link with `evalArray` through `Fin.of_nat_lt`), with no further axiom. Remaining: `SUpdateArray` and `SReadArrayIndex`, which only hold for an in-range index (a hypothesis on the terms that occur: Kami otherwise brings the index back onto the last element through `natToFin`), then the printer itself going through the tree (wires, write merging, names).

**Step 3g done (2026-11-05)**: `proofs/fid/FidSVA.v` proves the read and update of an array element (`arr_index_ok`, `arr_update_ok`, `natToFin_of_nat_lt`, `natToFin_min`, `of_nat_lt_inj`), without axiom; the SV tree gains `VIndexC` and `VUpdC`, whose semantics brings the index back onto the last element through `min` like Kami's `natToFin`, and **`tosv_sound` covers every constructor of `SExp`**, except `Mul`/`Div`/`Rem` (which the printer cuts into free inputs) and equality of structured kinds. **Gap carried by the displayer**: `VIndexC` and `VUpdC` are printed `y[x*w +: w]` and the mask of `upd`, which only hold for an in-range index (out of range, SystemVerilog reads something other than the last element); the fidelity of a rule therefore assumes its array indices are in range, an obligation Yosys exercises and that is not proven here. Remaining: the printer itself going through the tree (`tN` wires, write merging under condition exclusivity, names, `sanit`).

**Step 4a done (2026-11-05)**: `proofs/fid/FidFlat.v` defines the flattening `flat` of an SV tree into a wire program (one wire per node, `#xxx` references disjoint from the inputs, width by `svw`) and proves **`flat_sound`**: for every tree whose inputs bear no wire name (`fresh`), the value of the result wire in the program evaluated wire by wire is the value of the tree (`evs`), references point to earlier wires and the program extends the previous one. **No axiom** ("Closed under the global context"). Together with `tosv_sound`, this proves the chain `SExp` → SV tree → wire program for every translated expression. Remaining, in the printer itself: merging of writes to one register (under exclusivity of the conditions), numbering and real names of the wires (`"t" ++ nstr n`, `sanit`, injectivity), module assembly (inputs, outputs, declarations), the integration of `tosv` and `flat` into `FidPrint.v` and into the OCaml extraction, and the Yosys recheck of the generated text.

**Step 4b done (2026-11-05)**: `proofs/fid/FidMerge.v` proves the printer's merging of writes to one register (`merge_one`, `merge_writes` of `FidPrint.v`, as compiled): **`merge_writes_sound`** (with `SpecAcc_rev` for the printer's `rev`) — the accumulator has one entry per register; an entry's condition is true iff the condition of some write to that register is true; its value is then that of a write to that register whose condition is true; every write has an entry for its register. Hypothesis: all writes to one register have the same kind (`Hkind`, true for a Kami register). **Exclusivity is not needed for this lemma**: it only serves to identify that write with the unique enabled write of Kami's semantics. Axioms: `functional_extensionality_dep` and `eq_rect_eq` (family already present). Remaining: the same merging for native-register writes (`merge_n_one`), numbering and real names of the wires (`"t" ++ nstr n`, `sanit`, injectivity), module assembly, integration of `tosv`/`flat` into `FidPrint.v` and the OCaml extraction, and the Yosys recheck.

**Step 4c done (2026-11-05)**: `proofs/fid/FidMergeN.v` proves the same merging for native-register writes (`merge_n_one`, `merge_nwrites` of `FidPrint.v`, as compiled): **`merge_nwrites_sound`** (with `SpecN_rev`) — one entry per register; condition true iff the condition of some write to that register is; validity and payload then equal those of a write to that register whose condition is true. No kinds, hence no `eq_rect_eq`; no `Admitted`, no new axiom. Remaining: numbering and real wire names, module assembly, integration of `tosv`/`flat` into `FidPrint.v` and the OCaml extraction, Yosys recheck. T3 stays "mitigated".

**Step 4d done (2026-11-05)**: `proofs/fid/FidNames.v` proves `nstr_inj` (the decimal numeral written by `nstr` determines `n`, for `n < 10^20`) and `twire_inj`: the `t<n>` wire names of `emit` are pairwise distinct. No axiom. **Not proved, and not provable in general**: `sanit` (dot becomes underscore) is not injective (`a.b` and `a_b` collide); the absence of collisions among register names, input wires (`c<n>_…`, `nd<n>`, `rvv_…`) and `t<n>` wires remains a property of Kami's finite name set, checked by the displayer and by Yosys (duplicate declaration), hence left in the TCB. Remaining: module assembly, integration of `tosv`/`flat` into `FidPrint.v` and the OCaml extraction, Yosys recheck. T3 stays "mitigated".

**Step 5 done (2026-11-05)**: `proofs/fid/FidPrint2.v` prints each expression through `tosv` then `flat` (one `t<n>` wire per node; constants as wires), falling back to the old printer `pw` when `tosv` does not translate. `scripts/fid-gen.sh` extracts `out2` (`FID_SV=1` in `fid_main.ml`). Check: the 24 SymbiYosys miters (references `REF=…/ref2`) give PASS. What this establishes: the references obtained through the path whose preservation is proved are equivalent to `mkTop`, rule by rule, like the old ones. What it does not: the display (node text, literals) and the fallback remain unproved; the link from the proved merges to the module assembly (guard, calls, outputs) is not formalised. T3 stays "mitigated".

**Note on the fallback (2026-11-05)**: of the 24 rules, only `execNm` uses the fallback to the old printer (16 `Mul`/`Div`/`Rem` operators cut into free inputs, measured by `grep cut` on the references); the other 23 are printed entirely through the `tosv`+`flat` path. The fallback is inherent, not a gap in the proof: a cut operator does not have Kami's semantics (free input), so `tosv_sound` cannot cover it; the M branch is verified separately against the ISA (`scripts/formal-m.sh`, `docs/t3-m-formel.en.md`).

**Step 6 done (2026-11-05)**: `proofs/fid/FidNamesCheck.v` establishes by computation in Coq (`vm_compute`, `sanit_injective_on_regs`) that the register names of the flattened processor are pairwise distinct and stay so after `sanit`: no `a.b`/`a_b` collision between registers. Still checked by Yosys only: the other input names (`c<n>_<method>`, `nd<n>`, `rvv_*`/`rvd_*`), derived from numbers and method names. T3 stays "mitigated".

**Step 6 bis (2026-11-05)**: `regs_not_generated` (`FidNamesCheck.v`, computed in Coq): no register name, after `sanit`, has the shape of a name generated by the printer (`t<n>`, `c<n>…`, `nd<n>`, `cut…`, `rvv_…`, `rvd_…`). With `nstr_inj` (distinct numbers ⇒ distinct names) and the distinct prefixes, input and wire names therefore do not clash with registers; Yosys's duplicate-declaration check is no longer the only guard. T3 stays "mitigated".

**Step 7 done (2026-11-06)**: `proofs/fid/FidMod.v` proves the link between the merges and the assembly, at the level of a *structured* module (shared wire list `flat_all`, one reference per output, semantics = in-order evaluation of the wires, `evprog`). `mk_mod_sound`: the outputs of a module assembled from Kami expressions equal their encoded value (`encK`). `asm_writes_sound`: for the merged writes `rev (merge_writes l nil)` (with `Hkind`), the condition output is 1 iff the condition of some write to that register is true, and then the value output is that of such a write. Axioms: `functional_extensionality_dep`, `eq_rect_eq`. **Limits, not to be overstated**: (1) only ordinary writes are assembled this way (not yet native writes, calls, the guard: same scheme, `merge_nwrites_sound` is ready); (2) `FidPrint2.v` prints each expression with its own flattening, not the shared program of `mk_mod`: the formal link between the generated text and this structure is not established (this is the displayer, in the TCB); (3) the `fresh` hypothesis of the SV trees (no input name starts with `#`) is a hypothesis of the theorem, not proved. T3 stays "mitigated".

**Step 7 bis (2026-11-06)**: `FidMod.v` also assembles native-register writes (`asm_nwrites_sound`, from `merge_nwrites_sound`; three outputs per register: write, validity, payload). The guard and the calls (condition, argument) are not merged: their outputs are direct instances of `mk_mod_sound` (list of output expressions). Same limits as step 7: module structure, not the generated text; `fresh` as a hypothesis. Still outside the proof: the link generated text ↔ structure (the displayer), SystemVerilog semantics, `bsc`, Yosys, the `execNm` fallback. T3 stays "mitigated".

**Axiom inventory of step 7 bis (2026-11-06, `Print Assumptions`)**: `asm_nwrites_sound` and `mk_mod_sound` depend on `functional_extensionality_dep` alone (no `eq_rect_eq`: native writes have no kinds); `asm_writes_sound`: `functional_extensionality_dep` and `eq_rect_eq`. Guard and calls: instances of `mk_mod_sound`, with no separate theorem.

**Step 8 (2026-11-06)**: `proofs/fid/FidModAll.v` (added to the list in `scripts/fid-gen.sh`, after `FidMod`) gathers into a single theorem what steps 7 and 7 bis proved separately. **`asm_rule_sound`**: for a rule (`Eff` of `FidSym.v`), the structured module `rule_outs eff` — guard, merged ordinary writes (`rev (merge_writes …)`), calls (condition, argument), merged native writes (`rev (merge_nwrites …)`), in the order `sv_rule` declares them — is assembled *as one single wire program* (`mk_mod`, one shared `ws`); if `mk_mod` succeeds, `Hkind (e_writes eff)` and `fresh` on the output trees hold, the outputs split as `rg :: rw ++ (rc ++ rn)` and, all read in the same evaluated program: (i) `rg` equals the rule's guard; (ii) `rw` satisfies `ents_sem` (condition true iff the condition of some write of that register is, value then that of such a write); (iii) `rc` satisfies `calls_sem` (condition and argument of each call equal their expressions); (iv) `rn` satisfies `ents_sem_n` (write, validity, payload). The merges are thus handled for the whole rule, no longer one family at a time. An example (`rule_triv_assembles`) shows the hypotheses are satisfiable (trivial rule). **Axioms (`Print Assumptions asm_rule_sound`)**: `functional_extensionality_dep` and `eq_rect_eq` (the latter comes from the kinds of ordinary writes), no `Admitted`, no new axiom; `symA` and `AR` are untouched (the FidAR proofs are not invalidated). Compilation: `FidModAll` ≈ 2 s, the full `fid-gen.sh --coq-seul` base ≈ 3.5 min (FidAR ≈ 170 s) on the development machine. **Limits unchanged, not to be overstated**: (1) this is the module structure, not the generated text: `FidPrint2.v` prints each expression with its own flattening, and the formal link between the text of `sv_rule` and `rule_outs` (the displayer) is not established; (2) `fresh` (no input name starts with `#`) and `Hkind` are hypotheses, not proved for the 24 rules; (3) the link between `Eff` and Kami's rule itself (the evaluator `symA`, PHOAS parametricity) remains open (see above); (4) still outside the proof: SystemVerilog semantics, `bsc`, Yosys, the `execNm` fallback and the cases `tosv` does not translate. T3 stays "mitigated".

**Step 9 (2026-11-07)**: `proofs/fid/FidFresh.v` and `FidFreshAll.v` (added to `scripts/fid-gen.sh` before `FidExtract`) replace the `Hkind` and `fresh` hypotheses of `asm_rule_sound` with a Boolean check. `fresh_b` / `hkind_b` (with `kind_eqb` on `decKind`) are proved sound (`fresh_b_sound`, `hkind_b_sound`); `rule_ok r` checks `Hkind (e_writes (symRule r))` and, when `tosv` translates the outputs, `fresh` on their trees (`rule_ok_hyps`). **`FidFreshAll.asm_rule_sound_checked`**: under the hypothesis `forallb rule_ok (getRules flat) = true`, `asm_rule_sound` applies to every rule of the flattened processor with no other hypothesis than the success of `mk_mod`. Axioms (`Print Assumptions`): those of step 8 (`functional_extensionality_dep`, `eq_rect_eq`, and the three native-register constants `natSome`/`natPayload`/`natIsSome` of `FidSym.v`), nothing new. **Where the check is run**: not inside Rocq's kernel. `vm_compute` of `symRule` on the real rules stays stuck (equality casts over opaque proofs such as `KamiProc.width_inst_valid`); the attempt exceeded 12 GB. The check therefore runs on the extracted OCaml code (`chk_rules` of `FidExtract.v`, `FID_CHECK=1 ./fid_gen.exe`, as for the references): **24 rules, 23 translated by `tosv`, 0 failures**; `execNm` is not translated (`Mul`/`Div`/`Rem` operators cut), `mk_mod` fails there and `asm_rule_sound` does not apply. **Limits, not to be overstated**: (1) the value of `forallb rule_ok (getRules flat)` is established by running the extracted code, not by the proof: OCaml extraction is in the trusted base for this point; (2) the displayer, the `Eff` ↔ Kami rule link (`symA`), SystemVerilog semantics, `bsc`, Yosys and the `execNm` fallback are unchanged. T3 stays "mitigated". Pitfall: state the theorems with `forallb rule_ok (getRules flat) = true` as is; an intermediate constant (`Definition all_rules_ok`) makes the kernel evaluate the rules to compare it with its definition, and compilation never ends (2 h 30 observed).

**Step 10 (2026-11-07)**: `execNm` is no longer outside the Coq assembly. `FidSVTree.tosv_g mf` also translates `Mul`, `Div` and `Rem` when `mf = true` (new nodes `VMul`, `VUdiv`, `VUmod`, `VSquot`, `VSrem`; `FidSV.v`: `sv_mul`, `sv_udiv` (division by 0 = −1), `sv_umod`, `sv_squot`, `sv_srem`, each proved equal to the matching Kami operator); `tosv_sound` is proved for both values of `mf`, `mk_mod` (`FidMod.v`) uses `tosv_g true`, the printer keeps `tosv = tosv_g false`. The SystemVerilog references are therefore unchanged (24 files identical byte for byte to the previous ones) and `Mul`/`Div`/`Rem` stay cut into free inputs there (the solver does not compare two dividers of different structures). `FidFresh.rule_full` adds to `rule_ok` that `mk_mod` succeeds; **`FidFreshAll.asm_rule_complete`**, under `forallb rule_full (getRules flat) = true` (written verbatim): for each of the 24 rules, `mk_mod` succeeds and the conclusion of `asm_rule_sound` holds. Axioms (`Print Assumptions`): those of step 9, nothing new. Check run on the extracted OCaml: **24 rules, 24 translated, 0 failures**; `scripts/fid-gen.sh --controle` now fails if a rule is not translated. **Limits, not to be overstated**: (1) the structure of `execNm` assembled this way contains the real `Mul`/`Div`/`Rem`, whereas the generated text cuts them: the link between the two is that of the printer, outside the proof; the equality of the M branches of `mkTop.v` to the ISA is proved separately (`scripts/formal-m.sh`); (2) the value of the check comes from running the extracted code (OCaml extraction is in the trusted base for this point); (3) the text printer, SystemVerilog semantics, `bsc` and Yosys remain outside the proof; they are external, unverified tools: T3 cannot become “closed” without verifying them. T3 stays “mitigated”.

**Step 11 (2026-11-07) — fix of a statement defect in steps 7 to 10**: while trying to compose the assembly with the rule semantics, it turned out that the coherence hypothesis of `tosv_sound`, `mk_mod_sound`, `asm_rule_sound`, `asm_rule_sound_checked` and `asm_rule_complete`, `forall k0 x, env x = encK k0 (rho k0 x)`, **forces `env` to 0 everywhere**: `encK (Bit 0)` only takes the value 0 (`FidSVTree.henv_forces_zero`, axiom-free). These theorems were true but only said something about the zero valuation; steps 7 to 10 did not establish what they were taken to say. **Fix**: coherence is now only required at the names of a kind table `kd` (`forall x k0, kd x = Some k0 -> env x = encK k0 (rho k0 x)`), satisfiable for every valuation (`henv_kd_sat`); `tosv_g` takes the table and refuses (`None`) a variable whose kind does not match; `FidFresh.kd_rule` builds it for each rule (registers of `decl`, native `rvv_`/`rvd_`, call returns from `e_calls`, Boolean `nd0`) and the check run on the extracted OCaml validates it: **24 rules, 24 translated, 0 failures**, so every name of every rule has a unique kind, that of the table. The assembly theorems (`mk_mod_sound`, `asm_rule_sound`, `asm_rule_sound_checked`, `asm_rule_complete`) are stated with this hypothesis. Axioms: unchanged (`functional_extensionality_dep`, `eq_rect_eq`, `natSome`/`natPayload`/`natIsSome`); the SystemVerilog references are unchanged (24 identical files). **Limits**: the valuation `rho` of the assembly theorems is not yet the `rho_of`/`rho_ofN` of Kami traces (`FidRho.v`, `FidGlueN.v`); the composition “Kami trace ⇒ module outputs” remains to be stated, and it is what would have revealed the defect. T3 stays “mitigated”, with this statement defect now fixed.

**Step 12 (2026-11-07) — composition “Kami trace ⇒ module outputs”**: `proofs/fid/FidCompose.v` (in `scripts/fid-gen.sh` after `FidFreshAll`) composes the two halves proved so far, `FidGlue.rule_conv` (a `SemAction` trace of the concrete rule has the effects of the symbolic evaluator under `rho_of oldRegs calls`) and `FidModAll.asm_rule_sound` (the assembled module computes these effects). **`rule_fidelity`**: for a rule `nm` whose `ARrule` and `NoNDrule` are proved, under `forallb rule_full (getRules flat) = true` (written verbatim), for every `SemAction` trace of the rule, there is an environment `env` (coherent with the valuation at the names of the kind table) and outputs of the assembled module (`mk_mod` succeeds) such that **the guard output is 1** and, **for each merged register, the condition output is 1 iff the trace writes that register, the value output then being the (encoded) value the trace writes** (`ents_upd`). The hypotheses hold for 16 rules (`fidelity_<rule>`: `execBypass`, `pgmInitRq`, `pgmInitRqEnd`, `wrongEpoch`, `decodeLd`, `decodeSt`, `decodeNm`, `modifyPc`, `execNm`, `reqLd`, `reqSt`, `repSt`, `repLdZ`, `repLd`, `reqStF`, `reqLdF`). Lemma `rl_eq` establishes that the literal list `rl` of `FidAR` is `getRules flat` (axiom `eq_rect_eq`). Axioms: those of step 9, nothing new. **Limits, not to be overstated**: (1) guard and ordinary writes only: calls (condition and argument) and native writes are not composed yet; (2) 16 rules out of 24: `irqSample` (timer oracle, `ReadNondet`), the five native-register rules and the two retirements `wbNm`/`wbNmZ` (heavy `AR` proofs, outside `fid-gen.sh`) are not instantiated; (3) the text printer, SystemVerilog semantics, `bsc` and Yosys remain outside the proof, and the `rule_full` check comes from running the extracted code. T3 stays “mitigated”.

**Step 13 (2026-11-07) — calls in the composition**: `FidCompose.rule_fidelity` also concludes `calls_trace`: for every method, the trace calls the method iff a call-condition output of the assembled module equals 1 for that method (`call_pairs`, `enC_fst`, `call_pairs_sem`, `calls_trace_of`, from `rule_conv` and `calls_sem`). Call arguments are not compared with the trace's (`rule_conv` does not provide them). Same 16 rules, same axioms. Still to compose: native writes, `irqSample`, `wbNm`/`wbNmZ`, call arguments. T3 stays “mitigated”.

**Step 14 (2026-11-07) — native writes in the composition**: `proofs/fid/FidComposeN.v` (in `scripts/fid-gen.sh` after `FidCompose`) extends `rule_fidelity` to the five native-register rules (`instFetchRsIgnore`, `instFetchRq`, `instFetchRs`, `pgmInitRs`, `pgmInitRsEnd`), from `FidGlueN.rule_convN`: **`rule_fidelity_native`** concludes the guard, the ordinary writes (`ents_upd`, `upd` linked to the union of ordinary and native writes), the calls, and for each merged native register (`ents_upd_n`): the write output is 1 iff the trace writes the register, the validity output is then 1 iff it writes `Some`, and the payload output is the written value. Contract hypotheses on `natSome`/`natIsSome`/`natPayload`: those of `rule_convN`. Same axioms as step 9. With steps 12 and 13, 21 rules out of 24 are composed; `irqSample` (oracle), `wbNm`/`wbNmZ` (`AR` proofs outside `fid-gen.sh`) and call arguments remain. T3 stays “mitigated”.
