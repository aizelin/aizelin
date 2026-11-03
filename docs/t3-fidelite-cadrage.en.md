# T3: fidelity of the generated Verilog to the Kami module — scoping

[Français](t3-fidelite-cadrage.md) · **English**

Scoping of 2026-11-03, before any work: what "fidelity to `p4mm`" means, what is missing, a method, its cost and its
limits. It complements the `bsc` scheduler work, done in parallel on branch `t3-sched`.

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
