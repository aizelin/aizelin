# References: unbounded sequential equivalence of Bluespec RTL vs Yosys netlist (ECP5)

[Français](references.md) · **English** — translation of the French document, which remains the reference.

Search of 2026-10-23. An entry is only listed if the page was actually opened (WebFetch); what was read there is summarised, nothing is taken from memory. Reading limits are flagged.

## 1. eqy / SBY documentation (what can be done right now)

### 1.1 eqy, configuration format (.eqy)
- URL (read): https://yosyshq.readthedocs.io/projects/eqy/en/latest/config.html
- Contribution: lists the sections `[options]` (only documented option: `splitnets`), `[gold]`/`[gate]`/`[script]`, `[recode]` (FSM state re-encoding table, “unlisted values must never be produced by the gold”), `[match]`, `[collect]`, `[partition]` (`amend`, `ramend`, `sticky`, `merge`, `path`, `final`) and `[strategy]`. The page documents NO invariant or assume option; the only lever for unreachable states on the eqy side is `[recode]` (FSM) and the Yosys commands placed in `[script]` (for example `chformal`, adding assertions/assumes on the gold or the gate, not tested here).
- `partition ... amend/ramend`: replaces the definition of a signal in the consuming partitions with that of the gold; useful so that the downstream logic of a matched register is based on the same signal and removes counterexamples that come from the “free” state of the cut point.

### 1.2 eqy, strategies
- URL (read): https://yosyshq.readthedocs.io/projects/eqy/en/latest/strategies.html
- Contribution: `sat` = `sat -tempinduct` (k-induction, `depth` default 5, no memories). `sby` = SBY in `prove` mode; options `engine` (default `smtbmc`), `depth` (5), `timeout`, `xprop on|off` (default on), `option`. Examples given: `engine smtbmc bitwuzla` (k-induction) and `engine abc pdr` (PDR/IC3). This is therefore the direct path from per-partition k-induction to PDR, without leaving eqy.

### 1.3 eqy, equivalence and X-propagation
- URL (read): https://yosyshq.readthedocs.io/projects/eqy/en/latest/xprop.html
- Contribution: eqy proves a “safe replacement” (gate refines gold), gold in 3-valued logic, gate in 2-valued logic. If the flops have fixed initial values, the proof is a safety property on a miter. For initial states: `setundef` and `sim -r` (simulates a reset sequence and rewrites the resulting state as the initial state) in `[gold]/[gate]/[script]`, useful to fix the Bluespec inits (synchronous reset).

### 1.4 eqy, quickstart
- URL (read): https://yosyshq.readthedocs.io/projects/eqy/en/latest/quickstart.html
- Contribution: shows the partition-by-partition flow (44 partitions on nerv), the `[collect]` directives (`group`, `join`) to prove a block together (register file plus logic), and reading a VCD counterexample. Says nothing about unreachable states; this is a known limit of the proof by partition (each cut point is treated as a free input).

### 1.5 SymbiYosys, reference
- URL (read): https://yosyshq.readthedocs.io/projects/sby/en/latest/reference.html
- Contribution: in `prove` mode, available engines: `smtbmc`, `abc pdr`, `aiger avy`, `aiger suprove`, `aiger rIC3`, `btor rIC3`. k-induction depth via the `prove` option of `[options]` (default 20). `abc pdr --keep-going` gives a result per property. `multiclock on|off`. So a global miter written in SVA/assert can be submitted to PDR, AVY or rIC3 by simply changing a line of `[engines]`.

### 1.6 eqy repository
- URL (read): https://github.com/YosysHQ/eqy
- Contribution: minimal README (“front-end driver for Yosys-based formal hardware verification flows”) that points to the documentation above. No information on sequentiality or register matching.

## 2. Formal verification of RISC-V CPUs

### 2.1 riscv-formal (repository)
- URL (read): https://github.com/YosysHQ/riscv-formal
- Contribution: verification framework (RVFI, SVA benches, SBY flow); the README notes that sequential equivalence can prove that the versions with and without RVFI behave the same. Relevant to treat RVFI as a monitor to remove/ignore on the netlist side. Does not cover bounds or pipelines in detail.

### 2.2 riscv-formal, verification procedure
- URL (read): https://yosyshq.readthedocs.io/projects/riscv-formal/en/latest/procedure.html
- Contribution: checks `insn`, `pc_fwd/bwd`, `reg`, `causal`, `liveness`, `unique`, `ill`, `cover`; depths per check; `mode bmc` (default) or `prove` for unbounded. Useful to know which ISA properties are usually bounded and what moving to `prove` assumes (pipeline invariants to provide).

### 2.3 riscv-formal, RVFI interface
- URL (read on 2026-10-30): https://github.com/YosysHQ/riscv-formal (`docs/source/rvfi.rst`)
- Contribution: the `rvfi_*` signals and their conventions: `rvfi_order` unique and gapless; `rvfi_trap` for an undecodable instruction, a forbidden memory access, a misaligned jump; `rvfi_intr` on the first retirement of a handler (pc different from the previous `pc_wdata`); `rd_addr` zero without a write, zero data for x0; memory: without `RISCV_FORMAL_ALIGNED_MEM`, address of the least significant byte and relative masks. Used for the graft ([rvfi-evaluation.md](rvfi-evaluation.en.md), last section).

## 3. Unbounded model checking (k-induction, IC3/PDR)

### 3.1 Bradley, IC3 (page not opened, see section 6)

### 3.2 rIC3
- Title: “The rIC3 Hardware Model Checker”, Yuheng Su, Qiusong Yang, Yiwei Ci, Tianjun Bu, Ziyu Huang, 2025 (arXiv, v2 21 May 2025).
- URL (read): https://arxiv.org/abs/2502.13605
- Contribution: bit-level IC3 checker, best tool in the bit-level and word-level (bit-blasting) tracks of HWMCC'24; the abstract says it can serve as a SymbiYosys backend for industrial RTL. Direct candidate (`engine btor rIC3` / `aiger rIC3`) for the global miter, with its predicates on internal signals that help for pipeline invariants.

### 3.3 rIC3, repository
- URL (read): https://github.com/gipsyh/rIC3
- Contribution: accepts AIGER/BTOR, commands `ric3 check <model> ic3` or `portfolio` (16 threads); Yosys + Yosys-Slang flow via `ric3.toml` and an LLM-assisted invariant generation tool (CIll). The README says nothing about k-induction or certificates; to be checked in the code.

### 3.4 AVR: Abstractly Verifying Reachability
- Authors: Aman Goel, Karem Sakallah, TACAS 2020 (LNCS 12078, pp. 413-422).
- URL (read): https://pmc.ncbi.nlm.nih.gov/articles/PMC7439738/
- Contribution: word-level IC3 with abstraction-refinement guided by the syntax of the RTL, and independently checkable certificates. Interesting if the bit-blasting of the multiplier makes bit-level PDR blow up (data abstraction avoids reasoning bit by bit). Internal details not read in the page.

### 3.5 Empirical study of IC3 on Verilog RTL
- Title: “Empirical Evaluation of IC3-Based Model Checking Techniques on Verilog RTL Designs”, Aman Goel, Karem Sakallah, DATE 2019.
- URL (read): https://past.date-conference.com/proceedings-archive/2019/html/0498.html
- Contribution: compares six IC3 checkers (four bit-level, two with abstraction) on RTL; the word-level checker with data abstraction wins mainly on large industrial designs. Justifies testing AVR alongside rIC3/ABC pdr.

### 3.6 Sheeran, Singh, Stålmarck (k-induction)
- Abstract page not readable (TLS certificate rejected), PDF unreadable through the tool: not kept as verified, see section 6.

## 4. Sequential equivalence with merged/removed/retimed registers

### 4.1 Certified Sequential Sweep Without Unrolling
- Authors: Tobias Seufert, Christoph Scholl, arXiv 2607.27498, submitted on 29 July 2026.
- URL (read, abstract): https://arxiv.org/abs/2607.27498
- Contribution: IC3-based method for circuits that are retimed then sequentially resynthesised; retiming as preprocessing, simulation to propose candidate invariants, production of certificates; competitive with ABC's equivalence checker. Very close to the case at hand (registers removed/merged by synthesis), a “signal correspondence” type of approach compatible with unbounded miters. Only the abstract was read (the PDF was compressed).

### 4.2 ABC, system page
- URL (read): https://people.eecs.berkeley.edu/~alanmi/abc/abc.htm
- Contribution: confirms `dsec` (unbounded SEC before/after sequential synthesis: retime, scl, lcorr, ssw), `dprove` (unbounded SEC on a sequential miter), `sec` (bounded), and `scleanup -l` (merging of registers with identical drivers, constants). The page mentions neither `scorr` nor `pdr`; the existence of `scorr`/`pdr`/`dprove` as commands was only confirmed by the registration table of `abc.c` (https://raw.githubusercontent.com/berkeley-abc/abc/master/src/base/abci/abc.c), without the options being read.

## 5. Multipliers / datapaths

### 5.1 Datapath Verification via Word-Level E-Graph Rewriting
- Authors: Samuel Coward, Emiliano Morini, Bryan Tan, Theo Drane, George Constantinides, arXiv 2308.00431, 2023.
- URL (read): https://arxiv.org/abs/2308.00431
- Contribution: bit-width-dependent e-graph rewriting that produces a chain of rewrites checkable by an industrial tool; reduces proof time by up to 6 times, where the tool alone did not converge in 24 h. A lead to decompose the RTL vs netlist multiplier equivalence, but it is a research tool, not a ready-to-use Yosys flow.

Practical recommendation not coming from a source: isolate the multiplier (where applicable treat it as a black box or an identical uninterpreted function on both sides of the miter, after proving the equivalence of the multiplier combinationally on its own) so that PDR does not explore it bit by bit. I found no open source specific to this abstraction under Yosys.

## 6. Cited by search results but NOT opened (not to be considered verified)
- Bradley, “SAT-Based Model Checking without Unrolling”, VMCAI 2011 (the Springer page redirected to an authentication).
- Eén, Mishchenko, Brayton, “Efficient Implementation of Property Directed Reachability”, FMCAD 2011 (utexas mirror rejected by TLS, IEEE Xplore without content).
- Sheeran, Singh, Stålmarck, “Checking Safety Properties Using Induction and a SAT-Solver”, FMCAD 2000 (PDF unreadable).
- van Eijk, “Sequential Equivalence Checking without State Space Traversal”, DATE 1998 (compressed PDF unreadable, only title and author read in the metadata).
- Mishchenko, Case, Brayton, Jang, “Scalable and Scalably-Verifiable Sequential Synthesis” (the source of `scorr` in ABC; venue uncertain between sources).
- Baumgartner et al., ICCD 2006 (IBM's scalable SEC): TLS rejected.
- YosysHQ FSiC 2023 slides: image PDF, content not extractable.

## 7. Summary for this case
1. The per-partition eqy counterexamples come from each cut point being free: either invariants are needed (consistency of the pipeline's valid bits), or a global miter.
2. Cheapest path: in `.eqy`, strategy `sby` with `engine abc pdr` then `engine btor rIC3` (documented); k-induction with a large `depth` does not succeed if the invariant is missing.
3. For removed/merged/retimed registers: candidate invariants by simulation (approach 4.1) or ABC's `dsec`/`dprove` on an AIGER miter.
4. Multiplier: isolate it (section 5), or AVR (3.4) to limit bit-blasting.
5. Initialisation: `sim -r` or `setundef` (1.3) to fix the initial state of the Bluespec flops.
