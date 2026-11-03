# T3: `bsc`'s scheduler verified on the generated Verilog

[Français](t3-ordonnanceur.md) · **English**

**Starting point.** Gap **T3** of [tcb-full.en.md](tcb-full.en.md) — the Kami → Bluespec → Verilog extraction is not proven — is mitigated stage by stage by [t3-m-formel.en.md](t3-m-formel.en.md): each rule of the generated processor is confronted with the ISA, with Kami's rules or with the privileged specification. **`bsc`'s scheduler** remained: Kami's semantics executes **one rule per step** (`Kami/Semantics.v`, `CanCombineLabel`: two rule labels never combine in one step), whereas `bsc` fires **several rules in the same cycle** (`modifyPc` with `instFetchRs`, the initial-loading rules with the others…) and promises that the cycle is equivalent to executing them one at a time, in the **logical order** of its schedule (`bsc -show-schedule`, section "Logical execution order" of `mkTop.sched`), each rule reading the state left by the previous ones and firing only if its guard holds there. That promise is the compiler's; this document verifies it on `mkTop.v` itself.

## 1. What is verified

For **every state** of the generated processor (the twenty-three registers of `mkTop.v`, the two `FIFO2` queues, the output register of the instruction memory) and **every input** of a cycle (method calls from the system: request removal, response deposit, `setMtip`; word read from the instruction memory):

- (A) **guards**: every rule the hardware fires has its guard true in the state that the sequential execution presents to it, i.e. the state left by the methods and by the fired rules preceding it in the logical order;
- (B) **next state**: the state produced by the hardware's cycle is the one reached by the sequential execution of the fired rules, each alone, in the logical order (methods first, `irqSample` — the sampling of `setMtip` — last); the slots of a `FIFO2` queue are compared only where observable (the head if the queue is not empty, the second slot if it is full: `FIFO2.v` writes the incoming data into the unused slot when an enqueue and a dequeue cross, which no read ever sees);
- (C) **instruction memory**: the calls to the BRAM's register file (address read, write) are the same, at most one of each per cycle;
- (D) the **operands** of the `*`, `/`, `%` operators of the M extension are the same in the hardware and in the sequential copy that uses them (`execNm`), which makes sharing their results as free values safe (§2).

Only hypothesis: the environment calls a method only when it is ready — removal of a request when `rqs` is not empty, deposit of a response when `rss` is not full —, which Kami's guards impose and which `system.v` respects ([t6-system-formel.en.md](t6-system-formel.en.md) §1.6). **Proven**, one assertion per task (91: 23 guards (A), 32 state elements (B), 26 register-file checks (C), 10 operands (D)), by `scripts/formal-sched-parts.sh`: bounded check of depth 1 on a combinational miter, hence exhaustive; each task keeps only the cone of influence of its assertion. 84 tasks are closed by yices in 45 to 126 s. The 7 that touch the control flow — the guard of `modifyPc`, `pc`, the three BTB tables, the redirect queue (`proc_m7_pff_rv`) and `eEpoch` — finish neither under yices (more than 10 min) nor under ABC (`bmc3` refuses a stateless network): they are closed by Yosys's SAT (minisat), `sat -prove-asserts -set-assumes`, in 7 to 38 min. **Counter-proof** (`MUTE=1`): the instruction request (`instFetchRq`) addresses the memory with the pc written in the same cycle by `modifyPc` or `instFetchRs` (read after write, the logical order is violated); task `C:copie5`, the one of the `instFetchRq` copy, fails, the 25 other tasks checked pass.

**History.** The whole miter (a single task, `sched_prove` of `verif/formal/sched.sby`) got no answer from yices in over two hours (4,907 cells after `prep -flatten` and `opt -full`) and ABC refuses the combinational network, even with a dummy register; hence the split per assertion. Three counterexamples fixed the hypotheses above (methods called only when ready, `FIFO2` slots compared only where observable).

## 2. Method

`scripts/formal-sched.py` turns `mkTop.v`, without rewriting it, into its **next-state function** `mkTop_ns.v`: the state registers become inputs, their `X$D_IN`/`X$EN` outputs, the clocked block disappears; the `WILL_FIRE_RL_r` decisions are **cut** (output `WILL_FIRE_RL_r$o`, `bsc`'s expression; input `WILL_FIRE_RL_r$i`, what the consumers see); the `FIFO2` queues and the BRAM are replaced by their next-state functions (`verif/formal/fifo2_ns.v`, `bram_ns.v`, state as ports; the BRAM's `RegFile` stays external, its ports become the module's); the eight arithmetic operators of the M extension are cut (input `NAME$cut`, operands as outputs). The miter `sched_miter.v` instantiates `mkTop_ns` twenty-five times: the hardware **H**, looped on its own decisions (`$i` ← `$o`), and a **chain** of twenty-four copies — the methods, then one copy per rule in the logical order, forced to execute only that rule (`$i` = 1 for it, 0 for the others), applied if H fired the rule, on the state left by the previous copy; `mtip` is sampled at the end of the chain (`irqSample`). `bsc`'s multi-port registers (`proc_m3_pff_rv$port3__read`…) already implement the order inside a cycle: in a copy forced to one rule, they reduce to reading the input register.

The outputs of the cut operators are free inputs **shared** by H and all the copies: without (D), that sharing would be a hypothesis; with (D), it is the definition of a function applied to the same arguments.

## 3. What this says, and what it does not say

Says: on this processor, a `bsc` cycle is a sequence of Kami steps — the fired rules, in the logical order, each under its guard —; the "several rules per cycle" gap of T3 is closed for the verified Verilog, the logical order being read from `mkTop.sched` (kept in `verif/formal/gen/mkTop.order`). Does not say: (1) that each rule of the Verilog is the Kami rule of the same name (faithfulness to `p4mm`, the last remainder of T3, mitigated rule by rule by t3-m-formel.en.md); (2) anything about real time or about reset (`RST_N` assumed inactive: a reset cycle resets every register, with no rule); (3) the logical order is the one `bsc` printed: the property holds for that order, and that is what Kami asks for (a sequence of steps, in any order).

## 4. Reproduction

```
scripts/formal-sched-parts.sh                 # GEN=<mkTop.v>, ORDER=<mkTop.sched or verif/formal/gen/mkTop.order>, OUT=<directory>, JOBS=3
scripts/formal-sched.sh                       # the whole miter (not concluded: yices), kept for the record
bsc -verilog -show-schedule -g mkTop -u Top.bsv ; scripts/formal-sched.py --order mkTop.sched > verif/formal/gen/mkTop.order
```

Tools: SymbiYosys, yices and Yosys (`~/formal-tools/inst`). Full proof: `scripts/formal-sched-parts.sh` (`JOBS=3`, about one hour; `MUTE=1` for the counter-proof, `PARTS="B:proc_m10_pc …"` for one assertion; `--list-parts` of `formal-sched.py` lists them). After `scripts/regen-verilog.sh`, refresh `verif/formal/gen/mkTop.order` from the `mkTop.sched` of `bsc -show-schedule` (the Verilog differs only by the date in its header). **Verified from a fresh clone** (commit `bcf2bd6`, `JOBS=3`): 91 `PASS`, 0 `FAIL`, 0 `TIMEOUT` in 87 min (84 by yices; the other seven, yices having run 10 min first, by Yosys's SAT in 17 to 48 min in all); `MUTE=1` counter-proof: `C:copie5` fails, the 25 other tasks checked pass.
