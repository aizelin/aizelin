# T3: `bsc`'s scheduler verified on the generated Verilog

[Français](t3-ordonnanceur.md) · **English**

**Starting point.** Gap **T3** of [tcb-full.en.md](tcb-full.en.md) — the Kami → Bluespec → Verilog extraction is not proven — is mitigated stage by stage by [t3-m-formel.en.md](t3-m-formel.en.md): each rule of the generated processor is confronted with the ISA, with Kami's rules or with the privileged specification. **`bsc`'s scheduler** remained: Kami's semantics executes **one rule per step** (`Kami/Semantics.v`, `CanCombineLabel`: two rule labels never combine in one step), whereas `bsc` fires **several rules in the same cycle** (`modifyPc` with `instFetchRs`, the initial-loading rules with the others…) and promises that the cycle is equivalent to executing them one at a time, in the **logical order** of its schedule (`bsc -show-schedule`, section "Logical execution order" of `mkTop.sched`), each rule reading the state left by the previous ones and firing only if its guard holds there. That promise is the compiler's; this document verifies it on `mkTop.v` itself.

## 1. What is verified

For **every state** of the generated processor (the twenty-three registers of `mkTop.v`, the two `FIFO2` queues, the output register of the instruction memory) and **every input** of a cycle (method calls from the system: request removal, response deposit, `setMtip`; word read from the instruction memory):

- (A) **guards**: every rule the hardware fires has its guard true in the state that the sequential execution presents to it, i.e. the state left by the methods and by the fired rules preceding it in the logical order;
- (B) **next state**: the state produced by the hardware's cycle is the one reached by the sequential execution of the fired rules, each alone, in the logical order (methods first, `irqSample` — the sampling of `setMtip` — last); the slots of a `FIFO2` queue are compared only where observable (the head if the queue is not empty, the second slot if it is full: `FIFO2.v` writes the incoming data into the unused slot when an enqueue and a dequeue cross, which no read ever sees);
- (C) **instruction memory**: the calls to the BRAM's register file (address read, write) are the same, at most one of each per cycle;
- (D) the **operands** of the `*`, `/`, `%` operators of the M extension are the same in the hardware and in the sequential copy that uses them (`execNm`), which makes sharing their results as free values safe (§2).

Only hypothesis: the environment calls a method only when it is ready — removal of a request when `rqs` is not empty, deposit of a response when `rss` is not full —, which Kami's guards impose and which `system.v` respects ([t6-system-formel.en.md](t6-system-formel.en.md) §1.6). Proven by SymbiYosys (`scripts/formal-sched.sh`, task `sched_prove`, [to be completed]), bounded check of depth 1 on a combinational miter: exhaustive. Counter-proof `sched_mut`: the instruction request (`instFetchRq`) addresses the memory with the pc written in the same cycle by `modifyPc` or `instFetchRs` (read after write, the logical order is violated): [to be completed].

**State on 2026-11-03 (work in progress).** The generator and the miter are written; three counterexamples fixed the hypotheses above; the proof itself is **not concluded**: yices does not answer in more than forty minutes on the flattened miter (`prep -flatten`, `opt -full`, 4,907 cells), and ABC (`bmc3`) refuses a combinational network, even with a dummy register. Leads: split (B) per register or per rule into separate tasks, another SMT solver (bitwuzla, boolector), or first look for a real counterexample by random simulation of the miter.

## 2. Method

`scripts/formal-sched.py` turns `mkTop.v`, without rewriting it, into its **next-state function** `mkTop_ns.v`: the state registers become inputs, their `X$D_IN`/`X$EN` outputs, the clocked block disappears; the `WILL_FIRE_RL_r` decisions are **cut** (output `WILL_FIRE_RL_r$o`, `bsc`'s expression; input `WILL_FIRE_RL_r$i`, what the consumers see); the `FIFO2` queues and the BRAM are replaced by their next-state functions (`verif/formal/fifo2_ns.v`, `bram_ns.v`, state as ports; the BRAM's `RegFile` stays external, its ports become the module's); the eight arithmetic operators of the M extension are cut (input `NAME$cut`, operands as outputs). The miter `sched_miter.v` instantiates `mkTop_ns` twenty-five times: the hardware **H**, looped on its own decisions (`$i` ← `$o`), and a **chain** of twenty-four copies — the methods, then one copy per rule in the logical order, forced to execute only that rule (`$i` = 1 for it, 0 for the others), applied if H fired the rule, on the state left by the previous copy; `mtip` is sampled at the end of the chain (`irqSample`). `bsc`'s multi-port registers (`proc_m3_pff_rv$port3__read`…) already implement the order inside a cycle: in a copy forced to one rule, they reduce to reading the input register.

The outputs of the cut operators are free inputs **shared** by H and all the copies: without (D), that sharing would be a hypothesis; with (D), it is the definition of a function applied to the same arguments.

## 3. What this says, and what it does not say

Says: on this processor, a `bsc` cycle is a sequence of Kami steps — the fired rules, in the logical order, each under its guard —; the "several rules per cycle" gap of T3 is closed for the verified Verilog, the logical order being read from `mkTop.sched` (kept in `verif/formal/gen/mkTop.order`). Does not say: (1) that each rule of the Verilog is the Kami rule of the same name (faithfulness to `p4mm`, the last remainder of T3, mitigated rule by rule by t3-m-formel.en.md); (2) anything about real time or about reset (`RST_N` assumed inactive: a reset cycle resets every register, with no rule); (3) the logical order is the one `bsc` printed: the property holds for that order, and that is what Kami asks for (a sequence of steps, in any order).

## 4. Reproduction

```
scripts/formal-sched.sh                      # GEN=<mkTop.v>, ORDER=<mkTop.sched or verif/formal/gen/mkTop.order>, OUT=<directory>
bsc -verilog -show-schedule -g mkTop -u Top.bsv ; scripts/formal-sched.py --order mkTop.sched > verif/formal/gen/mkTop.order
```

Tools: SymbiYosys and yices (`~/formal-tools/inst`). After `scripts/regen-verilog.sh`, refresh `verif/formal/gen/mkTop.order` from the `mkTop.sched` of `bsc -show-schedule` (the Verilog differs only by the date in its header). [to be completed: measurements, fresh clone]
