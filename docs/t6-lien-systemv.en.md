# T6 — mechanised link between `system.v` and the Kami model `sysMem`

[Français](t6-lien-systemv.md) · **English**

The safety theorem holds for `p4st ++ sysMem` (`KHwSys.hw_system_sys`, [tcb.en.md](tcb.en.md) T6); `sysMem` is a Kami model of what replaces `iom ++ mm` in the hardware. This document describes what ties it to the Verilog: the model is printed to Bluespec by Kami's printer, compiled by `bsc`, and a SymbiYosys miter compares it with `system.v` and the two `FIFO2` of `Top.bsv`. [t6-system-formel.en.md](t6-system-formel.en.md) describes the properties of the Verilog itself (RAM, CLINT, decoding, UART, queues).

## 1. What is established

For a 256-, 512- or 1024-byte memory (`LGSZW = 6`, `7` or `8` in `system.v`, RAM window of the same size in the model), every execution of the hardware — the real `system.v` (RAM, decoding, CLINT, serial transmitter, GPIO/SPI), two real `FIFO2` wired as in `mkTop.v`, any core that obeys `bsc`'s guards and the assumptions of §3 — decomposes, cycle by cycle, into steps of `sysMem`:

1. if the core takes a response out of `rss`: `deq_rsToProc`;
2. if `system.v` takes the head request out of `rqs`: `processLd` or `processSt` (take the request, `memOp`, put the response);
3. if the core puts a request: `enq_rqFromProc`;

and the model state after these steps is the hardware state: same queue contents (including the RAM response still on its way, which the model has already put), same memory (through an arbitrary byte `B`, as in `ram_props.v`), same external call `mmioExec` (exactly for the ten known registers, with the request as argument), same refusal of addresses outside the window and the registers (the model cannot relay, the hardware does not answer). The model's guards (queue not empty, not full, window) hold whenever the hardware acts. This is a step-by-step simulation, proved by induction (k = 3): `t6_prove`.

What this closes: the gap "the `sysMem` model is written by hand next to the Verilog". The model's Bluespec comes out of Kami's printer; `t6-bsv-glue.py` adjusts its presentation and, in the “shift” form (used by `formal-t6.sh`), rewrites the accesses to the memory vector, which §2 details and checks at 256 bytes only; the model's fidelity to the hardware is checked, not assumed. The choices of a single execution of the model (order of the three steps, relay in the retiring cycle) are the miter's; the model is nondeterministic, the hardware realises one execution.

## 2. Chain

```
KSysMem.sysMem --KSysExtr.sysMemX--> Rocq extraction --Kami's PP.ml (patches 0002, 0004)--> SysMem.bsv   (scripts/t6-gen.sh)
SysMem_<lg>.bsv --t6-bsv-glue.py--> SysMemG.bsv --bsc --> mkG.v --t6-ns.py--> mkG_ns.v                         (scripts/formal-t6.sh)
mkG_ns.v x3 + system.v + FIFO2.v + t6_top.v --formal-t6.py--> system_t6.v --SymbiYosys--> t6_prove
```

- `SysMem_<lg>.bsv` (frozen copies `verif/formal/gen-t6/`, checked by `t6-gen.sh`) is the printer's output: two two-slot `simpleFifo`, `mmWin` (memory, window, `mmioExec` call), the two relay rules.
- `t6-bsv-glue.py` only touches presentation: it drops the zero-width type of loads, names the byte extractions, gives the memory indices an explicit width, and turns the two relay rules into methods (so that `bsc` does not schedule them against the queue methods: the miter fixes the order of steps). `bsc` runs with `-aggressive-conditions`: without it, it demands the RAM branch's guard (`Assert`) even for a register. **Shift form** (`--shift`, used by `formal-t6.sh`): accesses to the memory vector, `update(v, i, x)` and `v[i]`, become shifts and masks of the packed vector (element 0 least significant), and the enumerated zero initialisation (`vec(8'h0, …)`) becomes `replicate(8'h0)`; `bsc` is about ten times faster (13 s, 39 s, 2 min at 256, 512, 1024 bytes; the original form: 1.5 min, 16 min). This is one more step of trust: `scripts/t6-equiv.sh` checks that the two forms have the same outputs for every state and input (a combinational miter of all outputs, ABC `iprove`, 36 s at 256 bytes; yices does not conclude), and that a mutated model is declared not equivalent. This check runs only at the first size of `formal-t6.sh` (256 bytes); at the other sizes the shift form is used without being compared to the original form, and ABC is not verified.
- `t6-ns.py` derives the next-state function from `mkG.v` (registers become inputs and outputs; the logic is `bsc`'s, word for word).
- `formal-t6.py` inserts into `system` (the real composed `system.v`, with the RAM exposing its bytes) the core `t6_top.v` and the miter `t6_link_props.v`.

## 3. Assumptions

On the core, all proved on the real `mkTop.v` by `full_prove` (`top_compose.v`):

- whenever `system.v` takes a request out, the model's responses minus the cycle's removal leave at most one element (room for the response);
- after a lost request (outside the window and the registers), no more puts or removals;
- no register request while a RAM response is on its way (already in `system_props.v`; one response port only).

**Window.** These assertions are proved with the real `system.v` at 64 KiB (`LGSZW = 14`, `f_is_ram`: address < `0x10000`; milestone 6b, bedrock2 patch 0010); the miter uses them with a window of 2^lg bytes. They do not transfer by a proof: with `LGSZW` set to 6, 7 and 8 (the `f_is_ram` window aligned), the induction of `full_prove` fails (trial of 2026-11-14, 17 s, tasks not kept) on “no non-RAM request while a RAM response is on its way”: the counterexample is the sequential load of the image, whose request at address `2^lg`, outside the window, follows RAM requests; it looks like a reachable state and was not pursued further. The miter at 256, 512 and 1,024 bytes therefore describes the memory link of an idealised core that satisfies these assumptions, not the complete system at those sizes; the uniformity argument of §5 goes from that link to 32 KiB, where the assumptions are proved of the real core. Assumed: that these assumptions, established at 32 KiB, are the right ones for the memory interface at the deployed size (the only one at which the real core satisfies them).

Outside the miter, as in [t6-system-formel.en.md](t6-system-formel.en.md) §1.7: queues empty at power-up. The wiring of the two queues in `t6_top.v` is that of `mkTop.v`: `formal-t6.sh` checks its lines in the generated Verilog.

## 4. Counter-proofs

The verified file also carries the own properties of the RAM, the CLINT, the serial transmitter and the decoding (`ram_props.v`, `clint_props.v`, `uart_props.v`, `system_props.v`): a mutant of any of them is refused by the same file. Seventeen mutants, each refuted (`expect fail`, `t6_mut.sby`):

- the pre-T13 RAM (`t6_ram_old`), a misaligned RAM read lane (`t6_lane`);
- the `FIFO2` whose second slot no longer slides (`t6_fifo`);
- for **each of the ten peripheral registers** (three GPIO, three SPI, four CLINT): the hardware decoding no longer recognises it (`t6_drop0` to `t6_drop9`); the model answers with a `mmioExec` call, the hardware with nothing: the miter fails;
- a register moved in the model (`t6_model`);
- the CLINT counting by two (`t6_clint`), the serial frame inverted (`t6_uart`, `DIV` 3 to stay within the bounded check), the lamp written with the wrong bit (`t6_gpio`).

The SPI's internal behaviour (shift register, clock) has no specification in the repository: only its decoding and its calls are compared. `t6_cover` reaches the seven compared cases. The mutants do not cover every assertion of the miter: not all have a mutant (sizes, order of steps, queue contents, tracked byte); they show that the miter is not vacuous on the RAM, the queues and each register, and run at the first size only.

## 5. What remains assumed

- **Size.** The miter is proved at 256, 512 and 1024 bytes of RAM (`LGSZW` 6, 7 and 8): induction in 4 min 41 s, 24 min and 2 h 08 (shift form; at 512 bytes, 17 min in the original form in a fresh clone), cover in 1 min 21 s at 512 bytes and 15 min at 1 KiB. The deployed size is 32 KiB: `bsc` exceeds 10 GB of memory for the model at that size (shift form, §2) and is killed; the solver time grows with the size. A size-independent proof is not mechanised (it would need `LGSZW` as a variable: a symbolic address width, which SymbiYosys cannot do). In its place, a uniformity argument:
  - *Hardware*: in `system.v`, the size enters only through `LGSZW`: length and address width of the RAM's four byte arrays (`SZW = 1 << LGSZW`, `addr_[i] = addr[LGSZW+1:2] + (rq_align > i)`), truncation of the address sent to the RAM (`mem_rq_addr[LGSZW+1:0]`), the window bound (`rq_addr_is_bram = (mem_rq_addr >> (2+LGSZW)) == 0`). The decoding of the ten registers, the CLINT, the serial transmitter, the `FIFO2` and the protocol do not depend on it.
  - *Model*: three constants of Kami's printout (length of the memory vector, its zero initialisation, the window bound); `scripts/t6-param.py` (run by `t6-gen.sh`) checks mechanically that the printouts at 2^8, 2^9, 2^10 and 2^15 bytes (`SysMem_15.bsv`: the deployed size) are identical up to these constants.
  - *Miter*: the width of the tracked byte `t6_B` (`LGSZW + 2` bits) and of the vectors tying the RAM to the model; no assertion, invariant or assumption names a size.
  - *Why the proof generalises*: a request reaches the memory only through its byte address, truncated to `LGSZW + 2` bits on both sides; the tracked byte `B` is arbitrary, and so are the other bytes (the proof reads them only through equality with the RAM); going from 2^n to 2^(n+1) bytes adds one bit to the same truncation computation, the same window comparison and the same array. That the proof goes through at 256, 512 and 1024 bytes with no change of text or invariant is an indication, not a proof, of uniformity; the RAM alone is proved at `LGSZW = 13` (`ram_prove13`).
  - Replacing the RAM and the model's memory by a single tracked byte (`anyconst` address) does not make the proof size-independent: what is compared, the index and window computation, concerns the 32-bit address and stays in the miter.
- **Size-independent proof: examined, not achievable here.** Three routes were examined. (1) *Symbolic width*: treating `LGSZW` as a variable needs address arithmetic of unfixed width; SymbiYosys and yices only have fixed-width vectors. (2) *Memory as an SMT array, hardware side*: possible and already done for the RAM alone at 32 KiB (`ram_prove13`: Yosys byte arrays stay SMT arrays, the cost does not depend on the size); on the model side, Kami and `bsc` make the memory a register of N bytes, an 8N-bit vector, which the miter must compare with the RAM: the cost depends on it. Reading it as an array would mean rewriting by hand the memory access of `mkG_ns.v`: replacing the extraction by a definition written here, the opposite of the goal. (3) *A single tracked byte (`anyconst`) on the hardware and the model side*: byte `B` is already tracked (`t6_B`), but what is compared is the computation that designates `B` from a 32-bit address (truncation to `LGSZW + 2` bits, window bound, relaying from one byte to the next by alignment); abstracting the memory to one byte takes this computation out of the comparison instead of proving it once for all sizes. Measured costs (induction proof, shift form): 4 min 41 s at 256 bytes, 24 min at 512, 2 h 08 at 1024 (a factor of about 5 per doubling, `bsc`'s memory for the model tripled per doubling: over 10 GB at 32 KiB); at this rate 32 KiB (five doublings beyond 1 KiB) would take hundreds of days. The generalisation therefore remains a written argument (above), not a proof. Measurement of 2026-11-14 on the second PC upgraded to 24 GB: `formal-t6.sh` at 32 KiB (`SIZES=15 MUT=0`, `6c2579c`, `bsc` untagged-g63665af): `bsc -verilog -aggressive-conditions … -g mkG -u SysMemG.bsv` reaches 23.9 GB resident memory in 3 min 16 s and is killed by the kernel; the deployed size stays out of reach by this route, even with 24 GB. Independent confirmation at 256 bytes on that second PC (OSS CAD Suite, yosys 0.70, 2026-11-13): proof and cover PASS, mutants refused.
- **Responses to stores.** The RAM answers a store with the last word read, `sysMem` with 0; the miter leaves this data out of the comparison. That the core ignores it is checked on the generated Verilog by `scripts/formal-ni.sh` (non-interference, 32 min): two copies of `mkTop.v`'s next-state function (the one of `formal-sched.py`), same inputs and registers except the head of `rss`, closed on their own rule decisions; all outputs (requests issued, guards, next states, the register-file write when enabled) are equal, and the relation "only the head of `rss` differs, and only if `rss` is empty or the core waits for a store" is preserved (a one-step check, hence inductive). The check assumes three state facts, each a proved assertion: H1 `pinit` ⇒ `f_inflight == stall` (`top_props.v:65`), H2 `rss$EMPTY_N == (f_rs_occ != 0)` and `rss$FULL_N == (f_rs_occ != 2)` (`top_props.v:48-49`), H3 `!EN_send_rs_put || f_pend != 0 || rqs$DEQ` (`top_props.v:28`, assertion of the composition with the real `system.v`: `top_compose.v:23`). They give, when the core awaits a store and `rss` is not empty: a single element in `rss`, nothing else in flight, hence no put from `system.v` that cycle. Not mechanised: that this single element is the response of the awaited request (one request in flight, queues in order). Counter-proof: a core whose stall bit depends on the data when `repSt` fires is refused (16 s).
- **Initial image.** The miter leaves the RAM's initial content arbitrary, the model taking the same one by definition of the correspondence; that the image loaded into the real RAM is the theorem's `memInit` (`KHwMem.img_vec`, bytes of the `program*.hex`) is not compared here.
- **Peripherals.** `mmioExec` stays an external call: the miter compares the call (existence, argument), not the value the registers return (proved by `system_props.v`, `clint_props.v`, `uart_props.v`).
- **Liveness.** Nothing on response time: the model relays in the retiring cycle, the hardware answers in the same cycle (register) or the next (RAM); order and content are compared, not latency beyond what `top_gap_props.v` bounds.
- **Nature of the proofs.** `t6_prove` is an unbounded induction (k = 3, base case of depth 3 from reset); `t6_cover` and the mutants are bounded checks (depth 10 and 12) by nature. The core is free: only what §3 imposes on it is assumed.
- **Tools.** Kami's printer (patches 0002/0004), `bsc`, Yosys and SymbiYosys are not verified; neither is the presentation of `t6-bsv-glue.py`.
- **`p4st`.** The link concerns the memory interface; that the core's Verilog is `p4st` remains T3.

## 6. Reproduction

```
scripts/t6-gen.sh               # built clone: reprints the model and compares it with verif/formal/gen-t6/SysMem_<lg>.bsv
scripts/formal-t6.sh            # bsc, miter, proof, cover and seventeen mutants; 256 and 512 bytes by default (`SIZES="8 9 10"` adds 1 KiB, `MUT=0` omits the mutants)
OUT=<dir> TASKS="full_prove" scripts/formal-system.sh   # the assumptions of §3 on the real mkTop.v
scripts/formal-ni.sh            # the core ignores the data of store responses (§5)
```

Tools: `~/formal-tools/inst` (SymbiYosys, yices, Yosys 0.33), `bsc` (`~/bsc-src/inst`), and for `t6-gen.sh` the built Rocq tree.
