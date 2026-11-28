# N processes — relay variant (producer → relay → consumer)

[Français](n-processus-relais.md) · **English**

Follows the [scoping](n-processus-cadrage.en.md) (§4: "a relay comes next, separately"). The third process no longer only yields: it carries the message from the producer to the consumer.

## Design
- **No new queue or table.** The two existing endpoints change roles: endpoint 0 = producer (domain 0) → relay (domain 2), endpoint 1 = relay → consumer (domain 1). Tables `TSRC = [0, 2]`, `TDST = [2, 1]` (instead of `[0, 1]`, `[1, 0]`).
- **Producer unchanged.** The consumer receives on endpoint 1: `sw/user/consumer-relais.c`, compiled by CompCert, differs from the current binary by one instruction only (0x3028: `li a0,0` → `li a0,1`), checked by `relais-step0.sh` (`consumer.diff`).
- **Relay in assembly, memory-free** (`sw/user/relay.s`, 10 instructions at 0x1C00): `recv(0)` with the 0xFFFFFFFF sentinel in a1, then `send(1, a1)` if a message arrived. No stack, no load, no store: process 2's PMP (`cfgP2`, R-X on [0x1C00, 0x1E00)) and the empty `OwnSt cfgP2` still hold. Two `ecall` sites (0x1C0C, 0x1C20), resume points 0x1C10 and 0x1C24.
- **Throughput.** Every `ecall` gives the CPU away. The producer supplies one character every two of its turns (`send`, `yield`), the consumer reads one every two turns (`recv`, `yield`). The relay has no `yield`: a `recv` on an empty queue acts as one, so it also moves one character every two turns. A first version with `yield` (three turns per character) filled queue 0 (capacity 4): refused sends, lost characters (check D failed).

## Step 0: checks without proof (`scripts/relais-step0.sh`)
Compiles `consumer.c` and `consumer-relais.c` (`build-user.sh`, `PROGS`), assembles the relay, builds the image with `mk-image.py --relais` from the three-process `KImageWords.v` (the consumer region must hold the current binary), then:
- `nproc-check.py --relais` (interpreter, 600,000 instructions): A (static PMP, 0 discrepancies for the three processes), B (no memory access by the relay; all accesses within their process's region), C (round robin 0, 1, 2 over 1,984 `ecall`s), D (329 characters, repeated message), R (the producer only sends on 0, the consumer only receives on 1, the relay receives on 0 and only sends on 1; its 330 sends are the message in order): OK.
- `nproc-sim.sh` (Verilator, `isa-conf2` RTL, 3 M cycles): 456 characters, "Hello from CompCert" repeated with no discrepancy (490 with the idle loop).

## For the proofs (next steps)
1. Image: regenerate `KImageWords.v` (`hex-to-coq.py`), consumer and process 2 segments in `KImageHex`/`KImageHex2`, `TSRC`/`TDST` tables in `KImageStat`, process 2 code length (10 words instead of 5).
2. Relay `UT` (replaces `KernelUIdle`): two stop points, the value received in a1 is arbitrary (`beq` on the sentinel); no memory rule.
3. Consumer `UT`: one immediate changes (`a0 = 1`), the `KernelUCons*` proofs replay on the new binary.
4. Output (`KOut`): the character goes through two queues; the automaton and the measure `mu` track queue 0 then queue 1, and the relay becomes a phase with an action (`Recv 0`, `Send 1`).
5. T8: the consumer receives on endpoint 1 (`T8ConsMsg*`), `T8MsgQueue.phase2_mbox0` no longer holds (the relay drains queue 0).
6. Isolation (`KIsoMem`, `KHwIso`, `KHwNI`): unchanged on memory (the relay stores nothing); non-interference must allow the policy's 0 → 2 → 1 flow.

## Resumption (proofs: nothing compiled yet)
Inventory taken on `baaf9d1` (process 2 = `idle_prog`, 5 words); build base: `~/main-neuf` on pc2 (processor built, `KernelUIdle*.vo` present), compiling modified files with an extra `-Q <dir> processor`.
- **Relay words** (`relay_words`, 10): `0xfff00593 0x00000513 0x00200893 0x00000073 0xfff00293 0xfe5586e3 0x00100513 0x00100893 0x00000073 0xfddff06f`; `Addi 11 0 (-1)`, `Addi 10 0 0`, `Addi 17 0 2`, `Ecall`, `Addi 5 0 (-1)`, `Beq 11 5 (-20)`, `Addi 10 0 1`, `Addi 17 0 1`, `Ecall`, `Jal 0 (-36)`.
- **To change for the image** (5 → 10 words, code end 0x1C14 → 0x1C28): `KernelProgs` (`idle_prog`, `idle_words`), `KernelUProd:268` (`XAt xa 0x1C00 5`), `KImageMem` (`len_idle`), `KImageEx` (7168..7188 → 7208, 5 occurrences), `KHwIrq:47`, `KImageHex` (0x1C14 segments, lines 105, 332, 403), `KImageHex2`, `KImageLayout`, `KChain2:85`, `KChain8` (`Hlen`), `KSafeImg`, `KImageWords.v` (regenerated from `relais-step0`), `mk-priv-bridge.sh` if a new file.
- **Relay `UT`** (replaces `KernelUIdle`/`N`, `iphase_*`): start 0x1C00 → `ecall` 0x1C0C with `a7 = 2`, `a0 = 0`, `a1 = -1`; resume 0x1C10: `a1 = -1` (beq taken) → start, else `ecall` 0x1C20 with `a7 = 1`, `a0 = 1`, `a1` unchanged; resume 0x1C24: `j` → start. Tools: `UT_beq_taken`/`UT_beq_not` (model: `cphase_after_recv`, `KernelUCons`), empty `OwnSt cfgP2` unchanged.
- **Follow-ups in `KernelUSys`**: `USt3` (0x1C00, 0x1C10, 0x1C24), `TrapSite` (0x1C0C recv, 0x1C20 send), `user_UT`, `KernelUSysN`, `KernelUSysR` (`iphase_*`, lines 368–507), `KOut` (GB/GD/GF: resumes 0x1C00/0x1C10/0x1C24, the relay becomes a phase with an action: 6 → about 8 phases; measure `mu`).
- Neither lot (image, `UT`) is finished: they only compile together (changing `idle_prog` breaks `KernelUSys` until `iphase_*` is rewritten).
