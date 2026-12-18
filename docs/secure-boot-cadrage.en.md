# Ed25519 + SHA-512 secure boot — scoping (2026-11-26)

[Français](secure-boot-cadrage.md) · **English** — translation of the French document, which remains the reference.

Project 12 (the Ed25519-only bedrock2 scoping: [secure-boot-bedrock2-cadrage.en.md](secure-boot-bedrock2-cadrage.en.md)). Scoping only: no proof or code touched. Surveyed on `main` (e166233), in the WSL clone `~/iso-clone-e3bcde4/deps/bedrock2` and the repository; nothing downloaded.

## 1. What exists
- bedrock2 (submodule): `bedrock2Examples` has `chacha20`, `cswap`, `ct`, `full_add/sub/mul`, `u320_add`, `memequal`, `kyberslash`, but **neither SHA-256/512 nor Ed25519**. `fiat-crypto-bedrock2` is not in the repository. From the author's memory, not checked offline: it provides Curve25519 field arithmetic in bedrock2 and X25519, not Ed25519 verification (Edwards arithmetic, SHA-512, point decoding).
- opam, switch `riscv-verified`: Rocq 9.2, no `fiat-crypto` (`fiat-p256` and `mirage-crypto-ec` exist only in the default switch, in OCaml, outside any proof).
- Aizelin: user programs in C compiled by CompCert (`build-user.sh`, `-fno-fpu`), kernel and final theorems at N = 3, per-process PMP, code immutable in U mode (C4c), 32 KiB of RAM.

## 2. Proposed layout
- Public key (32 bytes): a constant of the verifier's R-X segment, hence in `KImageWords.v` and in the theorem. Signature (64 bytes): at the head of the payload, same R-X region.
- Verifier: a user process (own code and stack, RW only on its single verdict word at a fixed address) that hashes the payload, checks the signature and writes the word `OK`.
- Gate: the payload's PMP routine (`KernelPmpSnip`, 15 words, already proved) reads the verdict word and grants X on the payload only if it equals `OK`. Otherwise the fetch faults (cause 1/12, already handled). The kernel does not change.
- Immutability: nobody writes a process's code in U mode (isolation already proved), so the verdict on the reset bytes holds for the executed bytes.

## 3. Target theorem
From reset, for every time `t`: if the hardware executes in U mode an instruction at an address of the payload, then the verdict word was `OK`, written by the verifier, and `Ed25519.verify(pk, sig, payload_bytes)` = true, for the RFC 8032 specification written in Rocq. “Unsigned code is never executed”. It does **not** say the signature is unforgeable (cryptographic assumption, outside the proof) nor that the key has not leaked.

## 4. Steps (working days; parallel parallel workstreams ≈ ×0.6)
1. No proof: verifier in C (SHA-512 on word pairs, Ed25519 by double-and-add), compiled by CompCert, compared with `openssl pkeyutl` (valid signatures, one per altered byte) in `image-emu.py` and Verilator; gate in assembly in the routine. 5–8 d.
2. Minimal scope (see §6): gate + pinned digest, theorem “payload executed ⇒ verdict OK”: 10–15 d.
3. SHA-512 in bedrock2 with a proof against the FIPS 180-4 specification in Rocq: 15–25 d.
4. Field 2²⁵⁵−19 arithmetic and Edwards curve in bedrock2, link to the curve specification: 40–80 d; whether Fiat Crypto's work is reusable remains to be established.
5. Chaining with `hw_system`, `tcb.md`, fresh-clone verification: 8–12 d.
Total, full proof: 80–140 d, i.e. 4–7 months. Only step 1 is certain.

## 5. Risks
- **Main: the proof of Ed25519 verification** (step 4) has no starting point in the repository nor, to my knowledge, in bedrock2: it is a research project in itself.
- RAM: a 10–20 KiB verifier (code, constants, arithmetic stack) does not fit in 32 KiB with the two current programs: a dedicated image without producer/consumer, or a larger RAM (T6, `system.v`), is needed.
- Three processes used up (N = 3): verifier + payload + idle (or N = 4: redo the “identity by table” step).
- Time: without a precomputed table, tens of millions of cycles at 7.3 MHz (ASIC); harmless at boot.

## 6. What is tested without proof, and recommended start
Tests: all of step 1 (RFC 8032 vectors and `openssl` signatures, tampered payload refused, fetch fault observed in the RTL), without touching Rocq.
Start: **pin the SHA-512 digest** of the payload in the image (no signature), verifier + gate, theorem “payload executed ⇒ the computed hash equals the pinned digest”, SHA-512 proved against FIPS 180-4. This fixes the architecture (gate, verdict, immutability) and the cost of the hash proof; Ed25519 comes after, only if the curve verification is judged within reach.

## 7. Result of step 1, SHA-512 (no proof)
- `sw/sha512/`: libc-free C SHA-512 on pairs of 32-bit words, compiled by CompCert (`-O1 -fno-fpu`, the float/gp/tp guards of `build-user.sh` replayed); pinned digest in rodata (`pinned`), verdict written at 0x3FF0 and to the port.
- `scripts/sha512-test.sh` + `sha512-emu.py` (the `image-emu.py` interpreter): 17 cases pass, including the three FIPS 180-4 vectors (“abc”, empty, 112 bytes) and block boundaries; a digest or payload altered by one bit is refused.
- Size: 2,608 bytes (code 1,768 + constants 768, of which 640 for `K`); stack ≈ 1.2 KiB (state, 160 schedule words, 256-byte buffer). Fits a 4 KiB partition.
- Cost: ≈ 14,900 instructions per 128-byte block (15.6 k for the empty string, 466,776 for 4 KiB, ≈ 114 per byte); cycle bound ×9 (a retirement at least every 9 cycles, T14): ≈ 134 k cycles per block, i.e. 18 ms at 7.3 MHz. Not measured in Verilator (no dedicated image built), not integrated into the image or the gate.

## 8. Test image with a gate (no proof)
- `scripts/boot-porte-test.sh`: the §7 verifier compiled with `-DGATE` (`sw/sha512/`) + a test payload (`sw/boot-porte/`, 124 bytes, prints "Hello payload"). The verifier writes `Y`/`N` to the port; if the hash equals the pinned digest it jumps to `DESC[0]`, otherwise it halts (`for (;;)`). Not the production image.
- Layout (32 KiB RAM): verifier and constants 0x0000–0x0FFF (2,584 bytes), payload 0x2000–0x2FFF, stack below 0x3F00, descriptor 0x3F00, computed digest 0x3F80, verdict 0x3FF0. **The payload must sit below 0x4000**: the RTL instruction memory (2¹² words) maps any higher fetch back to 0x0000 (a first payload at 0x4000 restarted the verifier; found in Verilator, invisible to the interpreter).
- Interpreter (`boot-porte-emu.py`): valid payload → `Y` then its message; 125 tamperings (each payload byte changed by one bit, digest changed) → `N` alone, **no pc inside the payload at any step**.
- Verilator (`nproc-sim.sh` on `…/hex/valide` and `…/falsifiee`, 400,000 cycles): valid → `YHello payload`; tampered (one bit) → `N` alone. The bench only observes the port: payload non-execution there rests on its message being absent, not on a retirement trace.
- Cost: 30,889 instructions before the jump (124 bytes: 2 blocks; ≈ 15 k per block), 9 cycles/instruction bound: 278 k cycles; measured in RTL: `Y` at cycle 86,263 (≈ 2.8 cycles/instruction), ≈ 12 ms at 7.3 MHz.

## 9. Scoping the proof "payload executed ⇒ hash = digest" (scoping only, no code or proof touched)
**Target statement (P).** For the gate image `I` (verifier `V`, digest `H0` in its rodata, payload at 0x2000, §8): in any execution from reset, if the pc reaches the payload zone, then at the first such step `t0`, `SHA512_spec(payload bytes in memory at t0) = H0`, the payload not having been written between the hash computation and `t0`. The first step suffices: after the jump the payload does as it pleases.

**Obligations.**
1. *Specification.* `SHA512_spec` in Rocq after FIPS 180-4 (padding, 80 rounds, `K` constants), on byte lists, cross-checked by the three vectors of §7. To be written; nothing reusable found (no SHA-512 proof in Rocq, see the Ed25519 scoping).
2. *Functional correctness of the machine code*: when the verifier exits, the 64 bytes at 0x3F80 equal `SHA512_spec` of the payload. This is most of the work (64-bit arithmetic on 32-bit word pairs, loops with invariants, 1,768 bytes of code). Three routes: (A) the current CompCert binary: needs the T8 bridge, not closed (ten axioms) and to be redone for this binary; (B) rewrite in bedrock2, compiled by `compiler_correct_wp` like the kernel: no new axiom, recommended; (C) hand-written assembly proved directly against riscv-coq (like `boot.s`): same guarantee, more work per instruction. The CompCert binary of §7–8 then serves only as a test witness.
3. *Jump safety*: the only path to the payload is the gate's indirect jump, guarded by `diff == 0`, and `diff == 0` ⇔ the 64 computed bytes equal those of `H0`. To prove on the machine code: no other indirect jump, return or function pointer leads there (today checked by simulation only: 125 tamperings, §8).
4. *Immutability (TOCTOU)*: between the end of hashing and the jump the payload is unchanged. It must be shown that `V`'s writes stay in the stack, buffer, 0x3F80 and 0x3FF0 (in M-mode there is no PMP: an address proof, stack overflow included), that no interrupt is taken (power-on: `mstatus.MIE` = 0, `hw_ok`) and that no other writer touches RAM (only the core writes on the `system.v` bus, verified by T6).
5. *Theorem level.* `hw_system` and `system_from_reset` are about the kernel image (`imgP`), not `I`: they do not transfer as they are. First check whether `kamiStep_priv_sound` (processor ⇒ privileged specification) and `exec_step` (`SpecExec.v`) apply to any image: if so, P is stated on the ISA specification then carried to the pipelined processor; otherwise these statements must be generalised. No liveness: P does not say the payload is reached, only what holds if it is (the bound of §8 comes from T14, 9 cycles per retirement).
6. *Kernel integration*: if the payload is the kernel image, the state of `system_from_reset` is needed at its entry; but `V` occupies 0x0000, where the kernel wants its reset code (`boot.s`). Copy to 0x0000 or overlay: not decided, touches the image layout and `KImageWords.v`.

**What P does not say.** That the payload is authentic (the digest comes from the maker and sits in the proved bytes); that no other payload has the same hash (SHA-512 collision resistance: cryptographic assumption, outside the proof); anything about the payload's execution; timing.

**Milestones (days, route B).** (1) FIPS specification + vectors: 3–4; (2) SHA-512 in bedrock2 and functional correctness: 12–18; (3) gate, jump safety and immutability on the compiled binary: 5–8; (4) theorem level and composition with reset: 4–8; (5) `Print Assumptions`, `tcb.md`, fresh clone: 3–4. Total 27–42 d (unmeasured estimate), to compare with step 3 of the Ed25519 scoping. Decision point after (1)–(2): does the bedrock2 code fit in 4 KiB and the cycle bound of §7?
