# Ed25519 + SHA-512 secure boot — scoping (2026-11-26)

[Français](secure-boot-cadrage.md) · **English** — translation of the French document, which remains the reference.

Project 12 (the Ed25519-only bedrock2 scoping: [secure-boot-bedrock2-cadrage.en.md](secure-boot-bedrock2-cadrage.en.md)). Scoping only: no proof or code touched. Surveyed on `main` (baaf9d1), in the WSL clone `~/iso-clone-fc856d8/deps/bedrock2` and the repository; nothing downloaded.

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

## 4. Steps (working days; parallel sub-sessions ≈ ×0.6)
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
