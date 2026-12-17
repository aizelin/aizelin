# Ed25519 secure boot — scoping (2026-11-26)

[Français](secure-boot-bedrock2-cadrage.md) · **English**

Roadmap project 6: a boot that loads the kernel only if the image's Ed25519 signature verifies, with the verifier running on Aizelin. Scoping only: no proof, no installation. Items marked "to confirm" come from a web search with no decisive result.

## 1. What must be proved
- **Existing.** `KReset.system_from_reset`: from reset (pc 0, M mode), memory = bytes of the `.hex` image (`img_mem`), `boot.s` then the kernel run, for as many phases as wanted (`Live imgP n`). `KHw.hw_system` carries it to `p4mm`. The image is a given: the theorem does not say where it comes from.
- **Target statement.** For any `blob` placed in load memory (a zone outside the proved image): if `verify(pk, blob.msg, blob.sig)` holds, execution from reset reaches the state of `system_from_reset` for the image carried by `blob.msg`; otherwise the verifier halts (refusal state, bounded pc) without having jumped to `blob` or written outside its zone.
- **Three obligations.** (1) Functional: the verifier's machine code computes the RFC 8032 specification's `verify` (SHA-512, Curve25519 arithmetic, decoding, group equation). (2) Jump safety: the jump to the kernel happens only on the "true" branch. (3) Composition: memory at the jump is the image of `system_from_reset` (copy or in-place load, byte for byte), with the registers and CSRs it assumes (`hw_okM`, defined registers).
- **Out of scope.** Public-key authenticity (burned into the stage-0 image, hence into the proved bytes); rollback; revocation; side channels (§4). Stage 0 is the first code executed: it replaces `boot.s` as entry point and serves as the software root of trust.

## 2. State of the art and tools
| Piece | Existing | Fit with Aizelin |
|---|---|---|
| Field arithmetic 2^255−19 | Fiat Cryptography (MIT-PLV): generator proved in Rocq, C or bedrock2 output (README: bedrock2 C backend, `make bedrock2-files` target); used in BoringSSL and curve25519-dalek's fiat fork | bedrock2 output: same language and same compiler (`compiler_correct_wp`) as the kernel, no CompCert. Rocq version supported by the current branch: **to confirm** (the README found requires Coq ≥ 8.13); this repository pins Rocq 9.2.0, OCaml 4.14.2, bedrock2 `f3d6551` (`env/versions.env`) |
| Edwards curve, Ed25519 | Fiat Crypto formalizes Edwards curves and an RFC 8032 specification (from memory, **to confirm**); no complete proved executable `verify` found | To write in bedrock2 (addition, doubling, double-base multiplication, point decoding, comparison) and prove against the specification |
| SHA-512 | No Rocq/VST proof of SHA-512 found (VST: SHA-256, HMAC); HACL* (F*) verifies SHA-512 and Ed25519, outside Rocq | To write in bedrock2 and prove against a FIPS 180-4 specification written in Rocq; HACL* only provides test vectors |
| Verified RISC-V boot | OpenTitan (RSA, Dafny/Vale); Ed25519 + bedrock2 + proved processor: nothing found | Open niche |

Two routes for the code. **(A)** C compiled by CompCert 3.18: needs the T8 bridge for any proved value, and T8 is not closed (ten axioms). **(B)** bedrock2 end to end, compiled by `compiler_correct_wp` like the kernel: the only route that keeps the theorem free of new axioms. Recommendation: B; Fiat Crypto only produces the field arithmetic (bedrock2 output).
Cross-tests (RFC 8032 vectors, corrupted signatures, comparison with `ed25519-dalek` and HACL*) run without proof, on `SpecExec` and Verilator.

## 3. Milestones (working days; total 4–6 weeks)
| # | Milestone | Days |
|---|---|---|
| 0 | `aizelin-secure-boot` repository, Aizelin tag pin, reproduction CI, size measurement, route A/B choice | 2 |
| 1 | Rocq specification of `verify` (RFC 8032: SHA-512, field, Edwards, decoding), cross-checked with RFC vectors | 4–5 |
| 2 | SHA-512 in bedrock2, proved against the specification | 4–5 |
| 3 | Field arithmetic: Fiat output (bedrock2) adapted to RV32IM (no native 64-bit), linked to the specification | 4–6 |
| 4 | Edwards points, double-base multiplication, decoding, reduction mod ℓ, proof against the specification | 6–8 |
| 5 | Complete `verify` in bedrock2, functional correctness, cross-tests | 3–4 |
| 6 | Stage 0: `boot0.s`, memory plan (key, signature, image), guarded jump, jump-safety proof | 3–4 |
| 7 | Composition with `system_from_reset` and the real image; `Print Assumptions`; fresh clone | 4–6 |
| 8 | RTL co-simulation (Verilator, cycle count), `tcb.md`, documentation | 2–3 |

Total 32–43 days, 4–6 weeks with parallel sessions. Parallelizable: 1, 2, 3; 4 waits for 3; 6 waits for milestone 1's statement. Decision point after milestone 3: are size and speed within budget?

## 4. Risks
- **Memory size.** RAM is 32 KiB; kernel, programs and stacks already occupy up to 0x8000 at N = 3 ([n-processus-cadrage.en.md](n-processus-cadrage.en.md)). SHA-512 + Ed25519 in RV32IM: on the order of 10 to 20 KiB of code (unmeasured estimate) plus tables. There is no ROM: stage 0 is part of the reset memory image. Options: a stage 0 that overlays then yields to the kernel, or a larger RAM (touches T6 and `system.v`, hence proofs). To settle at milestone 0 by measuring the Fiat output and a first unproved version.
- **Loading.** The boot theorem assumes the image is present at reset. Copying from an external medium (UART, flash) is outside the proved hardware model: extend T6 (peripherals) or name the gap in `tcb.md`.
- **Proofs on large memories.** `vm_compute` and unification on 32,768-byte maps already overflow: image checking stays structural (model: `KImageHex*`).
- **Speed.** Core at 5.8 MHz (FPGA), 7.3 MHz (ASIC typical). A double-base multiplication costs on the order of 10^7 to 10^8 cycles (estimate), i.e. several seconds of boot; to measure in simulation.
- **Constant time.** `verify` has no secret (key, signature, message are public): constant time is not required for verification. It would be for signing (out of scope). Project 17 (pipeline non-interference) stays independent.
- **Axioms.** Route B: none beyond the three standard ones (`propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`). Route A: inherits T8. Fiat Crypto as a library: `Print Assumptions` on each reused lemma.
- **Trust.** The `verify` specification written here is believed to match RFC 8032 (cross-checked by vectors, as T2 does for the ISA). A Fiat Crypto branch incompatible with Rocq 9.2 would force a commit pin or a port.

## 5. `aizelin-secure-boot` repository (proposed)
```
aizelin-secure-boot/
  README.md, README.en.md        status, statement, limits
  AIZELIN_TAG                    pinned tag of aizelin/aizelin-riscv
  env/versions.env               Rocq, OCaml, Fiat Crypto (commit), taken from Aizelin
  deps/aizelin/                  submodule at the tag
  deps/fiat-crypto/              submodule at the commit
  spec/                          Ed25519.v, Sha512.v (RFC 8032, FIPS 180-4), vectors
  src/boot0/                     boot0.s, memory plan, public key
  src/verify/                    sha512, field, edwards, verify (bedrock2)
  proofs/                        correctness, ComposeBoot.v (link with KReset)
  tools/                         sign.py, mk-signed-image.py, cross-tests
  scripts/                       build, fresh-clone reproduction, check-docs
  docs/                          tcb-boot.md, etat.md (bilingual)
```
Aizelin is not modified from this repository: if composition requires changing the image or the kernel (RAM size, entry point), that change goes into `aizelin/aizelin-riscv` and the tag moves forward.

Sources: [Fiat Crypto README](https://github.com/mit-plv/fiat-crypto/blob/50cfe5014c6608955358cc56578a37c993d718ee/README.md), [HACL*](https://github.com/project-everest/hacl-star), [Rocq 9.2.0](https://rocq-prover.org/changelog/2026-03-30-rocq-9.2.0).

## 6. Open points after milestone 3 (2026-11-27)
- **One bedrock2 tree for SHA-512 and the field.** The SHA-512 proofs (milestone 2) are compiled against Aizelin's patched bedrock2 (`~/risc-v/deps/bedrock2`); the field proofs (milestone 3) against an unpatched bedrock2 of the same source (`f3d6551`) built inside the fiat-crypto tree (`~/sb3/fiat`). Their terms do not mix while the two trees differ: milestone 4 must rebuild fiat-crypto (`Field25519`, `AdditionChains`) against Aizelin's tree, or the reverse, before assembling the `functions` table of `verify`. Do not point fiat's `rupicola/bedrock2` at Aizelin's tree through a symlink: fiat's `make` rebuilds it in place (incident of 2026-11-27).
- **Size.** The field alone is 18,600 bytes in RV32IM (16,732 without `carry_add` and `carry_sub`); SHA-512 is 4,476 bytes. These sizes are kept for now; reduction (dropping `carry_*`, sharing or unrolling `mul`/`square` less, 7,112 and 4,160 bytes) is decided once the whole of `verify` is measured, against the 32 KiB RAM and the memory map of milestone 6.
- Details: `aizelin-secure-boot/docs/field25519.md`.
