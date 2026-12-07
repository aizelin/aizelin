# Milestone 6b — state (2026-12-07)

[Français](j6b-etat.md) · **English**

Branch `j6b` (worktree `D:\<racine>\RISC-V-j6b`), cut from `irq-phase2` (d7f3212). Plan: [j6b-cadrage.en.md](j6b-cadrage.en.md).

## Done
- Design review (scoping): "xaddrs" is the hardware window `kamiXAddrs`, `xs_img2` stays < 0x3100 ⇒ reading point no. 1 needs no new proof; the `mret` to hook is at `0xE4` (stub `0xD8`), not `0x58`.
- Point B, first part: SymbiYosys task `ram_prove14` (`verif/formal/system.sby`, `LGSZW = 14`) **PASS** (WSL, `~/j6b-formal`, bedrock2 from `~/irq-neuf-r`).
- Points 1 and 2 (2026-12-07): `patches/bedrock2/0010` (`LGSZW = 14`, wired into `j0-build.sh`); `top_compose.v` at `0x10000`; full `formal-system.sh` **PASS** (incl. `full_prove`, `ram_prove14`) on a private bedrock2 `~/j6b-bed`; `IADDR=14 regen-verilog.sh` done (private root `~/j6b-regen`, `SIMPLEBRAM_SRC` variable added) and `verif/formal/gen` refreshed; `gen-t6/SysMem_16.bsv` derived from `SysMem_15` by constants (`t6-param.py` checks 15 and 16). The T6 miter stays at 2^8 and 2^9: the deployed size is only checked structurally. `KSysExtr.sysMemZ` (2^15 window) untouched: with C/D, then reprint via `t6-gen.sh`.
- E (2026-12-07): **no Rocq change.** `boot_stub` is already at `0xD8` with the `mret` at `0xE4`, and `KernelBoot`/`KReset` do not depend on the memory size. Replacing the `mret` with `jal x0, boot0` changes the final state of `boot_correct` (`StRet` becomes the entry of `boot0`) and breaks `boot_RT`, `KResetN` and the T8 consumers; `boot0` does not exist yet: do it in milestone 7 with the composition at `mret`.
- C **blocked**: the bedrock2 theorem (`KamiPrivEnd`, `KamiHwSim`, `KamiHwProg`, `KamiProgress`, `KamiRiscv`, `KamiRiscvStep`) requires `Hkmem1 : 2 + instrMemSizeLg < memSizeLg`; with `14 16`, `16 < 16` is false (the scoping missed it: `Hm1Q`/`Hm1` are no longer provable). Its only real use is `pgm_init_not_mmio` (address < 2^(2+i) then `Z.pow_lt_mono_r`), which goes through with `<=` (`Z.pow_le_mono_r`): a bedrock2 patch `0011` weakening `Hkmem1` to `2 + i <= m` in those six files is needed. Outside my scope (`patches/bedrock2`); the `12 15` → `14 16` substitution (17 files of `proofs/kernel`, `KSysExtr.sysMemZ`) is not committed: it only compiles with that patch and `img_vec 16` (point D).
- Patch `patches/bedrock2/0011` **complete** (396edc1): `Hkmem1` as `2 + i <= m` in `Consistency` (`Hkmem`, `fetch_ok`: this was the cause of the `eval_kami_fetch` failure, `lia` no longer proved the bound), `KamiHwProg`, `KamiHwSim`, `KamiPrivEnd`, `KamiProgress`, `KamiRiscv`, `KamiRiscvStep` (`Z.lt_le_trans` where a strict chain was used); wired into `j0-build.sh`. On the private tree `~/j6b-bed2`: `make -j6 -k processor` and `make -k end2end` EXIT 0 (logs `~/j6b-bed2-build.log`, `~/j6b-bed2-e2e.log`).
- C (mechanical substitution, committed uncompiled): `12 15` → `14 16` in 17 files of `proofs/kernel`, `Hi1/Hi2/Hm1..3` (`Hm1 : 2 + 14 <= 16`, `Hm3 : 16 <= 16`), `xs_img2_kami` at 65536, `KSysDev.ammioD` and `KSysExtr.sysMemZ` at 16, `t6-gen.sh` at `sysMemZ:16`. **Does not compile until** the full patch 0011 and D: `KHwMem.img_vec 15` (to 16), 65536-byte `img_bytes` (`KImageWords`: 16384 words), the `32768` bounds in `KImage*`/`KHwMem`. `t6-gen.sh --update` not run.

## Next step
1. D (64 KiB image: `img_vec 16`, `KImageWords` 16384 words, 32768 bounds) so that C compiles (64 KiB image), F, G; `KSysExtr.sysMemZ` to 16, `t6-gen.sh --update`. E deferred to milestone 7.

- Not rerun at `IADDR=14`: `bram_ns.v` (10-bit index) and the sched/NI/fid-miter tasks (`formal-sched*.sh`, `formal-ni.sh`, `fid-miter.sh`); `formal-system.sh` RAPIDE and `formal-t6.sh` (2^8, 2^9) pass.

## Pitfalls
- `formal-system.sh` needs `FORMAL_TOOLS=~/oss-cad-suite`, `B=` a built bedrock2 tree, and a copy of `scripts`, `verif`, `hw` (the script looks for `hw/rtl/clint.v`); under git-bash, put `MSYS_NO_PATHCONV=1` before `wsl`.
- bedrock2 tree copied outside the repo: submodule `.git` broken; use `SIMPLEBRAM_SRC=<SimpleBRAM.bsv>` for `regen-verilog.sh`.
- `KamiCsr`/`KamiPrivGlue`/`DecodeValid` contain `bitSlice w 12 15`: do not confuse with the Kami instances `12 15`.
