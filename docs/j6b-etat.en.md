# Milestone 6b — state (2026-12-07)

[Français](j6b-etat.md) · **English**

Branch `j6b` (worktree `D:\<racine>\RISC-V-j6b`), cut from `irq-phase2` (d7f3212). Plan: [j6b-cadrage.en.md](j6b-cadrage.en.md).

## Done
- Design review (scoping): "xaddrs" is the hardware window `kamiXAddrs`, `xs_img2` stays < 0x3100 ⇒ reading point no. 1 needs no new proof; the `mret` to hook is at `0xE4` (stub `0xD8`), not `0x58`.
- Point B, first part: SymbiYosys task `ram_prove14` (`verif/formal/system.sby`, `LGSZW = 14`) **PASS** (WSL, `~/j6b-formal`, bedrock2 from `~/irq-neuf-r`).
- Points 1 and 2 (2026-12-07): `patches/bedrock2/0010` (`LGSZW = 14`, wired into `j0-build.sh`); `top_compose.v` at `0x10000`; full `formal-system.sh` **PASS** (incl. `full_prove`, `ram_prove14`) on a private bedrock2 `~/j6b-bed`; `IADDR=14 regen-verilog.sh` done (private root `~/j6b-regen`, `SIMPLEBRAM_SRC` variable added) and `verif/formal/gen` refreshed; `gen-t6/SysMem_16.bsv` derived from `SysMem_15` by constants (`t6-param.py` checks 15 and 16). The T6 miter stays at 2^8 and 2^9: the deployed size is only checked structurally. `KSysExtr.sysMemZ` (2^15 window) untouched: with C/D, then reprint via `t6-gen.sh`.

## Next step
1. E, C, D, F, G in that order (scoping §3); C/D: `KSysExtr.sysMemZ` to 16, `t6-gen.sh --update`.

## Pitfalls
- `formal-system.sh` needs `FORMAL_TOOLS=~/oss-cad-suite`, `B=` a built bedrock2 tree, and a copy of `scripts`, `verif`, `hw` (the script looks for `hw/rtl/clint.v`); under git-bash, put `MSYS_NO_PATHCONV=1` before `wsl`.
- bedrock2 tree copied outside the repo: submodule `.git` broken; use `SIMPLEBRAM_SRC=<SimpleBRAM.bsv>` for `regen-verilog.sh`.
- `KamiCsr`/`KamiPrivGlue`/`DecodeValid` contain `bitSlice w 12 15`: do not confuse with the Kami instances `12 15`.
