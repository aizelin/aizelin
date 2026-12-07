# Milestone 6b — state (2026-12-07)

[Français](j6b-etat.md) · **English**

Branch `j6b` (worktree `D:\<racine>\RISC-V-j6b`), cut from `irq-phase2` (d7f3212). Plan: [j6b-cadrage.en.md](j6b-cadrage.en.md).

## Done
- Design review (scoping): "xaddrs" is the hardware window `kamiXAddrs`, `xs_img2` stays < 0x3100 ⇒ reading point no. 1 needs no new proof; the `mret` to hook is at `0xE4` (stub `0xD8`), not `0x58`.
- Point B, first part: SymbiYosys task `ram_prove14` (`verif/formal/system.sby`, `LGSZW = 14`) **PASS** (WSL, `~/j6b-formal`, bedrock2 from `~/irq-neuf-r`).

## Next step
1. `top_compose.v` l. 7: `f_is_ram < 0x8000` → `0x10000` and comments in `system_props.v`; needs a `system.v` with `LGSZW = 14`: the parameter is set in the bedrock2 tree (patch in `patches/bedrock2/` to write); rerun `full_prove` and `t6.sby` (`formal-t6.sh` at 2^16).
2. A: `IADDR=14 scripts/regen-verilog.sh`, then refresh `verif/formal/gen`.
3. E, C, D, F, G in that order (scoping §3).

## Pitfalls
- `formal-system.sh` needs `FORMAL_TOOLS=~/oss-cad-suite`, `B=` a built bedrock2 tree, and a copy of `scripts`, `verif`, `hw` (the script looks for `hw/rtl/clint.v`); under git-bash, put `MSYS_NO_PATHCONV=1` before `wsl`.
- `KamiCsr`/`KamiPrivGlue`/`DecodeValid` contain `bitSlice w 12 15`: do not confuse with the Kami instances `12 15`.
