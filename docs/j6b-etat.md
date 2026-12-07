# Jalon 6b — état (2026-12-07)

**Français** · [English](j6b-etat.en.md)

Branche `j6b` (worktree `D:\<racine>\RISC-V-j6b`), partie de `irq-phase2` (d7f3212). Plan : [j6b-cadrage.md](j6b-cadrage.md).

## Fait
- Revue de conception (cadrage) : le « xaddrs » est la fenêtre `kamiXAddrs` du matériel, `xs_img2` reste < 0x3100 ⇒ point de lecture n° 1 sans preuve nouvelle ; l'`mret` à rattacher est à `0xE4` (stub `0xD8`), pas à `0x58`.
- Point B, première partie : tâche SymbiYosys `ram_prove14` (`verif/formal/system.sby`, `LGSZW = 14`) **PASS** (WSL, `~/j6b-formal`, bedrock2 de `~/irq-neuf-r`).

## Prochain pas
1. `top_compose.v` l. 7 : `f_is_ram < 0x8000` → `0x10000` et commentaires de `system_props.v` ; exige un `system.v` de `LGSZW = 14` : le paramètre se règle dans l'arbre bedrock2 (patch `patches/bedrock2/` à écrire) ; relancer `full_prove` et `t6.sby` (`formal-t6.sh` à 2^16).
2. A : `IADDR=14 scripts/regen-verilog.sh`, puis `verif/formal/gen` rafraîchi.
3. E, C, D, F, G dans cet ordre (cadrage §3).

## Pièges
- `formal-system.sh` demande `FORMAL_TOOLS=~/oss-cad-suite`, `B=` un arbre bedrock2 construit, et une copie de `scripts`, `verif`, `hw` (le script cherche `hw/rtl/clint.v`) ; sous git-bash, `MSYS_NO_PATHCONV=1` devant `wsl`.
- `KamiCsr`/`KamiPrivGlue`/`DecodeValid` contiennent `bitSlice w 12 15` : ne pas les confondre avec les instances Kami `12 15`.
