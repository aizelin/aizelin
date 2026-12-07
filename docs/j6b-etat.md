# Jalon 6b — état (2026-12-07)

**Français** · [English](j6b-etat.en.md)

Branche `j6b` (worktree `D:\<racine>\RISC-V-j6b`), partie de `irq-phase2` (d7f3212). Plan : [j6b-cadrage.md](j6b-cadrage.md).

## Fait
- Revue de conception (cadrage) : le « xaddrs » est la fenêtre `kamiXAddrs` du matériel, `xs_img2` reste < 0x3100 ⇒ point de lecture n° 1 sans preuve nouvelle ; l'`mret` à rattacher est à `0xE4` (stub `0xD8`), pas à `0x58`.
- Point B, première partie : tâche SymbiYosys `ram_prove14` (`verif/formal/system.sby`, `LGSZW = 14`) **PASS** (WSL, `~/j6b-formal`, bedrock2 de `~/irq-neuf-r`).
- Points 1 et 2 (2026-12-07) : patch `patches/bedrock2/0010` (`LGSZW = 14`, branché dans `j0-build.sh`) ; `top_compose.v` à `0x10000` ; `formal-system.sh` complet **PASS** (dont `full_prove`, `ram_prove14`) sur un bedrock2 privé `~/j6b-bed` ; `IADDR=14 regen-verilog.sh` fait (racine privée `~/j6b-regen`, variable `SIMPLEBRAM_SRC` ajoutée) et `verif/formal/gen` rafraîchi ; `gen-t6/SysMem_16.bsv` dérivé de `SysMem_15` par constantes (`t6-param.py` contrôle 15 et 16). Le miter T6 reste à 2^8 et 2^9 : la taille déployée n'est contrôlée que structurellement. `KSysExtr.sysMemZ` (fenêtre 2^15) non touché : à faire avec C/D, puis réimprimer par `t6-gen.sh`.

## Prochain pas
1. E, C, D, F, G dans cet ordre (cadrage §3) ; C/D : `KSysExtr.sysMemZ` à 16, `t6-gen.sh --update`.

## Pièges
- `formal-system.sh` demande `FORMAL_TOOLS=~/oss-cad-suite`, `B=` un arbre bedrock2 construit, et une copie de `scripts`, `verif`, `hw` (le script cherche `hw/rtl/clint.v`) ; sous git-bash, `MSYS_NO_PATHCONV=1` devant `wsl`.
- Arbre bedrock2 copié hors dépôt : `.git` des sous-modules cassé ; `SIMPLEBRAM_SRC=<SimpleBRAM.bsv>` pour `regen-verilog.sh`.
- `KamiCsr`/`KamiPrivGlue`/`DecodeValid` contiennent `bitSlice w 12 15` : ne pas les confondre avec les instances Kami `12 15`.
