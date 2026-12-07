# Jalon 6b — état (2026-12-07)

**Français** · [English](j6b-etat.en.md)

Branche `j6b` (worktree `D:\<racine>\RISC-V-j6b`), partie de `irq-phase2` (d7f3212). Plan : [j6b-cadrage.md](j6b-cadrage.md).

## Fait
- Revue de conception (cadrage) : le « xaddrs » est la fenêtre `kamiXAddrs` du matériel, `xs_img2` reste < 0x3100 ⇒ point de lecture n° 1 sans preuve nouvelle ; l'`mret` à rattacher est à `0xE4` (stub `0xD8`), pas à `0x58`.
- Point B, première partie : tâche SymbiYosys `ram_prove14` (`verif/formal/system.sby`, `LGSZW = 14`) **PASS** (WSL, `~/j6b-formal`, bedrock2 de `~/irq-neuf-r`).
- Points 1 et 2 (2026-12-07) : patch `patches/bedrock2/0010` (`LGSZW = 14`, branché dans `j0-build.sh`) ; `top_compose.v` à `0x10000` ; `formal-system.sh` complet **PASS** (dont `full_prove`, `ram_prove14`) sur un bedrock2 privé `~/j6b-bed` ; `IADDR=14 regen-verilog.sh` fait (racine privée `~/j6b-regen`, variable `SIMPLEBRAM_SRC` ajoutée) et `verif/formal/gen` rafraîchi ; `gen-t6/SysMem_16.bsv` dérivé de `SysMem_15` par constantes (`t6-param.py` contrôle 15 et 16). Le miter T6 reste à 2^8 et 2^9 : la taille déployée n'est contrôlée que structurellement. `KSysExtr.sysMemZ` (fenêtre 2^15) non touché : à faire avec C/D, puis réimprimer par `t6-gen.sh`.
- E (2026-12-07) : **aucun changement Rocq.** `boot_stub` est déjà à `0xD8` avec le `mret` à `0xE4`, et `KernelBoot`/`KReset` ne dépendent pas de la taille de la mémoire. Remplacer le `mret` par `jal x0, boot0` change l'état final de `boot_correct` (`StRet` devient l'entrée de `boot0`) et casse `boot_RT`, `KResetN` et les consommateurs T8 ; `boot0` n'existe pas encore : à faire au jalon 7 avec la composition au `mret`.
- C **bloqué** : le théorème de bedrock2 (`KamiPrivEnd`, `KamiHwSim`, `KamiHwProg`, `KamiProgress`, `KamiRiscv`, `KamiRiscvStep`) exige `Hkmem1 : 2 + instrMemSizeLg < memSizeLg` ; avec `14 16`, `16 < 16` est faux (le cadrage ne l'avait pas vu : `Hm1Q`/`Hm1` ne se prouvent plus). Le seul usage réel est `pgm_init_not_mmio` (adresse < 2^(2+i) puis `Z.pow_lt_mono_r`), qui passe avec `<=` (`Z.pow_le_mono_r`) : il faut un patch bedrock2 `0011` qui affaiblit `Hkmem1` en `2 + i <= m` dans ces six fichiers. Hors de mon périmètre (`patches/bedrock2`) ; la substitution `12 15` → `14 16` (17 fichiers de `proofs/kernel`, `KSysExtr.sysMemZ`) n'est pas commitée : elle ne compile qu'avec ce patch et `img_vec 16` (point D).
- Patch `patches/bedrock2/0011` **complet** (396edc1) : `Hkmem1` en `2 + i <= m` dans `Consistency` (`Hkmem`, `fetch_ok` : c'était la cause de l'échec de `eval_kami_fetch`, `lia` ne prouvait plus la borne), `KamiHwProg`, `KamiHwSim`, `KamiPrivEnd`, `KamiProgress`, `KamiRiscv`, `KamiRiscvStep` (`Z.lt_le_trans` aux endroits de chaîne stricte) ; branché dans `j0-build.sh`. Sur l'arbre privé `~/j6b-bed2` : `make -j6 -k processor` et `make -k end2end` EXIT 0 (journaux `~/j6b-bed2-build.log`, `~/j6b-bed2-e2e.log`).
- C (substitution mécanique, commitée sans compilation) : `12 15` → `14 16` dans 17 fichiers de `proofs/kernel`, `Hi1/Hi2/Hm1..3` (`Hm1 : 2 + 14 <= 16`, `Hm3 : 16 <= 16`), `xs_img2_kami` à 65536, `KSysDev.ammioD` et `KSysExtr.sysMemZ` à 16, `t6-gen.sh` à `sysMemZ:16`. **Ne compile pas avant** le patch 0011 complet et D : `KHwMem.img_vec 15` (à 16), `img_bytes` de 65536 octets (`KImageWords` : 16384 mots), bornes `32768` des fichiers `KImage*`/`KHwMem`. `t6-gen.sh --update` pas lancé.
- C vérifié en partie (2026-12-07) : `KSysMem`, `KSysDev`, `KSysExtr` compilent à 16 et `t6-gen.sh --update` (`B=~/j6b-bed2`, copie `~/j6b-k16`) réimprime `SysMem_16.bsv` **identique** à la copie figée dérivée par constantes ; seule la `PROVENANCE.txt` diffère (git absent de la copie), non reprise. Les 17 fichiers `K*Hw*`/`KStep*` restent à compiler avec D.

## Prochain pas
1. D (image 64 Kio : `img_vec 16`, `KImageWords` 16384 mots, bornes 32768) pour que C compile (image 64 Kio), F, G ; `KSysExtr.sysMemZ` à 16, `t6-gen.sh --update`. E reporté au jalon 7.

- Non relancés à `IADDR=14` : `bram_ns.v` (index de 10 bits) et les tâches sched/NI/fid-miter (`formal-sched*.sh`, `formal-ni.sh`, `fid-miter.sh`) ; `formal-system.sh` RAPIDE et `formal-t6.sh` (2^8, 2^9) passent.

## Pièges
- `formal-system.sh` demande `FORMAL_TOOLS=~/oss-cad-suite`, `B=` un arbre bedrock2 construit, et une copie de `scripts`, `verif`, `hw` (le script cherche `hw/rtl/clint.v`) ; sous git-bash, `MSYS_NO_PATHCONV=1` devant `wsl`.
- Arbre bedrock2 copié hors dépôt : `.git` des sous-modules cassé ; `SIMPLEBRAM_SRC=<SimpleBRAM.bsv>` pour `regen-verilog.sh`.
- `KamiCsr`/`KamiPrivGlue`/`DecodeValid` contiennent `bitSlice w 12 15` : ne pas les confondre avec les instances Kami `12 15`.
