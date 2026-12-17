# exec-invariants : invariants de preuve testés sur l'exécution réelle

**Français** · [English](exec-invariants.en.md)

**C'est un test, pas une preuve.** Chaque prédicat est une traduction Python écrite à la main d'un énoncé Rocq ; elle peut diverger de l'original (abstraction perdue, cas oublié). Un prédicat qui tient sur N pas ne prouve rien ; un prédicat qui casse désigne un énoncé à revoir avant de le prouver.

## Contenu

- `scripts/image-emu.py` : émulateur RV32IM + Zicsr de l'image réelle (`proofs/kernel/KImageWords.v`, RAM 64 Kio), étendu avec les CSR `mie` (0x304) et `mip` (0x344), l'entrée en interruption machine et un CLINT (`mtime` = nombre de pas, `mtimecmp`, `msip`). Sémantique : `proofs/priv/PrivPlatform.v` l.279-313 (`irq_pend`, `irq_takenR`, `irq_code`, `irq_final` : `mepc` = pc, `mtval` = 0, `MPIE` ← `MIE`, `MIE` ← 0, `MPP` ← mode, mode M, pc ← base de `mtvec` ; MSI l'emporte sur MTI ; en mode U toujours prise, en mode M seulement si `MIE`) et `proofs/priv/CsrSpec.v` l.705, 740 (`mip` : seul MSIP lisible, en lecture seule).
- `scripts/exec-invariants.py` : exécute l'image depuis le reset, évalue après chaque pas les prédicats de `verif/invariants/*.py` (chacun cite le fichier et les lignes Rocq traduits), donne pour chaque prédicat le premier pas qui le casse et l'état complet (registres, CSR, mstatus, noyau : `cur`, pc sauvés des contextes, 10 derniers pas).
- Scénarios (`--scenario`, répétable) : `none` ; `at:K` (`mtimecmp` = K : MTIP monte au pas K et reste, comme un CLINT) ; `pulse:K` (MTIP un seul pas, oracle) ; `rand:GRAINE[:P]` (MTIP aléatoire par pas). Le fil MTIP est un oracle dans la spécification (`PrivPlatform.v` l.281), d'où ces trois formes.

```
python3 scripts/exec-invariants.py [--instrs N] [--scenario S]... [--only NOM,...] [--list]
```

Code de sortie 1 si un prédicat casse, hors casses attendues (champ `known` : `static_ok`, `mie_write_anywhere`, `ArmedHW_user`), signalées « attendu ». Défaut : 200 000 pas, sept scénarios.

## Prédicats

| Nom | Énoncé Rocq traduit | Résultat sur l'image de ce dépôt |
|---|---|---|
| `static_ok` | `KHwIrq.v` l.28-32, 51-54 : aucun mot exécutable (plages `xranges`) n'écrit `mie` | **casse** au pas 94 (scénario `none`) : `0x270 csrw mie, zero` (tremplin d'entrée du noyau) ; l'énoncé est faux |
| `mie_write_anywhere` | information (hors énoncé) | `0xdc csrw mie, 0x80` (boot, MTIE = 1), hors `xranges` |
| `smoke_img`, `smoke_reset` | `Smoke.v` l.19-24, 27-29, 49-51 : mots 0, 0x270, 0x2074 ; reset (mie, pmpcfg0, pmpaddr0 nuls, pc 0, mode M) | tiennent. Non traduits : prémisses de `smoke_reset_premises` (`regs_initialized`, `xs_img2`, `riscvMemInit`), de nature Rocq |
| `MieR` | `KernelMie.v` l.43-45 : en mode M, MIE = 0 et (MPP = 3 → MPIE = 0) | tient |
| `IrqOffI_after_kernel` | `KStepIA.v` l.36 : MTIE = MSIE = 0 dans tout état utilisateur après la première entrée du noyau | tient |
| `HiNone_access` | `KMemHi.v` l.86, 99 ; `KChain8.v` l.99 : aucun accès hors de la RAM et du port | tient |
| `PmpAny_user` | `KernelUProd.v` l.40 : pmpcfg0 ∈ {cfgP0, cfgP1, cfgP2} en mode U | tient |
| `ArmedHW_user` | `KStepIC.v` l.48-49, 58 (`ArmedHW`, `ArmedS`) : pmpcfg0 = cfgP0, MEIE = 0, mode de mtvec = 0, dans tout état utilisateur | casse au pas 355 : pmpcfg0 = cfgP1 quand le consommateur (`cur` = 1) tourne. `ArmedS` n'est donc pas vrai de tout état utilisateur |
| `ArmedHW_user_cur0` | même énoncé, restreint à `cur` = 0 (seul usage : `KOutQD6.v` l.85-90, `KOutQD10.v` l.54 dans l'arbre `RISC-V-portkhw-d`) | tient |
| `AXs_or_prolog` | `KOutQD.v` l.58-81 (`ProdSavedX`, `QXfld`, `AXsInfo`, `AXs`) et `QInfoAX` (`KUConProlQI.v` l.135), arbre `RISC-V-portkhw-d`, lecture seule | tient (voir ci-dessous) |

`AXs_or_prolog` : à chaque `mret` vers le mode U, tant que le port de sortie est vide et que le producteur n'a pas fait son `ecall` de 0x2074, soit `cur` ∈ {1, 2} et le pc sauvé du producteur (contexte 0, mot 32, à 0x840 + 128) est dans 0x2000..0x2078, soit `cur` = 0 et le pc est dans le prologue. Non traduits : `Dyn`, les files vides (`q0of`, `q1of`), `RchX`, `CfgInj`. Résultat : 66 scénarios `at:K` (K de 25 à 220, 30 000 pas), dont 6 où l'interruption du prologue est effectivement prise ; aucun contre-exemple. Seul le prologue tourne avec MTIE = 1 : les interruptions n'y sont possibles que dans une courte fenêtre.

## Limites

- Traductions partielles : un prédicat qui tient peut cacher une divergence avec l'énoncé Rocq (c'est le cas pour tout ce qui touche `Dyn`, les files et les abstractions).
- Une seule image, une seule trace par scénario ; le minuteur n'est jamais réarmé par le noyau, donc MTIP reste haut (`at:K`) ou suit l'oracle choisi.
- Les invariants abstraits (`init_not_in_RL`, `qi-rl.py`) ne sont pas traduits.
- `image-emu.py` : même statut de contrôle croisé indépendant de Coq et de Kami, pas de preuve.
