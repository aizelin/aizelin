# Le cœur et sa spécification confrontés au modèle officiel Sail

**Français** · [English](spec-sail.en.md)

2026-10-28, branche `spec-sail`. Écart visé : **T2** de [tcb.md](tcb.md), la fidélité de la spécification à l'ISA
RISC-V. La spécification privilégiée est écrite dans ce dépôt (`proofs/priv/`) au-dessus de riscv-coq, lui-même
patché ; elle n'avait été recoupée que par QEMU et par des interpréteurs écrits ici. Sail est le modèle de référence
de RISC-V International ([sail-riscv](https://github.com/riscv/sail-riscv)) : le comparer au matériel et à la
spécification des théorèmes répond à la première objection qu'un relecteur ferait
([etat-de-l-art.md](etat-de-l-art.md)). Ces recoupements sont des tests ; une preuve d'équivalence avec la sortie
Rocq du même modèle est commencée (2026-11-10, instructions de calcul) : [spec-sail-preuve-cadrage.md](spec-sail-preuve-cadrage.md).

## 1. L'outil

`sail_riscv_sim`, binaire officiel de la version **0.16** (16 octobre 2026), téléchargé avec l'accord de
le propriétaire du projet (`sail-riscv-Linux-x86_64.tar.gz`, sha256 `f9bb8a32b8f3eddbdf69b3a29d96dff4ba1e77f45877165e0478418367da6bee`),
installé sous WSL dans `~/ext/sail-0.16` ; il ne dépend que de la bibliothèque C.

**Configuration du cœur** : `scripts/sail-config.py` part de la configuration RV32 par défaut de Sail
(`--rv32 --print-default-config`) et la restreint à ce que le cœur implémente. Chaîne ISA obtenue :
`rv32im_zicsr_zifencei`.

| Paramètre | Valeur | Raison |
|---|---|---|
| extensions | I, M, Zicsr, Zifencei ; modes M et U ; ni A, C, F, D, V, B, S, H, ni compteurs | le cœur ; `misa` = `0x40101100`, en lecture seule |
| `mtvec` | direct seulement | écart volontaire déjà listé |
| PMP | 16 entrées, dont 4 utilisables, TOR seulement | `pmpcfg0`, `pmpaddr0..3` du cœur |
| mémoire | RAM de 32 Kio à l'adresse 0, port de sortie et SPI en mémoire d'E/S | `system.v`, `verif/arch-test/link_hw.ld` |
| CLINT | absent | dans le cœur, le fil du timer est un oracle (`mip.MTIP` lu 0) ; le CLINT de Sail poserait MTIP dès le reset (`mtimecmp` = 0) |
| `mtval` de `ebreak` | 0 | choix laissé par l'ISA ; le cœur, comme QEMU, y met 0 |
| `wfi` | nop | écart volontaire déjà listé |

## 2. Tests d'architecture

`scripts/arch-test.sh` avec `SAIL` fait exécuter chaque test par Sail **sur le binaire du matériel** (lié à
l'adresse 0), jusqu'à la boucle de fin `arch_halt_loop`, et compare sa signature à celles du matériel, de QEMU et de
la spécification extraite de Coq (`SPEC_RUN`). Suites I, M et `privilege` (`MISALIGN=1`) :

| | Tests | Sail = matériel = spécification | Sail = QEMU |
|---|---|---|---|
| I (dont `fence-01`) | 32 | 32 | 32 |
| M | 8 | 8 | 8 |
| `privilege` | 15 | 15 | 14 |

Le seul écart avec QEMU, `misalign-jal-01`, est l'adresse absolue que QEMU, lié à 0x80000000, range dans la
signature : Sail, lié à 0 comme le matériel, donne la signature du matériel et de la spécification. **Sur les 55 tests,
le modèle officiel, le Verilog simulé et la spécification des théorèmes produisent la même signature.**

## 3. Programmes aléatoires

`scripts/sail-random.sh` fait exécuter par Sail chaque programme de `verif/rv32i-random/gen.py` (ELF lié à 0 par
`.incbin`, arrêt sur la boucle de fin `jal x0, 0`, vidage de la RAM) et compare sa mémoire finale (zone de données,
journal des traps, registres et CSR rangés en fin de programme) à `expected.txt`, la mémoire finale de
l'interpréteur de `gen.py`, que le matériel reproduit (`scripts/rv32i-random.sh`).

Les programmes de `gen.py` exercent aussi des comportements où le cœur s'écarte de l'ISA, ou fait un choix que
l'ISA permet autrement que Sail (§4). Le mode `GEN_SAIL=1` les exclut, et eux seuls : ni trap d'accès CSR (CSR
inexistante ou écriture d'une CSR en lecture seule : le cœur met `mtval` à 0, Sail y met le mot), ni `mcycle`,
`minstret` et leurs moitiés hautes (lus 0 par le cœur), ni `sfence.vma`, ni écriture de `menvcfg` (`FIOM` figé à 0
par le cœur), et des valeurs légales pour `mstatus` (`MPP` dans {U, M} ; `TW` et, avec `GEN_TRAP`, `MPRV` écrivables depuis `isa-conf2`), `mcause` (codes
existants), `pmpcfg0` (ni verrou `L` ni `NA4`/`NAPOT`, absents du cœur) et `pmpaddr` (30 bits). Depuis `isa-conf`,
il garde ce que les corrections ont fait entrer dans le domaine commun : `mtvec` quelconque (`MODE` légalisé),
`pmpcfg0` avec W sans R (légalisé), écritures de `mip` (`MSIP` en lecture seule), CSR existantes sans registre (lues
0), instructions illégales qu'un codage de 16 bits désigne, `fence`/`fence.i` à champs réservés (exécutées). Le reste
est inchangé : calcul RV32IM, chargements et rangements, sauts et branchements (y compris vers une cible mal
alignée), CSR du cœur, `ecall`, `ebreak`, `mret`, blocs en mode U, PMP sur les données et sur le fetch.

Campagne (graines 1 à 200 de chaque variante, 600 instructions) : voir §6.

Pour trouver la cause d'une divergence, l'outil d'alignement des traces `scripts/sail-diff.py` (référence pas à pas
contre `--trace-instr --trace-reg --trace-csr`, bancs de registres comparés après chaque pas) a servi à classer chaque
cas ; il a aussi montré que la référence et Sail
comptent différemment un fetch refusé (pas à part, ou rattaché à l'instruction précédente), ce qui n'est pas un écart.

### 3 bis. Programmes d'Aizelin Lab

`scripts/sail-lab.py TRACE ELF SAIL CONFIG` confronte une trace du Lab (instructions retirées par le Verilog) à Sail
exécutant le même ELF : une instruction par pas, adresse et banc de registres complet après chaque pas, jusqu'à la
boucle de fin. Sur les cinq programmes nus (`verif/lab/prog`, 2026-10-28) : 48 347 instructions identiques
(`bonjour` 2 636, `ampoule` 2 791, `calcul` 13 500, `tri` 11 173, `trap` 18 247 dont 4 traps du mode M), le `lw`
mal aligné de `trap.s` compris (Sail, configuré comme le cœur, fait l'accès). Le service local du Lab
(`scripts/lab-serve.py`, variables `SAIL` et `SAIL_CONFIG`) fait la même confrontation pour un programme écrit dans
la page ; un programme qui lit une CSR inexistante y faisait apparaître l'écart du §4 (le cœur lisait 0xffffffff, Sail
lève une instruction illégale), affiché en tête de la trace ; depuis `isa-conf`, les deux lèvent l'instruction
illégale, et seul `mtval` diffère (0 pour le cœur, le mot pour Sail : choix laissé par l'ISA).

## 4. Écarts du cœur à l'ISA mis au jour

Le test dirigé `verif/sail/ecarts-isa.S` (`EXTS="" EXTRA=verif/sail/ecarts-isa.S scripts/arch-test.sh`) provoque
chaque cas et range ce qu'il observe ; le matériel et la spécification des théorèmes donnent partout la même chose
(ils sont reliés par T-priv) : **ces écarts étaient dans la spécification même**, pas seulement dans le Verilog.
Le propriétaire du projet a demandé de les corriger dans le matériel et la spécification, preuves reprises (branche `isa-conf`,
2026-10-28, à la manière de `misa-fence`) ; la colonne du milieu dit ce que font le cœur et la spécification depuis.

| Cas | ISA (et Sail) | Cœur et spécification | Correction |
|---|---|---|---|
| CSR inexistantes : `ustatus` (0x000), `sedeleg` (0x102), `sstatus`, `sie`, `sip` (pas de mode S), toute adresse hors de la carte | instruction illégale | **corrigé** : instruction illégale (avant : lues `0xFFFFFFFF` ou 0, écriture ignorée) | carte des CSR existantes relevée sur Sail (`csr_exists`, 129 adresses), vérifiée par `ExecuteCSR.checkPermissions` de riscv-coq (`patches/riscv-coq/0004`) et par le matériel (`rv32CsrExists`, `patches/kami/0015`) |
| CSR existantes sans registre dans le cœur : `mhpmcounter3..31` et leurs moitiés hautes, `mhpmevent3..31`, `mcounteren`, `menvcfg(h)`, `mstatush`, `pmpcfg1..3`, `pmpaddr4..15`, `mvendorid`, `marchid`, `mimpid`, `mconfigptr` | lues 0 | **corrigé** : lues 0, écriture ignorée (avant : `mhpmcounter3` lu `0xFFFFFFFF`, les autres lus -1 ou indéfinis dans la spécification) | lecture 0 par défaut dans `CSRGetSet` (`patches/riscv-coq/0004`), classe `CZero` de `CsrSpec` |
| `mip.MSIP` | lecture seule, posé par un registre `msip` en mémoire ; un système à un seul cœur peut le figer à 0 (ISA, §3.1.9) | **corrigé** : lecture seule, toujours 0 (avant : posé et effacé par instruction CSR) ; plus d'interruption logicielle | choix du propriétaire du projet ; `regs_set MSIP` sans effet, `rv32NxMsip` |
| `mtvec.MODE` = 1 (vectorisé, non implémenté) ou réservé | légalisé (relu 0) | **corrigé** : relu 0 (avant : relu tel quel, les traps allant pourtant à la base) | `mtvec` aligné sur 4 à l'écriture |
| `fence` avec `rd`, `rs1` ou `fm` non nuls ; `fence.i` avec immédiat, `rs1` ou `rd` non nuls | exécutée (champs réservés, à ignorer) | **corrigé** : exécutée sans écrire `rd` (avant : instruction illégale) | décodeur de riscv-coq (`Decode.v`, `patches/riscv-coq/0003`) et de Kami, `rv32GetDst` (x0 pour MISC-MEM, `patches/kami/0014`) |
| `mtval` d'une instruction illégale dont les deux bits bas ne valent pas 11 | les 16 bits de l'instruction (codage d'une instruction de 16 bits) | **corrigé** : les 16 bits (avant : le mot de 32 bits) | `Execute.v` de riscv-coq, `CsrSpec` et Kami |
| `pmpcfg` avec W sans R (réservé) | légalisé (Sail : R, W et X effacés) | **corrigé** : R, W et X effacés (avant : gardé) | `pmp_legal` (`PmpSpec`), `rv32PmpLegal` |
| `mcycle`, `minstret` et leurs moitiés hautes | comptent | lus 0, écriture ignorée (avant : lus -1 ou indéfinis) | **écart restant**, choix du propriétaire du projet : de vrais compteurs demandent une notion de cycle que la spécification n'a pas |
| `sfence.vma` sans mode S | instruction illégale | **corrigé** (`isa-conf2`, 2026-10-30) : instruction illégale, `mtval` 0 (avant : nop, écart volontaire listé) | `ExecuteCSR.execute` de riscv-coq (`patches/riscv-coq/0005`), `rv32TrapNow` (`patches/kami/0016`) |
| `uret` (extension N retirée de l'ISA) | instruction illégale | **corrigé** (`isa-conf2`) : instruction illégale, `mtval` 0 (avant : nop ; mis au jour par le cas 44 du catalogue) | idem ; `uret` devient un mot privilégié pour le cœur (`rv32PrivIs`) |
| `sret` en mode M (pas de mode S) | instruction illégale | **corrigé** (`isa-conf2`) : instruction illégale, `mtval` 0, dans les deux modes ; avant, le cœur prenait déjà ce trap mais la spécification ne définissait pas l'instruction (riscv-coq, ne levant rien quand le mode est au moins S, lisait `SPP`, champ absent : cas 55) | `patches/riscv-coq/0005` |
| `mstatus.TW` | écrivable (le mode U existe) | **corrigé** (`isa-conf2`, lot B) : écrivable, relu au bit 21 ; `wfi` reste sans effet, ce que l'ISA permet quand l'instruction se termine aussitôt (Sail choisit la limite de temps 0 et lève l'instruction illégale en mode U si TW = 1 : choix différent, permis) | `patches/kami/0017`, champ `h_tw`/`r_tw` |
| `mstatus.MPRV` | écrivable et effectif (le mode U existe) | **corrigé** (`isa-conf2`, lot C, 2026-11-03) : écrivable, relu au bit 17 ; avec MPRV = 1, les données du mode M sont vérifiées par la PMP avec le mode `MPP` ; `mret` vers U l'efface (avant : figé à 0) | `patches/kami/0018`, `patches/riscv-coq/0006`, `PrivPlatform.data_mode` |
| `mip.MTIP` | reflète le comparateur du CLINT | lu 0 | **déjà listé** (le fil du timer est un oracle) |

Ne sont pas des écarts, l'ISA laissant le choix : `mtval` à 0 sur les traps d'accès CSR, CSR inexistantes comprises,
et (depuis `isa-conf2`) sur `sfence.vma`, `uret` et `sret` (Sail y met le mot, le cœur le met pour une instruction
indécodable : Sail n'a qu'un réglage pour les deux), un code
réservé écrit dans `mcause` (WLRL : le cœur le garde, Sail garde l'ancienne valeur), les bits de `pmpaddr` au-delà de
32 bits d'adresse physique (le cœur les garde, Sail les lit 0), `menvcfg.FIOM` figé à 0 (permis sans mode S ; Sail
le garde écrivable), le verrou `L` et les modes `NA4`/`NAPOT` de la PMP, absents du cœur et lus 0 (l'ISA privilégiée
déclare WARL tous les champs des CSR de la PMP, qui peuvent être figés à zéro ; Sail les implémente), l'absence des compteurs `cycle`, `time`, `instret` (Zicntr), et le retard d'une interruption (le
cœur ne la prend pas avant un chargement ou un rangement).

**Portée.** Aucun programme du système ne touche ces cas : l'image (amorçage, stubs, noyau, deux binaires CompCert)
n'accède qu'à `mstatus`, `mtvec`, `mscratch`, `mepc`, `mcause`, `mtval` et aux CSR de la PMP, avec des valeurs
légales, et ne contient ni `fence`, ni `sfence.vma`, ni accès à `mip`. Les théorèmes valaient donc tels quels pour le
système, et les corrections ne changent pas ses exécutions ; elles changent ce qu'on peut affirmer de la conformité du
cœur à l'ISA hors de ce système.

## 5. Reproduire

```bash
SAIL=~/ext/sail-0.16/x/sail-riscv-Linux-x86_64/bin/sail_riscv_sim SPEC_RUN=~/risc-v/tmp/spec/spec-run EXTS="I M privilege" MISALIGN=1 GEN=hw/rtl/generated-iaddr12 CODE_LIMIT=16384 scripts/arch-test.sh
```

```bash
SAIL=~/ext/sail-0.16/x/sail-riscv-Linux-x86_64/bin/sail_riscv_sim GEN_SAIL=1 GEN_PMP=1 scripts/sail-random.sh 200
```

```bash
SAIL=~/ext/sail-0.16/x/sail-riscv-Linux-x86_64/bin/sail_riscv_sim SPEC_RUN=~/risc-v/tmp/spec/spec-run EXTS="" EXTRA=verif/sail/ecarts-isa.S GEN=hw/rtl/generated-iaddr12 CODE_LIMIT=16384 scripts/arch-test.sh
```

Le dernier sort en échec par construction (le catalogue diffère de Sail) : lire les signatures dans
`tmp/arch-test/aizelin-ecarts-isa/` (`hw.sig`, `spec.sig`, `sail.sig`, `qemu.sig`, deux mots par cas).

## 6. Résultats de la campagne

`GEN_SAIL=1`, graines 1 à 200 de chaque variante, 600 instructions, clone de développement `~/risc-v-mf`
(Verilog de `misa-fence`) :

| Variante | Sail = référence | Matériel = référence |
|---|---|---|
| base (RV32IM, mémoire, sauts) | 200 / 200 | 200 / 200 |
| `GEN_CSR` | 200 / 200 | 200 / 200 |
| `GEN_TRAP` | 200 / 200 | 200 / 200 |
| `GEN_IRQ` (blocs en mode U, `ecall` depuis U) | 200 / 200 | 200 / 200 |
| `GEN_PMP` (régions PMP, fautes de données et de fetch en mode U) | 200 / 200 | 200 / 200 |
| **total** | **1 000 / 1 000** | **1 000 / 1 000** |

Sur ce domaine, le modèle officiel, l'interpréteur de référence et le Verilog simulé laissent la même mémoire
finale, journal des traps compris (`mepc` et `mcause` de chaque trap). Sail tourne à environ 35 s pour 200
programmes. Hors de ce domaine, les divergences du premier essai (sans `GEN_SAIL`) analysées une à une avec l'outil
d'alignement, une vingtaine de graines des quatre variantes, relèvent toutes d'un cas du §4, ou du CLINT de Sail
avant qu'il soit retiré de la configuration (MTIP posé dès le reset).

**Après `isa-conf`** (2026-10-29, Verilog régénéré de la branche, domaine de `GEN_SAIL` élargi aux cas corrigés,
§3) : le même tableau, refait, donne encore 1 000 / 1 000 sur Sail et 1 000 / 1 000 sur le matériel. Sans
`GEN_SAIL`, le matériel concorde avec la référence sur 1 000 / 1 000 graines (et 200 / 200 en `GEN_TIMER`), la
spécification extraite de Coq sur 120 / 120 (`scripts/spec-random.sh`, graines 1 à 40 de `GEN_TRAP`, `GEN_IRQ`,
`GEN_PMP`) ; riscv-arch-test : 55 signatures Sail = matériel = spécification ; catalogue du §4 : matériel =
spécification sur les 43 cas, Sail différent sur les 16 prévus. Le premier passage ne concordait avec Sail que sur
41 graines sur 800 dans les variantes à CSR : le générateur, élargi par ce chantier, tirait `pmpcfg0` sur 32 bits,
donc avec le verrou `L` et les modes `NA4`/`NAPOT`, et écrivait `menvcfg.FIOM` ; `scripts/sail-diff.py` a montré
les trois dernières divergences sur l'écriture de `menvcfg`. Ces choix permis par l'ISA (§4) sont exclus de
`GEN_SAIL`. Vérifié depuis un clone neuf (`~/risc-v-fresh14`, commit `476bf77`) : graines 1 à 50 des cinq
variantes, 250 / 250 sur Sail et 250 / 250 sur le matériel ; riscv-arch-test et catalogue comme ci-dessus.
