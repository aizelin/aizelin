<div align="center">

# Aizelin

**Français** · [English](README.en.md)

**Un ordinateur RISC-V dont le processeur, le noyau et les programmes sont démontrés corrects en Rocq,<br/>avec, écrit noir sur blanc, tout ce que la preuve ne couvre pas.**

![RISC-V RV32IM Zicsr](https://img.shields.io/badge/RISC--V-RV32IM__Zicsr-283272)
![Rocq 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![Axiomes : 3 standard](https://img.shields.io/badge/axiomes-3%20standard-2e7d32)
![Admis : 0](https://img.shields.io/badge/lemmes%20admis-0-2e7d32)
![FPGA ECP5](https://img.shields.io/badge/FPGA-ECP5--85k-555555)
![ASIC sky130 (étude)](https://img.shields.io/badge/ASIC-sky130%20(%C3%A9tude)-555555)

[Le théorème](#le-théorème) · [La chaîne](#la-chaîne-couche-par-couche) · [Chiffres](#en-chiffres) · [Démarrer](#démarrer) · [Aizelin Lab](#aizelin-lab) · [Documentation](#documentation) · [État](#état-et-suite)

</div>

---

Un test montre qu'un bug n'a pas été trouvé ; une preuve montre qu'il n'existe pas, dans le cadre de ses hypothèses. Aizelin pousse cette idée sur toute une pile : un **processeur RISC-V pipeliné** décrit en Kami et prouvé conforme à la spécification de l'ISA, un **micronoyau** écrit en bedrock2 et prouvé contre une spécification abstraite, **deux programmes C** compilés par CompCert dont le code machine est prouvé sûr, et l'**image réelle** qui les assemble, prouvée octet par octet depuis la mise sous tension. Le processeur est ensuite extrait en Verilog, synthétisé pour un FPGA ECP5 et étudié en ASIC sky130.

Ce qui n'est pas prouvé (outils, spécifications écrites à la main, physique) est listé dans la **base de confiance**, [docs/tcb.md](docs/tcb.md). C'est la règle du projet : un écart y figure tant qu'il n'est pas fermé, et l'on n'écrit jamais « vérifié de bout en bout » sans citer ses axiomes.

## Pour qui ?

- **Chercheurs et étudiants en vérification** : une pile complète, du Verilog au programme C, avec des énoncés lisibles, un `Print Assumptions` par résultat et une base de confiance qui dit ce qui manque. Point de départ : [docs/rapport-aizelin.md](docs/rapport-aizelin.md).
- **Concepteurs de matériel** : un cœur RISC-V pipeliné dont le Verilog se rejoue en simulation, aux portes et sur FPGA, et dont la fidélité à la preuve est contrôlée règle par règle.
- **Curieux** : [Aizelin Lab](#aizelin-lab) montre le processeur travailler, sans rien installer.

## Le théorème

> **Depuis la mise sous tension, avec l'image réelle en mémoire, toute exécution du processeur pipeliné est celle d'un système sûr : aucun processus n'écrit dans la mémoire de l'autre, le port de sortie ne reçoit qu'un préfixe de « Hello from CompCert » répété, et toute exécution se prolonge en une exécution qui en écrit autant de caractères qu'on veut.**

| Énoncé Rocq | Ce qu'il dit |
|---|---|
| `KHw.hw_system` | toute trace du processeur Kami `p4mm` depuis le reset est le journal d'une machine qui satisfait l'invariant du système |
| `KHwIso.hw_system_iso` | dans chaque phase, aucun processus n'écrit dans la RAM de l'autre |
| `KHwOut.hw_output` | le port 0x1001200c ne reçoit qu'un préfixe du message répété, rien d'autre |
| `KHwProg.p4mm_output_progress` | toute trace se prolonge en une trace qui écrit au moins `n` caractères, pour tout `n` |
| `KFinalC.system_from_reset_C` | partie logicielle : depuis le reset, toute exécution traverse `boot.s` et enchaîne autant de phases complètes qu'on veut |

**Axiomes** : `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`, les trois axiomes standard de Rocq ; aucun lemme admis. Énoncé complet, invariants et hypothèses : [docs/j8-theoreme-final.md](docs/j8-theoreme-final.md).

## La chaîne, couche par couche

```mermaid
flowchart TB
  U["Programmes C<br/>producteur · consommateur"] -->|"CompCert, code machine prouvé sûr"| IMG
  K["Micronoyau<br/>bedrock2"] -->|"compilateur bedrock2 prouvé"| IMG
  IMG["Image RV32IM<br/>boot.s · noyau · programmes"] -->|"prouvée octet par octet"| SPEC
  SPEC["Spécification<br/>riscv-coq + privilégiée"] -.->|"raffinement prouvé"| CPU
  CPU["Processeur pipeliné<br/>Kami p4mm"] -->|"extraction · bsc (T3, atténué)"| RTL
  RTL["Verilog<br/>mkTop.v · system.v"] -->|"Yosys (T4, atténué)"| NET
  NET["Netlist ECP5<br/>≈ 50 000 LUT4"] -->|"nextpnr (T5)"| FPGA["FPGA ECP5<br/>carte à recevoir"]
```

| Couche | Garantie | Comment | Ce qui reste supposé |
|---|---|---|---|
| Programmes utilisateur | **prouvé** sur le code machine | `user_UT` : toute exécution en mode U finit par l'un des quatre `ecall`, registres et mémoire attendus | le sens du C : la sémantique de CompCert n'est pas reliée à riscv-coq (T7–T9) |
| Micronoyau | **prouvé** | bedrock2 contre `AbsKernel.step`, `compiler_correct`, sûreté `KSafe`, isolation | la spécification abstraite elle-même |
| Image et amorçage | **prouvé** | sur les octets réels de `program0..3.hex` (`KImageHex2`) | la transcription `.hex` → Rocq, contrôlée par script |
| Spécification de l'ISA | supposée, **recoupée** | riscv-coq et spécification privilégiée écrite ici ; mêmes résultats que le modèle officiel Sail sur 55 tests et 1 000 programmes | T2 ; `mcycle`/`minstret` lus 0 |
| Processeur Kami | **prouvé** | raffinement du pipeline à 4 étages, T-priv (traps, CSR, PMP), progression (T14) | le noyau de Rocq (T1) |
| Verilog engendré | **atténué** | les 24 règles de `mkTop.v` confrontées une à une à Kami (SymbiYosys) sur des références dont la structure est démontrée en Rocq ; ordonnanceur de `bsc` vérifié ; chaque étage confronté à l'ISA | `bsc`, Yosys, la sémantique SystemVerilog du texte imprimé, l'impression des lignes `assign`, des ports et des constantes (T3) |
| Périphériques | **atténué** | `system.v` (RAM, CLINT, UART, décodage) vérifié par SymbiYosys, composé avec `mkTop.v` | les modules `iom`/`mm` de Kami ne sont pas extraits (T6) |
| Netlist de portes | **atténué** | même comportement que le RTL en simulation ; équivalence bornée à 140 cycles | Yosys : pas d'équivalence non bornée (T4) |
| FPGA, silicium | supposé | placement-routage et flux binaire faits | nextpnr, le flux binaire, la puce, l'horloge (T5, T10) ; aucun essai sur carte |

## En chiffres

| | |
|---|---|
| Processeur | RV32I + M + Zicsr, pipeline à 4 étages, modes M et U, traps précis, interruption du timer, PMP à 4 entrées (données et fetch) |
| FPGA ECP5-85k | ≈ 50 000 LUT4 (≈ 60 %), 5,8 MHz ; simulation aux portes identique au RTL |
| ASIC sky130 (étude) | 5,83 mm², 7,3 MHz au coin typique, DRC KLayout sans erreur, LVS allégé concordant |
| Conformité | riscv-arch-test (I, M, `privilege`) : 55/55 identiques à Sail, 54/55 à QEMU (le 55ᵉ ne diffère que par une adresse absolue) |
| Co-simulation | 1 100 programmes aléatoires (CSR, traps, interruptions, mode U, PMP) rejoués sans écart contre la spécification extraite des théorèmes |
| Logiciel | micronoyau (processus, files de messages, tourniquet) et deux programmes C en mode U sous PMP |
| Reproduction | depuis zéro, bedrock2 compris : 2 h 53 sur 6 cœurs (2026-11-07) ; chaque palier vérifié depuis un clone neuf |

## Démarrer

**Voir le processeur travailler, sans rien construire** (Python 3 seulement) :

```bash
python3 -m http.server 8765 --directory lab
```

puis ouvrir `http://localhost:8765` ([Aizelin Lab](lab/README.md)).

**Rejouer les preuves** (Linux ou WSL2, Ubuntu 24.04, environ 3 h la première fois) :

```bash
bash env/setup-ubuntu.sh            # OCaml, Rocq 9.2 et outils, versions de env/versions.env
bash scripts/j0-build.sh            # patchs, bedrock2, Kami, processeur ; affiche les axiomes du socle
bash scripts/kernel-build.sh        # noyau, image, théorème final ; un Print Assumptions par résultat
```

Cloner sous l'ext4 de WSL, pas sous `/mnt/c` (beaucoup trop lent) : [docs/setup-wsl.md](docs/setup-wsl.md).

**Matériel et tests** : `scripts/regen-verilog.sh` (Verilog), `scripts/demo.sh` (image, contrôles, simulation de la démo), `scripts/rv32i-random.sh` (tests différentiels), `scripts/arch-test.sh` (riscv-arch-test), `scripts/formal-system.sh` (preuves SymbiYosys de `system.v` et `mkTop.v`), `scripts/spec-check.sh` (rejeu contre la spécification extraite).

## Aizelin Lab

Une page web locale, en français et en anglais, qui rejoue une exécution réelle du Verilog : une carte ECP5 en 3D dont chaque composant s'explique, le processeur dont les blocs s'allument cycle par cycle, une instruction suivie de la mémoire jusqu'au terminal, et une descente jusqu'au silicium sur le placement réel du FPGA. En mode détaillé : pipeline, registres, mémoire, appels système du noyau, mode sécurité où la PMP refuse un accès, et pour chaque événement les énoncés Rocq qui le couvrent. On choisit l'image vérifiée, l'un de huit programmes nus, ou le sien, assemblé et simulé dans le navigateur (Verilog compilé en WebAssembly). Toutes les traces fournies sont rejouées sans écart contre la spécification et contre Sail. → [lab/README.md](lab/README.md)

## Documentation

| Pour… | Lire |
|---|---|
| comprendre le projet en vingt minutes | [docs/rapport-aizelin.md](docs/rapport-aizelin.md) |
| savoir exactement ce qui est supposé | [docs/tcb.md](docs/tcb.md) |
| le théorème final, ses invariants et sa reproduction | [docs/j8-theoreme-final.md](docs/j8-theoreme-final.md) |
| l'architecture de la pile | [docs/architecture.md](docs/architecture.md) |
| la feuille de route, les écarts au plan et le bilan | [PLAN.md](PLAN.md) |
| les décisions structurantes | [docs/decisions/](docs/decisions/) |
| la situation par rapport aux travaux existants | [docs/etat-de-l-art.md](docs/etat-de-l-art.md) |
| tout le reste, classé par thème | [docs/README.md](docs/README.md) |

## Organisation du dépôt

```
proofs/    preuves Rocq ajoutées par le projet
  priv/      spécification privilégiée, T-priv, progression du pipeline (insérées dans bedrock2)
  kernel/    noyau, image, amorçage, théorème final
  fid/       fidélité du Verilog engendré aux règles de Kami (T3)
patches/   modifications versionnées de Kami, bedrock2 et riscv-coq
hw/        Verilog écrit à la main (CLINT, UART, haut de l'ECP5), flux FPGA et ASIC
sw/        micronoyau bedrock2, stubs assembleur, programmes C, amorçage
verif/     propriétés formelles (SymbiYosys), générateur de tests, traces du Lab, rejeu de la spécification
scripts/   construction, régénération, synthèse, tests, vérifications, contrôle de la doc
lab/       Aizelin Lab
docs/      base de confiance, journaux de palier, décisions, rapport
deps/      bedrock2 et CompCert en sous-modules ; env/ installation reproductible
```

## État et suite

Tous les jalons prévus sont faits, de J0 (environnement) à J9 (étude ASIC) ; le détail, palier par palier, est dans [PLAN.md](PLAN.md) et [docs/tcb.md](docs/tcb.md). Restent, hors de ce que le code peut faire seul :

- **l'essai sur carte** : l'ECP5-5G Evaluation Board est choisie, le flux binaire est prêt ([hw/fpga/README.md](hw/fpga/README.md)) ;
- **la migration** vers `github.com/aizelin/aizelin`, prévue une fois les chantiers en cours terminés.

Ce qu'il faudrait pour une chaîne **vérifiée du silicium au logiciel**, sans outil de confiance entre les deux, couche par couche et avec l'effort estimé : [docs/silicium-logiciel.md](docs/silicium-logiciel.md). En bref : synthèse et placement-routage validés par équivalence, un compilateur Kami → Verilog prouvé ou une validation de traduction complète, CompCert relié à riscv-coq, et la spécification de l'ISA démontrée équivalente au modèle officiel Sail.

## Contribuer et citer

Les règles (aucun axiome ajouté, écarts écrits, documentation bilingue, vérification en clone neuf) sont dans [CONTRIBUTING.md](CONTRIBUTING.md) ; une faille de preuve ou de matériel se signale selon [SECURITY.md](SECURITY.md). Pour citer le projet, voir [CITATION.cff](CITATION.cff) (bouton « Cite this repository » de GitHub). Aucune licence n'est encore choisie : tous droits réservés tant qu'elle ne l'est pas ; CompCert, dépendance, limite l'usage commercial.

## Remerciements

Aizelin s'appuie sur le travail de l'équipe MIT PLV ([bedrock2](https://github.com/mit-plv/bedrock2), Kami, riscv-coq), sur [CompCert](https://compcert.org) (INRIA, AbsInt), sur le modèle [Sail](https://github.com/riscv/sail-riscv) de RISC-V International, et sur Yosys, nextpnr, SymbiYosys, Verilator, LibreLane et le PDK sky130. Références : [docs/references.md](docs/references.md).

<sub>*Aizelin* rend hommage au sculpteur Eugène-Antoine Aizelin (1821-1902), sans lien avec lui ni ses ayants droit.</sub>
