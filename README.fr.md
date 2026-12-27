<div align="center">

# Aizelin

**Français** · [English](README.md)

**Un ordinateur RISC-V dont le processeur, le noyau et les programmes sont démontrés corrects en Rocq,<br/>avec, écrit noir sur blanc, tout ce que la preuve ne couvre pas.**

![RISC-V RV32IM Zicsr](https://img.shields.io/badge/RISC--V-RV32IM__Zicsr-283272)
![Rocq 9.2](https://img.shields.io/badge/Rocq-9.2-c2410c)
![Axiomes : 3 standard](https://img.shields.io/badge/axiomes-3%20standard-2e7d32)
![Admis : 0 dans les dépendances des théorèmes finaux](https://img.shields.io/badge/admis%20dans%20les%20th%C3%A9or%C3%A8mes%20finaux-0-2e7d32)
![FPGA ECP5](https://img.shields.io/badge/FPGA-ECP5--85k-555555)
![ASIC sky130 (étude)](https://img.shields.io/badge/ASIC-sky130%20(%C3%A9tude)-555555)
[![Licence : Apache-2.0](https://img.shields.io/badge/licence-Apache--2.0-blue)](LICENSE)
[![CI : vérification légère](https://github.com/aizelin/aizelin/actions/workflows/verif-legere.yml/badge.svg)](https://github.com/aizelin/aizelin/actions/workflows/verif-legere.yml)

[Le théorème](#le-théorème) · [La chaîne](#la-chaîne) · [Du silicium au logiciel ?](#du-silicium-au-logiciel-) · [Limites](#limites) · [À améliorer](#ce-qui-peut-encore-être-amélioré) · [Installation](#installation) · [Utilisation](#utilisation) · [Documentation](#documentation)

</div>

---

Aizelin est une pile complète : un **processeur RISC-V pipeliné** décrit en Kami et prouvé conforme à l'ISA, un **micronoyau** bedrock2 prouvé contre sa spécification, **deux programmes C** compilés par CompCert dont le code machine est prouvé sûr (le noyau ordonnance trois processus : ces deux programmes et un relais en assembleur, qui transporte le message du producteur au consommateur), et l'**image réelle** qui les assemble, prouvée octet par octet depuis la mise sous tension. Le processeur est extrait en Verilog, synthétisé pour un FPGA ECP5 et étudié en ASIC sky130.

## En un coup d'œil

| | |
|---|---|
| **Ce que c'est** | Un processeur RISC-V pipeliné (Kami), un micronoyau (bedrock2) et deux programmes C (CompCert), avec leurs preuves en Rocq |
| **Ce qui est démontré** | Depuis la mise sous tension, interruptions du minuteur armées : le port de sortie du processeur ne reçoit qu'un préfixe du message répété ; l'isolation mémoire est démontrée sur la machine de spécification, pas sur le processeur ([le théorème](#le-théorème)) |
| **Ce qui est supposé** | Écrit point par point : [docs/tcb.md](docs/tcb.md) |
| **Ce que ce n'est pas** | Jamais exécuté sur une vraie puce ; l'ASIC est une étude ([Limites](#limites)) |
| **Le voir** | `python3 -m http.server 8765 --directory lab`, puis ouvrir `http://localhost:8765` : [Aizelin Lab](lab/README.fr.md), sans build, Python 3 seul |
| **Rejouer les preuves** | Linux ou WSL2, ≈ 3 h et 11 Go de mémoire ([Installation](#installation)) |
| **Licence** | [Apache License 2.0](LICENSE) |

> [!NOTE]
> La preuve s'arrête quelque part, et ce README dit où. La liste de référence de ce qui est supposé sans être démontré est [docs/tcb.md](docs/tcb.md).

## Le théorème

> **Depuis la mise sous tension, avec l'image réelle en mémoire et les interruptions du minuteur armées, toute exécution du processeur pipeliné n'envoie sur le port de sortie qu'un préfixe du message répété (sans hypothèse). L'isolation mémoire (aucun processus n'écrit dans la mémoire d'un autre) est démontrée sur la machine de spécification, pas sur le processeur.**

| Énoncé Rocq | Ce qu'il dit |
|---|---|
| `KStepIG.hw_system_Q_iso` | toute trace du processeur Kami `p4mm` depuis le reset, interruptions armées, est le journal d'un état de la machine de spécification qui vérifie l'invariant d'isolation `HInvQI` ; le journal est le seul lien entre cet état et le processeur ; **aucune hypothèse** |
| `KStepIG.sysinvQI_reset`, `sysinvQI_step` | sur la machine de spécification, interruptions comprises : l'invariant d'isolation tient au reset et se conserve à chaque pas ; sous lui, une phase n'écrit, au-dessus de `pr_lo`, que dans la pile de son propre processus et dans la RAM haute `[0x8000, 0x10000)` |
| `KOutQD12.hw_system_Q_out_D` | sans hypothèse : le journal de sortie (port 0x1001200c) est un préfixe du message répété |
| `KFinalC.system_from_reset_C` | partie logicielle : depuis le reset, toute exécution traverse `boot.s` et enchaîne autant de phases complètes qu'on veut ; prémisses : `hw_okM h` (matériel bien formé) et `regs_initialized regs` (registres définis) ; axiomes : `propositional_extensionality`, `functional_extensionality_dep` |

L'ancien énoncé `KHwOutQ.hw_system_Q_out` portait une hypothèse nommée, `H_prol_irqoff` (un prologue du producteur interrompu avant le premier envoi sort de l'invariant de régime). Le port KHw la supprime : l'invariant `SysInvQOD` (`QOfinD := QOfin ∨ AX0 ∨ AXs`) couvre ce prologue, et `hw_system_Q_out_D` n'a plus d'hypothèse. Axiomes : `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`.

> [!NOTE]
> **Non reconstruits par défaut.** La famille `KHw*` (`KHw.hw_system`, `KHwIso.hw_system_iso`, `KHwOut.hw_output`, `KHwProg.p4mm_output_progress`…) énonce le système sans interruptions : elle vaut sur la version antérieure à l'ajout des interruptions (tag `v0.5-t9-abi`), mais `kernel-build.sh` l'exclut du build par défaut, car son invariant statique est devenu faux avec les interruptions. Vivacité (« toute exécution se prolonge en une exécution qui écrit autant de caractères qu'on veut ») et borne en cycles ne sont pas portées sur la version avec interruptions.

**Axiomes** : `propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq` ; aucun lemme admis dans les dépendances de ces théorèmes (`Print Assumptions` : ces trois axiomes standard, rien d'autre). Le dépôt contient pourtant 5 lemmes `Admitted`, dans des modules importés mais non utilisés par le théorème final : `proofs/kernel/KOutQD6.v` (3), `KOutQD9.v` (1), `KOutQD9c.v` (1), variantes de preuve abandonnées (remplacées par `SysInvQODC` de `KOutQD11.v`), compilées mais jamais utilisées. Énoncé complet des théorèmes sans interruptions et de leurs hypothèses : [docs/j8-theoreme-final.md](docs/j8-theoreme-final.md).

## La chaîne

<p align="center">
  <img alt="La chaîne d'Aizelin : deux programmes C et un micronoyau bedrock2 sont prouvés jusqu'aux octets de l'image ; un processeur Kami est prouvé conforme à une spécification RISC-V écrite à la main ; son Verilog et sa netlist ECP5 sont vérifiés par solveurs ; la puce n'a jamais tourné sur une carte" src="docs/img/how-it-works.fr.svg" width="640">
</p>

| Couche | Garantie | Ce qui reste supposé |
|---|---|---|
| Programmes utilisateur | **prouvé** sur le code machine (`user_UT`) | le sens du C : CompCert n'est relié à riscv-coq que pour le producteur et la première réception du consommateur (T8, dix axiomes nommés) |
| Micronoyau | **prouvé** contre `AbsKernel.step`, compilé par un compilateur prouvé | sa spécification abstraite |
| Image et amorçage | **prouvé** sur les octets de `program0..3.hex` | la transcription `.hex` → Rocq (script) |
| Spécification de l'ISA | supposée, **recoupée** avec Sail (55 tests, 1 000 programmes) et démontrée équivalente au modèle Sail, sous hypothèses, pour l'exécution de 51 instructions sur 57 (les 6 Zicsr : pour 11 CSR seulement) | sa fidélité à l'ISA officielle pour le reste (T2) |
| Processeur Kami | **prouvé** : raffinement du pipeline, traps, CSR, PMP, progression | le noyau de Rocq (T1) |
| Verilog engendré | **vérifié formellement**, pas prouvé de bout en bout : 24 règles sur 24 égales à celles de Kami, ordonnanceur de `bsc`, chaque étage contre l'ISA | `bsc`, la lecture du Verilog par Yosys, la sémantique SystemVerilog écrite ici (T3) |
| Périphériques | **vérifié formellement** : RAM, CLINT, UART, décodage, composition avec le processeur | que `system.v` se comporte comme le modèle Kami `sysMem` (miter SymbiYosys prouvé à 256, 512 et 1 024 octets de RAM ; 32 Kio par argument d'uniformité non mécanisé), qui, lui, raffine `iom ++ mm` en Rocq (T6) |
| Netlist de portes | **vérifié** pour ce dessin : chaque étape de la synthèse est démontrée, du circuit lu par Yosys à la netlist finale | la lecture par Yosys de `system.v` et `RegFile.v` (celle du processeur est recoupée par Icarus Verilog), le modèle des blocs RAM et multiplieurs (T4) |
| FPGA | **vérifié** pour ce dessin : netlist placée-routée équivalente à celle de Yosys, bascule par bascule ; simulée sur 12 millions de cycles | la sémantique des cellules ECP5, le flux binaire, la puce (T5, T10) |

Détail maillon par maillon, avec les commandes : [docs/chaine-de-confiance.md](docs/chaine-de-confiance.md).

## Du silicium au logiciel ?

Non. Le théorème porte sur deux objets mathématiques : la **sémantique de Kami** (le modèle du processeur) et les **octets** des programmes. Pour qu'il parle d'une puce et d'un programme C, il faudrait prouver chaque traduction qui les relie au monde réel. Cinq ne le sont pas :

| Traduction | Pourquoi elle n'est pas prouvée | Ce qui est fait à la place |
|---|---|---|
| C → code machine | la sémantique `Asm` de CompCert et celle de riscv-coq sont deux modèles distincts que rien ne relie ; l'assembleur et l'éditeur de liens ne sont pas vérifiés | la preuve porte directement sur le binaire, sans CompCert |
| Kami → Verilog | `bsc`, le compilateur Bluespec, n'est pas vérifié | sa sortie est comparée à Kami règle par règle, pour tout état |
| Verilog → portes | Yosys n'est pas vérifié | sa sortie est démontrée équivalente à son entrée, étape par étape ; la lecture du Verilog du processeur est recoupée par un second lecteur, pas celle de `system.v` |
| Portes → puce | nextpnr n'est pas vérifié ; le format du flux binaire vient d'une rétro-ingénierie | la sortie de nextpnr est comparée à son entrée, bascule par bascule ; le flux binaire est relu |
| Puce → physique | horloge, alimentation, fabrication : hors de tout modèle formel | rien ; aucun essai sur carte |

S'y ajoutent deux hypothèses de fond : la **spécification de l'ISA** est écrite à la main (recoupée avec le modèle officiel, pas démontrée équivalente) et le **noyau de Rocq** est cru correct.

> [!WARNING]
> Même tout cela fait, il resterait la physique et la spécification de référence : « vérifié du silicium au logiciel » veut toujours dire *relativement à une base de confiance explicite*. Ce qui fermerait chaque écart et à quel coût : [docs/silicium-logiciel.md](docs/silicium-logiciel.md).

## Limites

> [!CAUTION]
> **Jamais exécuté sur une vraie puce.** Tout ce qui est en dessous du Verilog est simulé, et l'ASIC est une étude du cœur seul.

**Du théorème**
- Avec interruptions, **le journal de sortie** (`KOutQD12.hw_system_Q_out_D`, sur le processeur) et **l'isolation mémoire** (`KStepIG.sysinvQI_step`, sur la machine de spécification) sont démontrés sans hypothèse. Vivacité et borne en cycles ne sont pas portées sur la version avec interruptions : elles valent sur la version sans interruptions (famille `KHw*`, tag `v0.5-t9-abi`).
- Il vaut pour **cette image** : ce noyau, ces deux programmes et la relais du troisième processus. Un autre programme demande sa propre preuve.
- **L'isolation n'est pas démontrée sur le processeur** : elle l'est sur la machine de spécification, et porte sur les **écritures**. Le confinement des lectures et du fetch est démontré localement, pas dans le théorème final.
- L'image **arme l'interruption du minuteur** ; le fil du minuteur est un oracle (voir plus bas) : les théorèmes valent quoi que fasse le minuteur.
- La progression est prouvée en **pas de Kami**. En cycles d'horloge, seul le Verilog engendré est borné (une instruction retirée au moins tous les 9 cycles, après le chargement de l'image et tant qu'aucune requête ne vise une adresse non servie par `system.v`) : aucune borne sur le temps de réponse du système.

**Du processeur**
- RV32IM, Zicsr, modes M et U. Pas de mode S, pas de mémoire virtuelle, pas de F/D, pas d'instructions compressées, un seul cœur.
- PMP à 4 entrées. `mcycle` et `minstret` se lisent 0.
- Lent et gros : 5,8 MHz, ≈ 50 000 LUT4 (60 % d'un ECP5-85k), à cause du diviseur combinatoire.

**Du matériel**
- **Jamais exécuté sur une vraie puce.** Tout ce qui est en dessous du Verilog est simulé.
- L'ASIC est une étude du cœur seul : pas de plots, pas de système autour, pas de fabrication.
- Le timer est un oracle dans la preuve ; les périphériques sont vérifiés contre une spécification écrite ici.

**Du projet**
- Reproduire les preuves demande Linux ou WSL2, ≈ 3 h et 11 Go de mémoire.
- Second vérificateur : `rocqchk` accepte chaque bibliothèque de preuves : noyau (175 modules) au dernier contrôle, autres groupes à la date indiquée par ligne ([docs/trust-reduce/rocqchk-tout.txt](docs/trust-reduce/rocqchk-tout.txt)). Environnement figé : [env/Containerfile](env/Containerfile), image non construite.
- Licence : [Apache License 2.0](LICENSE) (usage libre, y compris commercial ; licence de brevets incluse ; voir aussi [NOTICE](NOTICE)). Les dépendances (CompCert, lui non commercial, bedrock2, Kami…) gardent leurs licences ; CompCert (INRIA) : usage non commercial, usage commercial sous licence AbsInt ; il n'est pas redistribué ici (sous-module : simple pointeur de commit).
- Outils : développé avec l'assistance de Claude (Anthropic) ; chaque résultat annoncé est vérifié par Rocq, non par confiance dans l'assistant.

## Ce qui peut encore être amélioré

Par coût croissant. Rien ici ne demande d'idée nouvelle avant la ligne « recherche ».

<details>
<summary>La liste complète</summary>

| Amélioration | Ferme | Coût |
|---|---|---|
| Essai sur une carte ECP5 (flux binaire à reconstruire pour les 64 Kio, [hw/fpga/README.fr.md](hw/fpga/README.fr.md)) | premier contact avec le silicium (T5, T10) | une carte, quelques jours |
| Temps des cellules sky130 : les autres cellules et les bascules (10 cellules faites, aux trois coins) | cohérence du PDK au-delà de 10 cellules | heures de calcul |
| Second lecteur pour `system.v`, `RegFile.v` et les opérateurs `* / %` (Icarus ne les synthétise pas) | le reste de Yosys, pour ce dessin (T4) | semaines |
| Borne en instructions sur le logiciel, à multiplier par les 9 cycles par instruction du matériel | le temps de réponse du système (T14) | semaines |
| Lien `system.v` ↔ modèle Kami `sysMem` à la taille déployée de 32 Kio (fait à 256, 512 et 1 024 octets ; `bsc` dépasse 24 Go de mémoire à 32 Kio) | T6 | hors de portée de cette voie |
| Diviseur multi-cycle | fréquence et surface | semaines, preuves à reprendre |
| Pas complet Sail assemblé pour tout mot d'instruction, levée des hypothèses des pas | T2 | mois |
| CompCert relié à riscv-coq au-delà de la première réception du consommateur (CompCert bloque au `sw` vers le port), assembleur vérifié | T7, T8 | mois, recherche |
| Second noyau de preuve indépendant | T1 | non faisable aujourd'hui ([docs/second-noyau.md](docs/second-noyau.md)) |

</details>

Irréductible : la fonderie, la physique de la puce, et le fait qu'une spécification de référence ne se prouve pas.

## État du développement

`main` porte les théorèmes ci-dessus, dont le journal de sortie avec interruptions (sans hypothèse). Les chantiers en cours vivent sur des branches et n'entrent dans `main` qu'après vérification en clone neuf :

| Chantier | État |
|---|---|
| Interruptions asynchrones et mémoire de 64 Kio | dans `main` : 175 modules construits, 0 échec, seuls axiomes `propositional_extensionality`, `functional_extensionality_dep` et `eq_rect_eq` ; les 19 modules de la famille « interruptions désactivées » (`KHw*`, `KServed`, `KSpecRun`, `KLive`, `KBound*`, `KResetN`, `KSafeN`…) sont écartés du build par défaut. Reste à faire : reporter vivacité et borne en cycles sur la version avec interruptions |
| Démarrage sécurisé Ed25519 | hors de ce dépôt, non vérifiable ici : vérification de signature prouvée (31 160 octets RV32IM, 760 tests croisés) ; composition avec le noyau en cours |
| Contrôles du dépôt | `claims-check` : 40 chiffres de la documentation liés à leur source, 0 écart (3 se vérifient seulement en clone neuf) ; mutation du Verilog engendré : 52 mutants sur 53 rejetés à l'étage d'exécution, le dernier est équivalent ([docs/mcy.md](docs/mcy.md), `scripts/mcy-top.sh`) |

## En chiffres

| | |
|---|---|
| Processeur | RV32IM + Zicsr, pipeline à 4 étages, traps précis, interruption du timer, PMP sur les données et le fetch |
| FPGA ECP5-85k | ≈ 50 000 LUT4, 5,8 MHz |
| ASIC sky130 (étude) | 5,83 mm², 7,3 MHz au coin typique, DRC KLayout sans erreur |
| Conformité | riscv-arch-test : 55/55 identiques à Sail |
| Co-simulation | 1 100 programmes aléatoires rejoués sans écart contre la spécification extraite des théorèmes |
| Reproduction | depuis zéro : 2 h 53 sur 6 cœurs |

## Installation

**Prérequis** : Linux ou WSL2 avec **Ubuntu 24.04** (`env/setup-ubuntu.sh` refuse les autres versions), x86-64, au moins 11 Go de RAM pour WSL (valeurs dans `env/wslconfig.example`), plusieurs Go de disque, un accès réseau. Sous Windows, suivre d'abord [docs/setup-wsl.md](docs/setup-wsl.md) et cloner dans l'ext4 de WSL (`~/…`), jamais sous `/mnt/c` : `scripts/j0-build.sh` refuse d'y tourner.

Toutes les versions sont épinglées dans [`env/versions.env`](env/versions.env) : OCaml **4.14.2**, Rocq **9.2.0** (`rocq-core` + `rocq-stdlib`) dans le switch opam **`riscv-verified`**, bedrock2 `f3d6551`, CompCert 3.18 (`14d6160`), Bluespec `bsc` 2026.07.1. Ne jamais lancer `opam upgrade` dans ce switch.

```bash
git clone https://github.com/aizelin/aizelin.git ~/risc-v
cd ~/risc-v
bash env/setup-ubuntu.sh       # paquets apt (demande sudo), opam, switch riscv-verified, Rocq 9.2.0
```

<details>
<summary>Phases séparées, bsc et CompCert</summary>

Les deux phases peuvent aussi tourner séparément : `sudo bash env/setup-ubuntu.sh apt`, puis `bash env/setup-ubuntu.sh opam` en utilisateur normal.

`setup-ubuntu.sh` n'installe ni `bsc` ni CompCert : les étapes 1 à 3 ci-dessous n'en ont pas besoin. Ils servent à la démonstration (`scripts/demo.sh`) et à la régénération du Verilog (`scripts/regen-verilog.sh`), pour `bsc` : `bash env/setup-bsc.sh` ; au rejeu T8 (`scripts/t8-validate.sh`), pour CompCert : `bash scripts/setup-compcert.sh`.

</details>

## Utilisation

**Voir le processeur travailler** (Python 3 seulement, sans build) :

```bash
python3 -m http.server 8765 --directory lab
```

puis ouvrir `http://localhost:8765`. [Aizelin Lab](lab/README.fr.md) rejoue une exécution réelle du Verilog : la carte en 3D, le pipeline cycle par cycle, et pour chaque événement les énoncés Rocq qui le couvrent (traces d'une image antérieure, différente de celle des théorèmes).

**Vérifier les preuves** (depuis le clone, dans cet ordre) :

| Étape | Commande | Durée (6 cœurs) | Résultat attendu |
|---|---|---|---|
| 1. Socle : Kami, bedrock2, processeur, `patches/` | `bash scripts/j0-build.sh` (`JOBS=4` si la mémoire manque) | ≈ 1 h 45 | se termine par `Print Assumptions end2end_lightbulb` : les 3 axiomes standard ; journaux dans `tmp/` |
| 2. Noyau, image, théorèmes finaux | `bash scripts/kernel-build.sh ~/risc-v` | ≈ 1 h | un `Print Assumptions` par résultat principal ; résumé dans `~/kernel-build/kernel-build.summary` ; code de sortie 0 |
| 3. Fidélité du Verilog engendré | `bash scripts/fid-gen.sh --controle` | quelques minutes | `fid_check: 24 règles, 23 traduites par tosv, 0 échec(s) de rule_ok` |

Par défaut, `kernel-build.sh` saute les modules de `DEFAULT_EXCLUDE`, en tête du script (la famille `KHw*` du niveau matériel, valable sans interruptions et qui ne se construit pas sur le `main` actuel) ; `EXCLUDE="" bash scripts/kernel-build.sh ~/risc-v` tente tout. `bash scripts/kernel-build.sh --dry-run ~/risc-v` liste ce qui serait construit. Les axiomes de chaque résultat doivent correspondre à [docs/tcb.md](docs/tcb.md).

**Contrôles rapides** (moins d'une minute) :

```bash
make check                        # cohérence du dépôt et de env/versions.env
bash scripts/repro-env.sh check   # versions de Rocq, bsc, Yosys… = env/versions.env ; compile un fichier du noyau et le passe à rocqchk
python3 scripts/check-docs.py     # documentation bilingue et liens
```

**Faire tourner le système en simulation** : après les étapes 1 et 2, `bash scripts/demo.sh` assemble l'image et l'exécute sur le Verilog régénéré sous Verilator (prérequis en tête du script). Flux FPGA et ASIC : [docs/README.fr.md](docs/README.fr.md). Une recette de conteneur est dans `env/Containerfile` (`bash scripts/repro-env.sh image`).

## Documentation

| Pour… | Lire |
|---|---|
| comprendre le projet en vingt minutes | [docs/rapport-aizelin.md](docs/rapport-aizelin.md) |
| savoir exactement ce qui est supposé | [docs/tcb.md](docs/tcb.md) |
| suivre la chaîne maillon par maillon | [docs/chaine-de-confiance.md](docs/chaine-de-confiance.md) |
| le théorème final | [docs/j8-theoreme-final.md](docs/j8-theoreme-final.md) |
| tout le reste, classé par thème | [docs/README.fr.md](docs/README.fr.md) |

<details>
<summary>Arborescence du dépôt</summary>

```
proofs/    preuves Rocq : priv/ (spécification privilégiée, processeur), kernel/ (noyau, image, théorème final), fid/ (fidélité du Verilog)
patches/   modifications de Kami, bedrock2 et riscv-coq
hw/        Verilog écrit à la main, flux FPGA et ASIC
sw/        micronoyau, stubs assembleur, programmes C
verif/     propriétés formelles, générateur de tests, traces
scripts/   construction, synthèse, tests, vérifications
lab/       Aizelin Lab
docs/      documentation
```

</details>

## Contribuer, citer

Règles de contribution : [CONTRIBUTING.fr.md](CONTRIBUTING.fr.md). Signaler une faille de preuve ou de matériel : [SECURITY.fr.md](SECURITY.fr.md). Citer : [CITATION.cff](CITATION.cff).

Aizelin s'appuie sur [bedrock2](https://github.com/mit-plv/bedrock2), Kami et riscv-coq (MIT PLV), [CompCert](https://compcert.org) (INRIA, AbsInt), le modèle [Sail](https://github.com/riscv/sail-riscv) de RISC-V International, Yosys, nextpnr, SymbiYosys, Verilator, LibreLane et le PDK sky130. Références : [docs/references.md](docs/references.md).

<sub>*Aizelin* rend hommage au sculpteur Eugène-Antoine Aizelin (1821-1902), sans lien avec lui ni ses ayants droit.</sub>
