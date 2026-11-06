<div align="center">

# Aizelin

**Une pile informatique vérifiée par étapes, du processeur au programme.**
Un processeur RISC-V prouvé conforme à sa spécification, un micronoyau prouvé, des programmes compilés par des compilateurs prouvés. Le tout visé sur FPGA (synthèse et placement-routage faits, pas encore d'essai sur carte) ; ce que la preuve ne couvre pas (extraction, synthèse, périphériques…) est listé dans [docs/tcb.md](docs/tcb.md).

[github.com/aizelin](https://github.com/aizelin) · RISC-V RV32IM · Rocq / Kami · bedrock2 · CompCert · Yosys / nextpnr · ECP5

**Français** · [English](README.en.md)

</div>

> **Nouveau : [More → Aizelin Lab](#more--aizelin-lab-voir-le-processeur-travailler)** — une carte FPGA en 3D dont chaque composant s'explique, le processeur dont chaque bloc s'allume cycle par cycle, une instruction suivie de la mémoire jusqu'à l'écran, au choix de huit programmes ; et en mode détaillé, le processeur qui s'allume instruction par instruction, pas-à-pas, mémoire en direct, micronoyau « comme un film », mode sécurité, et le lien de chaque événement avec les preuves (fait en mode Laboratoire le 2026-10-28 ; reste la carte FPGA). C'est la section placée juste avant « Organisation du dossier », vers la fin de ce fichier.

---

## Sommaire

[Le projet en un coup d'œil](#le-projet-en-un-coup-dœil) · [Pour qui ne connaît pas la technique](#pour-qui-ne-connaît-pas-la-technique) · [Les briques](#les-briques) · [État du projet](#état-du-projet-mis-à-jour-le-2026-11-06) · [Ce qui est fait](#ce-qui-est-fait) · [Ce qui reste](#ce-qui-reste) · [Choix structurants](#choix-structurants-et-pourquoi) · [Limites connues](#limites-connues-ce-que-la-preuve-ne-couvre-pas) · [Pistes d'amélioration](#pistes-damélioration) · [**More : Aizelin Lab**](#more--aizelin-lab-voir-le-processeur-travailler) · [Organisation du dossier](#organisation-du-dossier) · [Démarrer](#démarrer)

## Le projet en un coup d'œil

```
Programmes C ──CompCert──┐
Micronoyau ──bedrock2────┴─► binaire RV32 ──(riscv-coq : spec ISA)──◄── processeur Kami (preuve de raffinement)
                                                                          │ extraction
                                                                          ▼
                                                           Bluespec → Verilog (RTL) ──Yosys──► netlist de portes ──nextpnr──► FPGA ECP5 (ASIC en étendu)
```

Chaque flèche est soit un théorème Rocq, soit un écart explicitement listé dans [docs/tcb.md](docs/tcb.md). Ce document est la mesure de l'honnêteté du projet : **tant qu'un écart n'est pas fermé, il y figure**. On n'écrit jamais « vérifié de bout en bout » sans citer la liste d'axiomes de `docs/tcb.md`.

| | |
|---|---|
| **Processeur** | RV32I + M + Zicsr, traps précis, interruption du timer, PMP à 4 entrées (données **et** fetch) |
| **Preuves** | 3 axiomes standard pour le socle (`end2end_lightbulb`) et pour le théorème final `KHw.hw_system` ; 2 pour la partie logicielle seule (`KFinalC.system_from_reset_C`) ; aucun lemme admis ni axiome non standard |
| **Silicium** | ≈ 50 000 LUT4 sur ECP5-85k, 5,8 MHz, simulation aux portes identique au RTL |
| **Logiciel** | micronoyau (processus, messages, tourniquet) + 2 programmes C en mode U |
| **Tests** | riscv-arch-test (I, M, `privilege`) : 55 tests, même signature que Sail sur les 55 et que QEMU sur 54 (le 55ᵉ ne diffère que par une adresse absolue) ; tests différentiels aléatoires contre une référence indépendante |
| **Théorème final** | `KHw.hw_system` : toute exécution du processeur pipeliné Kami (celui extrait en Verilog) depuis la mise sous tension, avec l'image réelle en mémoire, est celle d'une machine dont toute exécution enchaîne autant de phases du système que l'on veut ; avec le lien abstrait de chaque phase (la même exécution `KIso.CRun` pour toutes les phases, isolation abstraite applicable) : `KHwL.hw_system_abs` ; avec l'isolation mémoire de chaque phase (aucun processus n'écrit dans la RAM de l'autre) : `KHwIso.hw_system_iso` ; ce que le système écrit sur son port de sortie (exactement un préfixe de « Hello from CompCert\n » répété, rien d'autre) : `KHwOut.hw_output` ; et qu'elle avance (sur la machine de spécification, pour tout `n`, toute exécution écrit `n` caractères) : `KLive.system_output_live`, et depuis tout point d'une trace du processeur la suite de la sortie est inévitable au niveau de la spécification : `KHwLive.hw_output_live` ; et le processeur pipeliné lui-même la produit : toute trace depuis la mise sous tension se prolonge en une trace qui écrit autant de caractères du message qu'on veut, et rien d'autre : `KHwProg.p4mm_output_progress`, `KHwProg.hw_output_progress` ; partie logicielle seule : `KFinalC.system_from_reset_C` |

## Pour qui ne connaît pas la technique

On construit un petit ordinateur dont le processeur n'est pas seulement *testé* : on a *démontré par ordinateur* qu'il fait exactement ce que sa description officielle dit. Le travail consiste à lui ajouter, une par une, les capacités qu'il faut pour faire tourner un vrai système (multiplication, gestion des accidents, interruptions, horloge, puis protection de la mémoire), en refaisant la démonstration à chaque ajout. Un test montre qu'un bug n'a pas été trouvé ; une preuve montre qu'il n'existe pas, dans le cadre de ses hypothèses, que le projet liste noir sur blanc.

## Les briques

Le nom **Aizelin** désigne l'ensemble de la pile. Chaque couche porte un nom de travail, pour parler de l'une sans l'autre :

| Brique | Rôle | Où |
|---|---|---|
| **Aizelin Core** | le processeur RISC-V prouvé (Kami → Verilog → portes → FPGA) | `proofs/priv/`, `hw/`, `patches/kami/` |
| **Aizelin Kernel** | le micronoyau prouvé (bedrock2) et son modèle d'exécution | `sw/kernel/`, `proofs/kernel/` |
| **Aizelin User** | les programmes utilisateur compilés par CompCert | `sw/user/` |
| **Aizelin Lab** *(mode Laboratoire)* | l'interface qui montre le processeur et le noyau travailler : rejeu instruction par instruction d'une exécution simulée, chaque événement relié aux énoncés Rocq qui le couvrent ([lab/](lab/README.md)) | voir [More](#more--aizelin-lab-voir-le-processeur-travailler) |

## État du projet (mis à jour le 2026-11-06)

| Jalon | Sujet | État |
|---|---|---|
| J0 | Environnement (WSL2, opam, bedrock2 qui compile) | **fait** (2026-10-10) |
| J1b | Fermer les écarts de preuve du socle (preuves désactivées, lemmes admis) | **fait** (2026-10-10) : plus aucun axiome non standard |
| J1 | Reproduction de la démo ampoule + audit d'écarts | **fait** (2026-10-12) |
| J2 | RTL → portes, équivalence, FPGA | **en grande partie** : synthèse, placement-routage, simulation aux portes, tests d'architecture ; l'équivalence non bornée RTL↔netlist n'a pas abouti (C3 : eqy, ABC, rIC3 sans verdict ; contrôle borné à 140 cycles depuis le reset avec M) ; restent RVFI/riscv-formal et un essai sur carte |
| J3 | Extensions du CPU | **fait** : M, Zicsr, traps précis, interruptions (timer ; logicielles jusqu'à `isa-conf`, 2026-10-29, où `mip.MSIP` passe en lecture seule comme le veut l'ISA), protection mémoire PMP sur les données et sur le fetch (C4b), reconfigurée par processus (C4a) ; T-priv démontré |
| J4 | Modèle d'exécution du noyau | **fait** : `trap_entry`, `trap_exit`, tremplin prouvés au niveau ISA |
| J5 | Micronoyau prouvé | **fait** : noyau bedrock2 prouvé contre une spécification abstraite, compilé, théorème d'isolation |
| J6 | Programmes utilisateur CompCert | **fait** : deux processus qui échangent un message à travers le noyau, démo sur le RTL (Verilator), validateur de traduction, `boot.s` prouvé, confinement du mode U |
| J7 | Pont CompCert ↔ riscv-coq | **fait pour le périmètre « binaire des deux programmes »** : `UT` prouvé sur le code machine, relié au bouclage des phases ; sûreté du noyau `KSafe imgP` démontrée (J8 B3) |
| J8 | Théorème de bout en bout | **composé avec le processeur (2026-10-25)** : `KHw.hw_system` — toute trace du processeur pipeliné `p4mm` depuis la mise sous tension, mémoire initialisée avec l'image, est le journal MMIO d'une machine qui satisfait l'invariant du système (3 axiomes standard), avec le lien abstrait de chaque phase dans `KHwL.hw_system_abs`, l'isolation mémoire des processus dans `KHwIso.hw_system_iso` et la sortie dans `KHwOut.hw_output` (C6 : le port 0x1001200c ne reçoit que `msg[0] << 16`, `msg[1] << 16`, … dans l'ordre, préfixe du message répété) ; sa vivacité dans `KLive.system_output_live` (C7, sur la machine de spécification), depuis tout point d'une trace du processeur dans `KHwLive.hw_output_live`, et sur le processeur pipeliné lui-même dans `KHwProg.p4mm_output_progress` (T14, 2026-10-27 : toute trace se prolonge en une trace qui écrit au moins `n` caractères, pour tout `n`) ; partie logicielle : `KFinalC.system_from_reset_C` (2026-10-24) : depuis tout état de reset (pc 0, mode M, CSR valides, registres définis) dont la RAM est égale aux octets de `program0..3.hex` transcrits en Coq, toute exécution traverse `boot.s`, atteint un bon état, et toute exécution depuis cet état enchaîne autant de phases complètes qu'on veut (`LiveC` : les phases sont celles de l'exécution ; l'ancien `system_from_reset`/`Live` ne reliait que la première, constat et correction du 2026-10-24 dans `docs/tcb.md`) ; l'état initial du processeur Kami est relié à cette machine de reset (`KamiPrivEnd.prelated_init`, `p4mm_priv_sound` : T-priv sur toute exécution depuis la mise sous tension) ; la composition des deux est `KHw.hw_system` |
| J9 | ASIC (étendu) | **étude faite (2026-11-02)**, sans fabrication : cœur placé-routé avec LibreLane et sky130 (mémoire d'instructions de 16 Kio en macros SRAM), 5,83 mm², 7,3 MHz au coin typique, routage et DRC KLayout sans erreur, simulation aux portes identique au RTL ; le 2026-11-05, DRC Magic par tuiles (partielle : 360 violations `li.6`, toutes dues à l'allègement du dessin, macros SRAM exclues) et LVS KLayout allégé (netlists concordantes) ([docs/j9-asic.md](docs/j9-asic.md)) |
| Lab | Aizelin Lab (visualisation) | **étapes 1 à 4 faites (2026-10-27)** : trace des retraits tirée de la simulation Verilator (`verif/lab/tb_lab.v`, `scripts/lab-trace.sh`), page de rejeu `lab/index.html` (instruction, registres, mémoire, sortie, appels système et changements de processus, pas-à-pas, points d'arrêt) ; étape 6 faite pour les événements du système (2026-10-28) ; **vue 3D** le même jour (carte et puce cliquables, blocs allumés cycle par cycle, instruction suivie jusqu'au PC, visite guidée, cinq programmes nus et programme écrit dans la page via `scripts/lab-serve.py`, tous confrontés à la spécification extraite et à Sail), puis design « fiche technique et plan bleu », descente jusqu'au silicium sur le placement réel, simulateur WebAssembly et assembleur dans la page, et mode anglais ; puis (2026-10-29) programmes nus aux portes, quiz, export en une page autonome (`scripts/lab-export.py`), pipeline de toute la démonstration et un sixième programme nu, `pmp` (mode utilisateur et PMP, fautes d'accès) ; puis (2026-10-30) un septième, `minuteur` (interruptions du timer sans accès au CLINT, rejouées contre la spécification et Sail), et un huitième, `asynchrone` (une interruption qui tombe parmi des accès mémoire, prise à l'instruction suivante) ; étape 5 (carte FPGA) à faire, voir [More](#more--aizelin-lab-voir-le-processeur-travailler) |
| Spec | Spécification exécutable | **faite (2026-10-28)** : le pas de la spécification privilégiée, calculé et prouvé conforme (`SpecExec`), extrait en OCaml ; il rejoue les exécutions simulées du Verilog (deux traces du Lab, 1 100 programmes aléatoires : aucun écart), exécute 55 tests riscv-arch-test dont 54 avec les mêmes signatures que QEMU (le 55e ne diffère que par une adresse absolue ; `fence` et `misa` modélisés le 2026-10-28, [cadrage](docs/misa-fence-cadrage.md)), et tout calcul depuis l'image vérifiée n'écrit qu'un préfixe du message (`KSpecRun.spec_run_output`) ; [docs/spec-executable.md](docs/spec-executable.md). **Confrontée au modèle officiel Sail** (même jour) : mêmes signatures sur les 55 tests, même mémoire finale sur 1 000 programmes aléatoires du domaine commun, écarts à l'ISA hors de ce domaine listés ; [docs/spec-sail.md](docs/spec-sail.md) |

Détail, dates et critères de sortie : [PLAN.md](PLAN.md). Rapport de synthèse pour un lecteur extérieur au projet : [docs/rapport-aizelin.md](docs/rapport-aizelin.md). Journaux techniques : [docs/j3b-zicsr-traps.md](docs/j3b-zicsr-traps.md), [docs/j4-modele-noyau.md](docs/j4-modele-noyau.md), [docs/j5-micronoyau.md](docs/j5-micronoyau.md), [docs/j6-programmes-utilisateur.md](docs/j6-programmes-utilisateur.md), [docs/j8-theoreme-final.md](docs/j8-theoreme-final.md) (le théorème final : chaîne, invariants, hypothèses, reproduction).

## Ce qui est fait

- **Socle réellement vérifié.** Le théorème de la démo bedrock2 (`end2end_lightbulb`) publié par l'amont dépendait d'un axiome « tricheur » et de 4 lemmes admis. On a réactivé 19 preuves désactivées, réparé 2 fichiers, démontré les 4 lemmes. Résultat : **3 axiomes standard de logique classique**, rien d'autre.
- **Chaîne matérielle.** Kami → Bluespec → Verilog (identique en simulation au Verilog livré de 2020), synthèse Yosys, placement-routage nextpnr (ECP5-85k), simulation aux portes, équivalence RTL↔netlist seulement bornée (12 cycles sans M, 140 cycles depuis le reset avec M, mémoire programme coupée ; aucune équivalence non bornée, T4). Environ 50 000 LUT4, 5,8 MHz.
- **Processeur privilégié.** Extension M, Zicsr, traps précis, interruption du timer (`mip.MSIP` en lecture seule depuis `isa-conf`), PMP à quatre entrées. Deux théorèmes coexistent : **T-user** (la démo, inchangée) et **T-priv** (un pas du matériel correspond à un pas de la spécification privilégiée). Tests différentiels aléatoires contre une référence indépendante ; riscv-arch-test (I, M, `privilege`) : 54 tests sur 55 identiques à QEMU, le dernier ne différant que par une adresse absolue. `misa` se lit `0x40101100` (RV32, I, M, mode U).
- **Noyau.** Un micronoyau (processus, files de messages, ordonnanceur en tourniquet) écrit en bedrock2, prouvé contre une spécification abstraite, compilé par `compiler_correct`, avec les stubs d'entrée/sortie de trap et `boot.s` prouvés au niveau ISA. La conformité du code compilé, du cycle d'une trap (`trap_cycle`) et du confinement du mode utilisateur par la PMP (`user_phase_cycle`) est démontrée, avec 2 axiomes standard.
- **Programmes utilisateur.** Un producteur et un consommateur écrits en C, compilés par CompCert, tournent en mode U sous PMP et échangent « Hello from CompCert » caractère par caractère ; la démo s'exécute sur le RTL. Un **validateur de traduction** (décodeur de riscv-coq) vérifie que les binaires contiennent exactement les instructions des `.s`.
- **Sûreté des programmes (J7).** Pour ces deux binaires, toute exécution en mode U se termine par un trap pris à l'un des quatre `ecall`, avec les registres et la mémoire attendus (`user_UT`). Cette preuve est branchée sur le bouclage : à partir de `boot.s`, toute exécution enchaîne autant de phases complètes (programme utilisateur, cycle du noyau) qu'on veut, et ce sont les phases de l'exécution (`KChain9.liveC_all`, `KFinalC.system_from_reset_C` ; l'ancien `boot_live2`/`Live` ne reliait que la première, voir `docs/tcb.md`).
- **Théorème de bout en bout, composé avec le processeur (J8).** Toute trace du processeur pipeliné Kami depuis la mise sous tension, mémoire initialisée avec l'image réelle, est le journal d'une machine qui satisfait l'invariant du système (`KHw.hw_system`). Aucun processus n'écrit dans la RAM de l'autre (`KHwIso.hw_system_iso`). Le port de sortie ne reçoit qu'un préfixe de « Hello from CompCert » répété (`KHwOut.hw_output`), et toute trace se prolonge en une trace qui en écrit autant de caractères qu'on veut (`KHwProg.hw_output_progress`, T14 clos le 2026-10-27). Axiomes : les 3 standard, dans le cadre des écarts de `docs/tcb.md`.
- **Aizelin Lab.** Une page web locale rejoue une exécution simulée du processeur : une carte FPGA en 3D dont chaque composant s'explique, le processeur dont les blocs s'allument cycle par cycle, une instruction suivie jusqu'à l'écran du PC, une visite guidée ; et, en mode détaillé, pipeline, registres, mémoire, appels système du noyau, sortie, mode sécurité où la PMP refuse un accès. On choisit le programme : l'image vérifiée, huit programmes nus, ou le sien, écrit dans la page et simulé sur le Verilog, par un service local ou dans le navigateur même (Verilog compilé en WebAssembly). En français ou en anglais ([lab/](lab/README.md)).
- **Programmes aux portes.** Le processeur final (M, traps, PMP, `isa-conf2` compris), synthétisé pour l'ECP5, exécute les huit programmes nus du Lab avec les mêmes sorties, aux mêmes instants, que le RTL, interruptions du timer comprises (2026-11-03) ; dans sa version d'avant `isa-conf`, il exécutait aussi les programmes aléatoires du test différentiel (CSR, traps, interruptions logicielles et de timer, mode U, PMP) avec la même mémoire finale au même cycle ([docs/j2-synthese-ecp5.md](docs/j2-synthese-ecp5.md) §3 quinquies et §3 sexies) : une simulation, pas une preuve (T4 reste ouvert).
- **Spécification exécutable.** Le pas de la spécification privilégiée est aussi un programme, prouvé conforme à la spécification des théorèmes (`SpecExec.exec_step_outcome`, `exec_step_sound`) et extrait en OCaml. Il rejoue les exécutions simulées du Verilog engendré : sur la démo, 53 972 instructions, 34 000 écritures de registre et 46 caractères identiques ; sur une image modifiée, les mêmes 31 fautes PMP ; sur 1 100 programmes aléatoires (CSR, traps, interruptions, mode U, PMP), les mêmes registres, les mêmes octets rangés sur le bus, les mêmes traps et interruptions. Elle exécute aussi 55 tests riscv-arch-test (I avec `fence`, M, `privilege` avec ses traps), dont 54 avec les mêmes signatures que QEMU et le dernier comme le matériel ([docs/spec-executable.md](docs/spec-executable.md), `scripts/spec-check.sh`, `scripts/spec-random.sh`, `scripts/arch-test.sh`). Et le modèle officiel de RISC-V International, Sail, configuré comme le cœur, donne sur ces 55 tests la même signature que le matériel et la spécification, et la même mémoire finale sur 1 000 programmes aléatoires ; la confrontation a mis au jour, hors de ce domaine, des écarts de la spécification à l'ISA, désormais listés ([docs/spec-sail.md](docs/spec-sail.md)).

## Ce qui reste

1. ~~`KSafe`~~ **fait (2026-10-22, `KSafeImg.ksafe_img`)** ; ~~lien aux octets du `.hex`~~ **fait (2026-10-24, `KImageHex2.dynboot_hex` sur les octets transcrits ; `scripts/check-image.py` reste un contrôle indépendant)**.
2. ~~**J8**~~ **fait** : le système est composé avec le processeur pipeliné Kami (`KHw.hw_system`, 2026-10-25), avec le lien abstrait de chaque phase, l'isolation mémoire des processus, la sortie (C6), sa vivacité (C7) et la progression du processeur lui-même (T14, `KHwProg.p4mm_output_progress`, 2026-10-27). Restent hors de la preuve les écarts de [docs/tcb.md](docs/tcb.md) : spécification privilégiée écrite à la main (T2), extraction Kami → Verilog (T3 ; atténué le 2026-10-31 : chaque étage du Verilog engendré — fetch, décodage, exécution avec M, mémoire, contrôle, retrait, traps, CSR — est confronté règle par règle à l'ISA, aux règles de Kami et à la spécification privilégiée par SymbiYosys, et l'invariant des époques est prouvé par induction, [docs/t3-m-formel.md](docs/t3-m-formel.md) ; puis l'ordonnanceur de `bsc` vérifié le 2026-11-03 et la fidélité des 24 règles de `mkTop.v` à celles de `p4mm` le 2026-11-04 ; T3 reste ouvert, atténué : son état exact est dans `docs/tcb.md`), synthèse (T4, T5), périphériques de `system.v` (T6 ; atténué le 2026-10-30 : RAM, CLINT, décodage, émetteur série et files `FIFO2` de `Top.bsv` vérifiés formellement par SymbiYosys, la RAM contre la mémoire de Kami, et le processeur engendré prouvé respecter le protocole de `system.v`, puis la composition des deux prouvée d'un bloc, [docs/t6-system-formel.md](docs/t6-system-formel.md)) ; la transcription `.hex` → Coq est contrôlée par `hex-to-coq.py --check`, pas prouvée.
3. **J2 restant** : équivalence non bornée, RVFI + riscv-formal, UART, essai sur carte (ECP5-5G Evaluation Board choisie le 2026-10-30, pas encore reçue ; flux binaire construit sur le Verilog final, [hw/fpga/README.md](hw/fpga/README.md)).
4. **Aizelin Lab** : étapes 1 à 4 faites le 2026-10-27 ([lab/](lab/README.md)) ; étape 6 faite pour les événements du système le 2026-10-28 (chaque retrait relié à ses énoncés, chaque passage dans le noyau confronté sur la trace à `Kernel.kernel_trap_ok` et `AbsKernel.step` : 183 sur 183 dans la démo) ; vue 3D, visite guidée et programmes (nus ou écrits dans la page) le même jour ; restent les traces tirées de la carte FPGA (étape 5) et, pour l'étape 6, le code compilé du noyau instruction par instruction, voir [More](#more--aizelin-lab-voir-le-processeur-travailler).
5. ~~**J9**~~ **étude faite (2026-11-02)** : ASIC, [docs/j9-asic.md](docs/j9-asic.md) ; LVS KLayout allégé fait le 2026-11-05 (netlists concordantes, macros SRAM en boîtes noires) ; DRC Magic faite par tuiles le 2026-11-05 (360 violations `li.6`, toutes dues à l’allègement ; macros SRAM exclues) ; reste une DRC Magic du dessin complet (machine trop petite) et, pour fabriquer, une navette (§8 du même document).
6. ~~**Spécification** : modéliser `misa` et `fence`~~ **fait (2026-10-28, [cadrage](docs/misa-fence-cadrage.md) §5)** : `misa` se lit `0x40101100` dans le matériel et la spécification (au lieu de `0xFFFFFFFF` et d'un échec de plateforme), `fence` est un nop dans riscv-coq ; preuves des CSR et de T-priv reprises ; toute la suite `privilege` de riscv-arch-test est exécutée par la spécification.
7. **Fin de projet** (2026-11-06 ; détail dans la section « Fin de projet : ce qui reste » de [PLAN.md](PLAN.md)) : T3 reste ouvert, atténué (palier 8 de l'imprimeur fusionné ; l'afficheur du texte reste hors preuve) ; Aizelin Lab déjà refait sur le Verilog final d'`isa-conf2` (2026-11-03), à rafraîchir seulement si le Verilog est régénéré ; essai sur la carte ECP5-5G Evaluation Board, que l'utilisateur doit recevoir ; reproduction finale complète depuis un clone neuf (`scripts/kernel-build.sh` : 12 h 05 relevées pour T14.5) ; migration vers `github.com/aizelin`, à créer par l'utilisateur ; pistes non lancées : équivalence RTL↔netlist non bornée (T4), RVFI + riscv-formal (mis de côté), flux ASIC `core10` ; hors de portée : temps réel, `mcycle`/`minstret`, extensions F et D.

## Choix structurants (et pourquoi)

- **Socle** : [mit-plv/bedrock2](https://github.com/mit-plv/bedrock2) (CPU Kami à 4 étages prouvé équivalent à riscv-coq, compilateur bedrock2 → RISC-V prouvé, théorème de la démo « ampoule »). On le reproduit puis on l'étend. → [ADR-0001](docs/decisions/ADR-0001-socle-bedrock2.md)
- **Silicium** : FPGA ECP5 d'abord (chaîne libre), ASIC ensuite. → [ADR-0002](docs/decisions/ADR-0002-cible-fpga-ecp5.md)
- **Compilateurs** : bedrock2 pour le noyau, CompCert pour les programmes utilisateur. → [ADR-0003](docs/decisions/ADR-0003-compilateurs.md)
- **Environnement** : WSL2 + Ubuntu 24.04, versions épinglées (Rocq 9.2.0, OCaml 4.14.2, bedrock2 `f3d6551`, CompCert 3.18). → [ADR-0004](docs/decisions/ADR-0004-environnement-wsl2.md)
- **Isolation par traps matériels** (option A de l'[ADR-0005](docs/decisions/ADR-0005-isolation-apres-j3a.md)) plutôt qu'un noyau coopératif.
- **Deux théorèmes plutôt qu'un** : T-user garde le théorème de la démo intact, T-priv porte la spécification privilégiée ; on ne casse jamais ce qui est déjà prouvé.
- **Division combinatoire à un cycle** pour l'extension M : le plus simple à prouver ; prix : fréquence ≈ 6 MHz.
- **Spécification permissive des interruptions** : le matériel *peut* retarder une interruption ; aucune garantie de latence. Le fil de timer est un **oracle** : les théorèmes valent quoi que fasse le timer.
- **PMP à code non inscriptible (2026-10-21).** Le noyau compilé ne garde exécutables que les adresses de son `Rexec` ; pour que le code utilisateur le reste d'un cycle à l'autre, il y entre, donc dans l'empreinte du noyau, donc il doit être hors de portée des écritures du mode U. `boot.s` configure `[0x2000, 0x4000)` en lecture-exécution (code et rodata des deux programmes), `[0x4000, 0x10012000)` en lecture-écriture (RAM utilisateur : piles à 0x6000 et 0x8000), et le port de sortie en lecture-écriture. Prix : avec quatre entrées TOR, toute la plage `[0x4000, 0x10012000)` est inscriptible, y compris des adresses hors RAM.
- **Périmètre de J7 : le binaire des deux programmes.** On prouve `UT` directement sur les instructions décodées du code machine (vérifié contre le binaire par `scripts/check-progs.sh` et le validateur), sans sémantique CompCert : le lien « CompCert Asm ↔ binaire » reste celui du validateur. Choisi plutôt qu'un théorème de simulation général, beaucoup plus coûteux, dont ces deux programmes n'ont pas besoin.
- **Le noyau avance le `pc` sauvé de 4** (`ctxs_trap`) et `syscall` ne modifie que `a1` : c'est ce qui permet de connaître le point de reprise de chaque processus.
- **Un écart n'est jamais caché** : tout ce qui est supposé sans preuve est dans `docs/tcb.md`, et un commit qui ouvre ou ferme un écart modifie ce fichier.

## Limites connues (ce que la preuve ne couvre pas)

Liste détaillée et à jour : [docs/tcb.md](docs/tcb.md). Les principales :

- **Outils non prouvés** : le noyau de Rocq, l'extraction Kami → Bluespec, `bsc`, Yosys, nextpnr, le FPGA, l'assembleur GNU (mots de `boot.s`), CompCert (sa sémantique n'est pas reliée à riscv-coq ; ABI avec flottants que ce CPU n'a pas, programmes entiers uniquement ; licence non commerciale).
- **Spécification écrite à la main** pour les traps privilégiés, les interruptions et la PMP (riscv-coq n'en a pas) : contrôlée par tests différentiels et QEMU, pas par une preuve de fidélité. riscv-coq est patché pour les CSR PMP et pour `fence` (un nop).
- Sûreté du noyau `KSafe imgP` démontrée (J8 B3) ; disposition de l'image et état d'amorçage démontrés sur les octets réels de l'image (`KImageHex2.dynboot_hex`, 2026-10-24). `hw_ok` à la mise sous tension et registres définis : vrais de l'état initial de Kami (`KamiPrivEnd.prelated_init`), composés avec `KFinalC.system_from_reset_C` dans `KHw.hw_system` (A5, 2026-10-25) ; la transcription `.hex` → Coq est contrôlée par `scripts/hex-to-coq.py --check`, pas prouvée.
- **Isolation entre les deux processus** (C4a, C4b, C4c) : la PMP (adresses comprises) est reconfigurée à chaque changement de processus par une routine propre au processus, et vérifie données et fetch ; un processus ne lit et n'exécute que son code, n'écrit que sa pile (ou le port, pour le consommateur), et aucune exécution du système ne change la RAM de l'autre (`KHwIso.hw_system_iso`). Restent : le consommateur peut écrire toute la plage `[0x6000, 0x10013000)` (sa pile et le port, rien d'autre n'y est câblé), et le confinement des lectures et du fetch est un lemme local sur la PMP (`user_load_confined`, `user_fetch_confined`), pas un énoncé sur l'exécution ; et le modèle abstrait `KIso` suppose qu'un pas utilisateur abstrait ne change que le contexte du processus courant (`CUser`, [docs/tcb.md](docs/tcb.md)).
- **Interruptions asynchrones non modélisées** dans la sûreté du mode U (masquées en pratique) ; **aucune garantie de latence** : la sortie est un préfixe de la sortie attendue (`KHwOut.hw_output`), elle avance sur la machine de spécification (`KLive.system_output_live`), et le processeur pipeliné la produit (`KHwProg.p4mm_output_progress`, écart T14 fermé le 2026-10-27, `docs/t14-progres-pipeline.md`) : toute trace se prolonge, par une suite finie de pas de la sémantique de Kami, en une trace qui écrit au moins `n` caractères, pour tout `n`. Ce sont des pas de Kami, pas des cycles : la seule donnée temporelle est la mesure en simulation (jamais plus de 8 cycles sans retrait d'instruction sur 10 millions de cycles). Et la sémantique de Kami admet toujours une trace qui ne fait rien : que l'ordonnanceur engendré par `bsc` tire à chaque cycle toute règle activable n'est pas formalisé (écart T3).
- **Écarts à l'ISA** (volontaires, listés) : `mip.MTIP` lu à 0, `wfi` sans effet, `mtvec` direct seulement, pas de mode S ; `mcycle`/`minstret` lus 0 (pas de compteurs). **Mis au jour par le modèle officiel Sail** (2026-10-28) puis **corrigés dans le matériel et la spécification, preuves reprises** (`isa-conf`, [docs/spec-sail.md](docs/spec-sail.md) §4) : CSR inexistantes en trap (carte des 129 CSR de Sail), CSR existantes sans registre lues 0, `mip.MSIP` en lecture seule (un seul cœur : plus d'interruption logicielle), `mtvec.MODE` légalisé, `fence`/`fence.i` à champs réservés exécutés, `mtval` d'une instruction de 16 bits, `pmpcfg` W sans R légalisé. Aucun programme du système ne les exerçait. Puis (`isa-conf2`, 2026-10-30, [docs/isa-conf2-cadrage.md](docs/isa-conf2-cadrage.md)) : `sfence.vma`, `uret` et `sret` lèvent l'instruction illégale (avant : `sfence.vma` et `uret` sans effet, `sret` en mode M non définie par la spécification)  ; `mstatus.TW` écrivable (lot B) ; `mstatus.MPRV` écrivable et effectif sur la PMP des données (lot C, 2026-11-03).
- **Fréquence faible** (≈ 6 MHz), ≈ 60 % de la puce, aucun essai sur une vraie carte.
- **Reproductibilité** : build complet ≈ 90 minutes ; `scripts/j0-build.sh` non idempotent sur un arbre déjà patché ; vérifié depuis un clone neuf à chaque étape (voir `docs/tcb.md`).

## Pistes d'amélioration

- **Fréquence** : remplacer la division combinatoire par un diviseur multi-cycle (demande de caler l'étage d'exécution, donc de reprendre des preuves du pipeline), ou découper le chemin critique.
- **Surface** : réduire le nombre de LUT (division, tampons, registres privilégiés) avant d'ajouter la PMP, la puce étant déjà à ≈ 60 %.
- **Interruptions** : `mip.MTIP` lisible (registre au lieu de l'oracle seul), `mtvec` vectoriel (A3.3), interruption avant un chargement/rangement (exige le second point d'accroche de la PMP), sources externes (`MEIP`).
- **Preuves** : remplacer les sélections par numéro d'hypothèse (fragiles à chaque ajout d'un registre) par des sélections par structure ; accélérer les builds (le fichier `KamiRiscvStep.v` seul prend ≈ 15 à 35 minutes).
- **Vérification** : équivalence non bornée RTL↔netlist (`eqy`), RVFI + riscv-formal, essai sur carte ECP5-5G Evaluation Board ([hw/fpga/README.md](hw/fpga/README.md)).
- **Outillage** : rendre `j0-build.sh` idempotent, générer les patchs depuis un seul script reproductible, intégration continue qui rejoue le build propre.
- **Isolation** : plus de quatre régions PMP si le noyau l'exige ; le fetch est déjà vérifié (C4b).

---

## More : Aizelin Lab, voir le processeur travailler

> **Vue 3D (2026-10-28).** La page s'ouvre sur une carte ECP5-5G Evaluation Board en 3D : chaque composant est cliquable et s'explique, le FPGA s'ouvre sur l'intérieur du processeur, puis sur le placement réel du FPGA, une tuile, une LUT avec sa vraie table de vérité, ses transistors et le silicium. En mode *Temps réel*, chaque bloc s'allume quand il travaille, cycle par cycle ; en mode *Suivre une instruction*, un jeton lumineux suit le trajet réel d'une instruction jusqu'au terminal du PC, aux LED et à l'ampoule. On choisit le programme chargé au démarrage : l'image vérifiée, l'un de cinq programmes nus (texte, ampoule, calcul, tri, exceptions ; huit depuis le 2026-10-30), tous rejoués sans écart contre la spécification des théorèmes, ou le sien, assemblé et simulé sur le Verilog dans le navigateur. Détail dans [lab/](lab/README.md).
>
> **Statut (2026-10-28) : étapes 1 à 4 faites, étape 6 faite pour les événements du système, en mode Laboratoire.** [lab/](lab/README.md) rejoue une exécution simulée du processeur : instruction retirée et son explication, pipeline cycle par cycle avec les règles de `p4mm` qui tirent, registres, mémoire, port de sortie, appels système et changements de processus, mode sécurité (accès refusé par la PMP), frise de toute l'exécution, pas-à-pas avant et arrière, points d'arrêt. Chaque événement cite les énoncés Rocq qui le couvrent ; chaque passage dans le noyau est confronté sur la trace à `Kernel.kernel_trap_ok` (183 sur 183 dans la démonstration) ; chaque règle du pipeline est reliée à la règle de la spécification `proc` qui la simule ; et les traces fournies sont rejouées sans écart contre la spécification extraite de Coq. Reste l'étape 5 (traces de la carte FPGA). Rien ici ne change une preuve ni un fichier du processeur.

Le projet se lit avec Rocq et du Verilog. **Aizelin Lab** est une application web locale qui rend la pile compréhensible pour quelqu'un qui ne sait lire ni l'un ni l'autre : on lance un programme et on *voit* le processeur le dérouler, cycle après cycle, au lieu de lire un terminal.

### Six fonctionnalités

1. **Le processeur qui s'allume instruction par instruction.** Les blocs actifs (compteur ordinal PC, décodeur, registres, ALU, mémoire) s'illuminent à chaque cycle. Pour `12 + 30`, on voit les deux opérandes arriver dans l'ALU, le calcul se faire et le résultat repartir vers le registre destination.
2. **Le ralenti et le pas-à-pas.** Pause, avance d'un cycle, retour en arrière dans l'historique, accélération. On sélectionne une instruction et l'interface explique ce qui se passe, utile pour comprendre les erreurs et les dépendances entre instructions.
3. **La mémoire en direct.** Adresses, valeurs, registres, zones réservées au noyau et aux programmes. Quand une instruction lit ou écrit, la zone s'anime. Vue détaillée en hexadécimal et en décimal.
4. **Le micronoyau comme un film.** Plusieurs programmes s'exécutent : le noyau donne le processeur à un processus, celui-ci envoie un message, un autre le reçoit, l'ordonnanceur change de processus. Appels système, interruptions et changements de contexte deviennent visibles. Avec la démo du producteur et du consommateur, on verrait « Hello from CompCert » circuler caractère par caractère.
5. **Le mode sécurité.** On déclenche volontairement un accès mémoire interdit et on observe la réaction : détection par la PMP, trap, traitement par le noyau. L'interface indique quelle propriété est testée et renvoie vers sa preuve.
6. **La carte FPGA elle-même.** Représentation de la logique matérielle, ressources utilisées, compteurs de cycles, événements enregistrés sur la carte, et comparaison entre ce que dit la simulation et ce que fait réellement le FPGA.

### Deux modes, selon la source des données

| Mode | Source | Avantage | Difficulté |
|---|---|---|---|
| **Laboratoire** (simulation) | Le RTL tourne dans Verilator. Un petit programme de simulation collecte à chaque cycle PC, instruction, registres, état de l'ALU, accès mémoire. | On enregistre toute l'exécution et on la rejoue à volonté (retour arrière gratuit). Meilleur point de départ. | faible à moyenne |
| **Matériel** (FPGA réel) | Un module de débogage écrit une sélection de signaux et d'événements dans un tampon circulaire, envoyé au PC par USB ou UART. | Voir le vrai silicium, comparer avec la simulation. | élevée : bande passante limitée, on ne peut pas tout retransmettre à chaque cycle, il faut choisir ce qu'on enregistre |

Architecture envisagée : le simulateur écrit une **trace** (un fichier d'événements par cycle) ; une petite interface en Python ou C++ la sert à un frontend web en TypeScript. Le CPU n'est pas reconstruit : la démo Verilator existe déjà (`scripts/demo.sh`), il suffit de lui faire exporter ses signaux.

### La fonctionnalité la plus originale : relier l'animation aux preuves

Cliquer sur le bloc ALU pendant l'exécution afficherait :

- **Événement observé** : instruction de multiplication exécutée.
- **État avant / après** : valeurs des opérandes et du registre destination.
- **Spécification** : résultat attendu selon le modèle RISC-V (riscv-coq).
- **Tests** : résultats des tests différentiels et d'architecture concernés.
- **Preuve** : lien vers le théorème Rocq pertinent, quand la correspondance entre le composant et la preuve a été établie (par exemple `kamiStep_priv_sound`, `user_store_confined`, `system_from_reset_C`).

**Règle de rigueur :** une animation montre un *événement observé* ; un théorème prouve une *propriété dans le cadre de ses hypothèses*. L'interface ne doit jamais laisser croire que chaque événement affiché a été individuellement prouvé. Chaque lien vers une preuve affichera aussi ses hypothèses, tirées de [docs/tcb.md](docs/tcb.md).

### Ordre de développement proposé

| Étape | Objectif | Difficulté |
|---|---|---|
| 1 | Lire une trace Verilator et afficher PC, instruction et registres | faible à moyenne — **fait** (2026-10-27) |
| 2 | Animer les blocs et les flux de données | moyenne — **fait** (2026-10-27) |
| 3 | Ajouter la mémoire, les points d'arrêt et le rejeu | moyenne — **fait** (2026-10-27) |
| 4 | Afficher les processus et les appels système du micronoyau | moyenne à élevée — **fait** (2026-10-27 ; actions décodées comme le noyau le 2026-10-28) |
| 5 | Collecter des traces depuis le FPGA physique | élevée — à faire (carte absente) |
| 6 | Relier les événements aux preuves formelles | élevée, potentiellement une contribution de recherche — **fait pour les événements du système** (2026-10-28 : énoncés par événement, passages dans le noyau contrôlés contre `Kernel.kernel_trap_ok`, règles de `p4mm` reliées à `proc`) ; reste le code compilé du noyau instruction par instruction |

Les étapes 1 à 3 donnent déjà un résultat marquant sans attendre quoi que ce soit d'autre : un programme simple, et le trajet de chaque instruction dans le processeur existant. Aizelin Lab servirait trois usages à la fois : démonstrateur scientifique, outil de débogage et support pédagogique.

### Autres idées

- **Mode « quiz »** : prédire le registre après trois instructions, puis vérifier. *Fait le 2026-10-29 dans le laboratoire détaillé, la réponse étant la valeur écrite par le Verilog, voir [lab/](lab/README.md).*
- **Comparateur** : deux exécutions côte à côte (simulation et portes logiques, ou avec et sans PMP) avec la première divergence surlignée. *Fait pour deux traces de simulation (démonstration et mode sécurité), voir [lab/](lab/README.md).*
- **Export** : une exécution partagée sous forme d'un fichier de trace + une page autonome, pour montrer le projet sans installer Rocq. *Fait le 2026-10-29 : `scripts/lab-export.py` écrit la page, ses traces et le simulateur dans un seul fichier HTML, voir [lab/](lab/README.md).*

---

## Organisation du dossier

```
PLAN.md        feuille de route (jalons J0–J9), écarts au plan, bilan
docs/          architecture, base de confiance (tcb.md), audit d'écarts, journaux de palier, ADR
env/           installation reproductible (setup-ubuntu.sh, versions épinglées, .wslconfig)
deps/          dépendances en sous-modules git (bedrock2, CompCert ; récupérées sous WSL)
patches/       modifications versionnées de Kami (patches/kami/) et de bedrock2 (patches/bedrock2/)
proofs/priv/   plateforme privilégiée et théorèmes T-priv / invariant de T-user (insérés par scripts/mk-priv-bridge.sh)
hw/rtl/        sources Verilog écrites à la main (clint.v, uart_tx.v, ecp5_top.v), vérifiées formellement avec system.v (verif/formal/, scripts/formal-system.sh, rejoué par la CI légère .github/workflows/verif-legere.yml) ; le Verilog généré n'est pas versionné, sauf la copie figée verif/formal/gen/ que la CI vérifie
verif/         tests : générateur de programmes aléatoires (rv32i-random), tests d'architecture, traces d'Aizelin Lab (lab/, programmes nus dans lab/prog/), rejeu contre la spécification extraite (spec/)
scripts/       build (j0-build.sh), régénération du Verilog, synthèse, placement-routage, tests, contrôle de la doc bilingue (check-docs.py)
sw/            kernel/ (bedrock2 + stubs asm), user/ (C pour CompCert), boot/
lab/           Aizelin Lab : vue 3D et page de rejeu des traces (index.html), traces d'exemple (traces/)
```

## Démarrer

1. Installer WSL2 et Ubuntu 24.04 : [docs/setup-wsl.md](docs/setup-wsl.md) (droits administrateur + redémarrage).
2. Dans WSL : `bash env/setup-ubuntu.sh` (versions dans `env/versions.env`).
3. Cloner le dépôt **sous l'ext4 de WSL** (pas sous `/mnt/c`, trop lent), puis `bash scripts/j0-build.sh` (≈ 90 minutes, 6 cœurs) : applique les patchs, compile tout, affiche la liste des axiomes de `end2end_lightbulb`.
4. `bash scripts/regen-verilog.sh` pour régénérer le Verilog, puis `bash scripts/rv32i-random.sh 40` (et les variantes `GEN_CSR=1`, `GEN_TRAP=1`, `GEN_IRQ=1`, `GEN_TIMER=1`) pour les tests différentiels.
5. `bash scripts/demo.sh` pour construire l'image, lancer les contrôles et la simulation Verilator (la démo producteur / consommateur).
6. Pour voir le processeur travailler sans rien construire : `python3 -m http.server 8765 --directory lab`, puis ouvrir `http://localhost:8765` (Aizelin Lab, trace d'exemple fournie ; `bash scripts/lab-trace.sh` en produit une nouvelle après l'étape 5).

## Remerciements

Aizelin repose sur le travail de l'équipe MIT PLV : [bedrock2](https://github.com/mit-plv/bedrock2), Kami et riscv-coq, ainsi que sur CompCert (INRIA), Yosys, nextpnr et Verilator. Les références complètes sont dans [docs/references.md](docs/references.md). Situation par rapport aux travaux existants : [docs/etat-de-l-art.md](docs/etat-de-l-art.md).

## À propos du nom

*Aizelin* est un hommage à [Eugène-Antoine Aizelin](https://fr.wikipedia.org/wiki/Eug%C3%A8ne-Antoine_Aizelin) (1821-1902), sculpteur académique français : on façonne ici une pile informatique avec le même soin que lui sa matière. Aucun lien avec lui ou ses ayants droit. Au 2026-10-24, aucun dépôt, paquet PyPI, npm ou crates.io ne porte ce nom, et aucun projet logiciel ou matériel connu non plus. Le suffixe technique (Core, Kernel, Lab) sert à désigner une couche précise sans confondre le tout et ses parties.
