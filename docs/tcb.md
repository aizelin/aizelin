# Base de confiance (TCB) et écarts connus

**Depuis le 2026-10-14** le processeur raffine `run1 RV32IM` (extension M, [j3a-extension-m.md](j3a-extension-m.md)) ; les mesures de J2 (équivalence bornée, simulation aux portes, placement-routage à 35,88 MHz) ont été faites **avant** M et ne sont pas refaites pour le nouveau matériel (T4/T5 restent valables pour la version sans M seulement).

Ce document liste tout ce que le théorème final **suppose sans le démontrer**. Une ligne ne disparaît que lorsqu'elle est fermée par une preuve ou une vérification indépendante, avec la référence.

## Écarts

| # | Élément | Nature | Mitigation prévue | Jalon | État |
|---|---|---|---|---|---|
| T1 | Noyau de Rocq et extraction | Logiciel de confiance de base | Aucune (hors périmètre) | – | accepté |
| T2 | Fidélité de **riscv-coq** à la spécification RISC-V officielle | Une spec écrite à la main peut se tromper **Fait le 2026-10-14 (partiel)** : riscv-arch-test 3.9.1, 45 tests RV32I+M identiques à QEMU sur le RTL ([détails](j2-synthese-ecp5.md)) | Recoupement avec sail-riscv, riscv-formal, riscv-arch-test | J1–J2 | ouvert |
| T3 | Extraction Kami → Bluespec, puis `bsc` → Verilog | Non prouvé **Ajout J3a (2026-10-14)** : deux modifications de l'imprimeur/bibliothèque Bluespec non couvertes par une preuve (`patches/kami/0004` extensions annotées, `0005` diviseurs de largeur n dans `MulDiv.bsv`) ; contrôle : test différentiel aléatoire des huit instructions M contre un interpréteur indépendant ([détails](j3a-extension-m.md)) | riscv-formal (RVFI) sur le Verilog généré (J2) ; co-simulation. **Fait le 2026-10-12** : chaîne régénérée depuis les sources actuelles (`scripts/regen-verilog.sh`) et comparée au Verilog livré de 2020 par simulation différentielle (5 650 requêtes identiques, instants compris) ; l'imprimeur `PP.ml` a dû être porté (patch 0002, non vérifié), seul `p4st` est extrait (voir T6) | J2 | ouvert (atténué, [détails](j1-demo-ampoule.md)) |
| T4 | Yosys (synthèse RTL → portes) | Non prouvé | Équivalence formelle RTL ↔ netlist (`eqy` / SymbiYosys). **Fait le 2026-10-13 (partiel)** : contrôle borné à 12 cycles pour `mkTop` (miter + SAT, toutes entrées) et simulation aux portes identique à la simulation RTL sur 5 650 requêtes, mémoire programme comprise ; la preuve non bornée par induction n'a pas abouti ([détails](j2-synthese-ecp5.md)) | J2 | ouvert (atténué) |
| T5 | nextpnr, génération du bitstream, FPGA | Non prouvé | Aucune ; simulation gate-level et tests sur carte. **Constat du 2026-10-13** : placement-routage OK (35,88 MHz, 32 % des LUT) ; la netlist du système complet (blocs RAM, mappage par défaut de Yosys 0.33) est équivalente au RTL en simulation, **mais avec un modèle de `DP16KD` écrit dans ce dépôt** (`scripts/mk-dp16kd-sim.py`) car celui de Yosys est vide ; disposition de l'initialisation des blocs RAM et modes lecture/écriture non confrontés au silicium ([détails](j2-synthese-ecp5.md)) | J2 | **ouvert, point d'attention** |
| T6 | Modèle des périphériques MMIO (UART, timer) | Hypothèses de spec | Spec explicite et minimale, testée sur carte | J2, J3 | ouvert ; **ajout du 2026-10-12** : les modules Kami `iom` et `mm` du théorème (`p4mm = p4st ++ iom ++ mm`) ne sont pas extraits ; leurs homologues matériels (FIFO de `Top.bsv`, RAM/SPI/GPIO de `system.v`) sont écrits à la main |
| T7 | CompCert : parseur C, impression de l'assembleur, assembleur et éditeur de liens GNU | Hors de la preuve de CompCert | Validateur de traduction par programme (J6), théorème de pont (J7) | J6, J7 | ouvert |
| T8 | Sémantique `Asm` de CompCert **non reliée** à riscv-coq | Écart sémantique | Pont (J7) | J7 | ouvert |
| T9 | Équivalence des conventions d'appel (ABI ILP32D de CompCert vs ce que le noyau suppose) | Écart d'interface | Vérifiée explicitement en J6 | J6 | ouvert |
| T10 | Horloge, alimentation, aléas physiques | Hors modèle | Aucune | – | accepté |
| T11 | **Preuves du pipeline Kami désactivées** : dans l'arbre publié, 19 preuves de `Kami/Ex/*.v` sont en mode `SKIP_PROOF_ON` (vraie preuve en commentaire, remplacée par l'axiome `cheat`), dont `p4mm_correct` (`p4mm <<== scmm`) | Preuve non vérifiée | `skip_proof.sh -r` + [patch](../patches/kami/0001-reparer-preuves-pour-rocq-9.2.patch) (2 fichiers, 15 lignes ajoutées) appliqués par `scripts/j0-build.sh` | J0–J1 | **fermé le 2026-10-10** : `p4mm_correct` ne dépend plus que de `functional_extensionality_dep` et `eq_rect_eq` |
| T12 | **4 lemmes admis** dans la preuve de raffinement du processeur : `KamiRiscvStep.kamiStep_sound_case_execLd`, `…_execLdZ`, `…_execSt` et `Consistency.fetch_ok` (admis volontairement par l'amont en 2025) | Preuve manquante | Démontrés dans [patches/bedrock2/0001](../patches/bedrock2/0001-demontrer-lemmes-processeur-admis.patch) (574 lignes, 2 fichiers), appliqué par `scripts/j0-build.sh` | J1b | **fermé le 2026-10-10** |
| T13 | **RAM de `system.v` (bedrock2, `processor/integration`) ≠ sémantique mémoire de Kami pour les écritures partielles non alignées** : pour `sb` à un décalage 1, 2, 3 et `sh` à un décalage 2, l'autorisation d'écriture est appliquée à la voie au lieu de l'octet de donnée, donc l'octet écrit est le mauvais (`Kami/Ex/SC.v`, `memStoreBytes` : `byteEn[j]` ↔ octet `j` ↔ adresse `addr + j`). Trouvé le 2026-10-13 par le test différentiel aléatoire (`scripts/rv32i-random.sh` : 0 / 300 graines concordent avec la RAM d'origine, 2 000 / 2 000 avec la RAM corrigée). Le processeur n'est pas en cause : ses requêtes suivent la spec | Écart banc / spec (hors des preuves : la RAM de `system.v` n'est pas dans `end2end_lightbulb`, mais c'est la RAM du système placé-routé) | Correctif en une ligne par voie, `scripts/fix-system-ram.py`, appliqué par le test ; **à intégrer dans la RAM du système réel** (J3+) ; le programme ampoule n'est pas touché (accès alignés) | J2 | **ouvert** (corrigé dans le banc de test seulement) |

## Axiomes Rocq

### `end2end_lightbulb`, bedrock2 `f3d6551`, Rocq 9.2.0 (relevé le 2026-10-10, arbre tel que publié)

Le build complet (`make`, 615 fichiers `.vo`) est vert en 1796 s sur 6 cœurs, mais `Print Assumptions end2end_lightbulb` n'est **pas** propre :

| Axiome | Nature |
|---|---|
| `PropExtensionality.propositional_extensionality` | standard, accepté |
| `FunctionalExtensionality.functional_extensionality_dep` | standard, accepté |
| `Eqdep.Eq_rect_eq.eq_rect_eq` | standard, accepté |
| `CommonTactics.cheat : forall t, t` | **non standard** : axiome de Kami (`Kami/Lib/CommonTactics.v:274`), utilisé par les preuves désactivées (T11). `Print Assumptions p4mm_correct` le contient aussi |
| `KamiRiscvStep.kamiStep_sound_case_execLd`, `…_execLdZ`, `…_execSt` | **non standard** : lemmes `Admitted` (T12) |
| `Consistency.fetch_ok` | **non standard** : lemme `Admitted` (T12) |

Origine de T12 : le commit bedrock2 `67b2406f` (Andres Erbsen, 2025-07-14, « Replace tuples with $@ in Scalars ») les a admis volontairement (« This admits some KamiRiscvStep proofs … I believe they could be fixed »). Avant ce commit, ces deux fichiers ne contenaient aucun admit (relevé sur `8f1f5eee`, 2025-01-10). La CI de bedrock2 ne vérifie pas `Print Assumptions`, donc un build vert ne dit rien de leur absence.

Conséquence : **le théorème de bout en bout publié n'est pas entièrement prouvé**. Toute affirmation « vérifié de bout en bout » de ce projet doit citer cette liste, qui est la référence de départ.

### Même théorème, preuves Kami réactivées (relevé le 2026-10-10, après T11)

Sortie brute : [docs/axioms/end2end_lightbulb-f3d6551-preuves-kami-reactivees.txt](axioms/end2end_lightbulb-f3d6551-preuves-kami-reactivees.txt). Build complet en 1240 s (`ProcThreeStInv.v` seul : 609 s ; `KamiRiscvStep.v` : 310 s).

| Axiome | Nature |
|---|---|
| `PropExtensionality.propositional_extensionality`, `FunctionalExtensionality.functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq` | standard, acceptés |
| `CommonTactics.cheat` | **disparu** |
| `KamiRiscvStep.kamiStep_sound_case_execLd`, `…_execLdZ`, `…_execSt`, `Consistency.fetch_ok` | **toujours admis** (T12) |

Les corrections de T11 ne touchent que la désignation des hypothèses auto-générées (`H9`, `H21`… remplacés par une sélection par type, ou `congruence`) ; aucun énoncé n'est modifié et Rocq re-vérifie chaque preuve.

### Même théorème, T11 et T12 fermés (relevé le 2026-10-10)

Sortie brute : [docs/axioms/end2end_lightbulb-f3d6551-patchs-appliques.txt](axioms/end2end_lightbulb-f3d6551-patchs-appliques.txt). Build `make end2end` en 443 s (`KamiRiscvStep.v` : 338 s), après application de `patches/kami/` et `patches/bedrock2/`.

| Axiome | Nature |
|---|---|
| `PropExtensionality.propositional_extensionality` | standard, accepté |
| `FunctionalExtensionality.functional_extensionality_dep` | standard, accepté |
| `Eqdep.Eq_rect_eq.eq_rect_eq` | standard, accepté |

**`end2end_lightbulb` n'a plus aucun axiome non standard ni lemme admis** (ni `cheat`, ni `Admitted`) : c'est la base de départ réellement vérifiée du projet. Les modifications nécessaires (deux patches, `skip_proof.sh -r` et ~1000 lignes dont ~850 de preuve nouvelle) ne changent aucun énoncé ; Rocq re-vérifie tout. Les trois lemmes `execLd`, `execLdZ`, `fetch_ok` se sont avérés n'attendre que des bornes ou un calcul arithmétique ; `execSt` demandait de réécrire les cas `sh`/`sw` (lemmes d'écriture de 2 et 4 octets, équations d'octets par `Z.bitblast`).

**Reproduit depuis un clone neuf** du dépôt (`git clone` puis `scripts/j0-build.sh`, 2449 s, code 0, mêmes 3 axiomes ; l'outil `count_admits.py` de bedrock2 rapporte « 3 TOTAL »).


**J3b/A2.1 (2026-10-15)** — après les patchs `kami/0007` et `bedrock2/0003` et le recollement `proofs/priv/` : `Print Assumptions end2end_lightbulb` donne toujours exactement ces 3 axiomes. Le théorème T-priv `kamiStep_priv_sound` (un pas de Kami correspond à un pas de la spécification privilégiée, traps `ecall`/`ebreak`/`mret`/mot nul/permission CSR) ne dépend que de `functional_extensionality_dep` et `eq_rect_eq`. **Ce qui n'est pas dans le théorème** : la plateforme privilégiée (`PrivPlatform.v`) est une *spécification du matériel*, pas la sémantique officielle de RISC-V : elle n'accepte que les causes 2/3/8/11 avec `mtval = 0`, `mepc` WARL, modes U/M ; tout le reste (sauts désalignés, instruction illégale de `mtval ≠ 0`, `sret`, `wfi`, CSR sans modèle) est un **échec de plateforme**, donc exclu des énoncés. Le matériel n'est vérifié contre `riscv-coq` que pour `run1 RV32IM` ; MulDiv.bsv et la RAM de `system.v` restent hors preuve (T3, T13).

À reprendre à chaque changement de version de bedrock2, Kami ou Rocq : relancer `make proofs` et relire `Print Assumptions`.

Pour chaque théorème de `proofs/`, joindre ensuite la sortie de `Print Assumptions` dans le jalon qui le démontre. Tout axiome non standard doit être justifié ici.

## Règle de mise à jour
Quand un jalon change l'une de ces lignes, le commit modifie ce fichier dans la même révision.

**J3b/A2.2 (2026-10-15)** — sauts et branches à cible désalignée (cause 0, `mtval` = cible) : après les patchs `kami/0007` et `bedrock2/0003` régénérés et le recollement `proofs/priv/`, `Print Assumptions end2end_lightbulb` donne toujours exactement les 3 axiomes standard ci-dessus ; `kamiStep_priv_sound` et `run1_priv` ne dépendent que de `functional_extensionality_dep` et `eq_rect_eq`. `trap_ok` accepte maintenant aussi `mcause = 0 ∧ mtval mod 4 ≠ 0`. Un saut désaligné reste un **échec de la plateforme de base** (T-user) : il est exclu des énoncés, pas une erreur silencieuse. Tests : GEN_TRAP 300/300 (avec sauts désalignés), base 40/40, CSR 60/60.

**J3b/A2.3 (2026-10-16)** — instruction illégale générale (cause 2, `mtval` = le mot) : après les patchs `kami/0007` régénéré et `bedrock2/0003` inchangé et le recollement `proofs/priv/` (désormais avec `DecodeValid.v`), `Print Assumptions end2end_lightbulb` donne toujours exactement les 3 axiomes standard ci-dessus ; `kamiStep_priv_sound` et `kamiStep_sound` ne dépendent que de `functional_extensionality_dep` et `eq_rect_eq`. Le lien matériel ↔ décodeur est le théorème `dec_inv_iff` (`decode RV32IM w = InvalidInstruction w ↔ m_valid w = false`, sans axiome) et la copie conforme `rv32Legal` ↔ `m_legal` (`ev_ill`). **Ce qui n'est pas dans le théorème** : les encodages **réservés d'opcode LOAD, STORE ou BRANCH** (`ld`, `lwu`, `sd`, branches de `funct3` 2 ou 3…) que le matériel exécute comme `lw`/`sw`/branche non prise : leur trap est un échec de la plateforme privilégiée (`trap_ok` : `memop`), donc exclu des énoncés. Tests : GEN_TRAP 300/300 puis 800/800 (mots illégaux aléatoires et encodages altérés, référence indépendante), base 40/40, CSR 60/60, riscv-arch-test 38 identiques / 0 en échec / 9 ignorés. Synthèse ECP5 non refaite depuis A1.

**J3b/A3 (2026-10-16, cadrage seulement — aucun matériel ni aucune preuve modifiés, aucun écart ouvert ni fermé)** : [j3b-zicsr-traps.md §8](j3b-zicsr-traps.md) prévoit les écarts suivants, qui s'ouvriront avec le palier concerné et seront alors portés dans les tableaux ci-dessus. **T2** (A3.1) : la sémantique d'une interruption n'a aucun pendant dans riscv-coq (`isInterrupt` y est ignoré, `run1` ne teste aucune interruption en attente) ; elle sera écrite dans `PrivPlatform.v` d'après la spécification privilégiée, donc contrôlée seulement par un test différentiel contre une référence indépendante et un recoupement QEMU. **T6 et T3** (A3.2) : le périphérique `mtime`/`mtimecmp` et son fil d'interruption seront du Verilog écrit à la main (`system.v`) hors des modules Kami ; la plateforme les remplacera par un oracle (le fil vaut n'importe quoi à chaque pas), si bien qu'aucun théorème ne reliera `mtime ≥ mtimecmp` au bit `MTIP` ; l'interface extraite du processeur changera (`irqPoll` ou `irqIn`). **Écarts de la plateforme à l'ISA officielle** (pas des écarts de preuve) : `mstatus`/`mie`/`mip` WARL pour un cœur M + U sans S, `MSIP` écrit par `csrw mip`, `wfi` NOP, interruption prise seulement avant une instruction hors accès mémoire (latence bornée par une suite de `lw`/`sw`, la spécification permissive l'autorise). Aucun axiome nouveau n'est attendu : `Print Assumptions end2end_lightbulb` doit rester à ces 3 axiomes standard.

**J3b/A3.0 (2026-10-16)** — `mstatus` (0x300), `mie` (0x304), `mip` (0x344) lisibles et écrivables champ par champ, `wfi` et `sfence.vma` sans effet, **aucune interruption prise** (détails : [j3b-zicsr-traps.md §8.8](j3b-zicsr-traps.md)). Après les patchs `kami/0007` régénéré, `bedrock2/0003` inchangé et le recollement `proofs/priv/`, `Print Assumptions end2end_lightbulb` donne toujours exactement les 3 axiomes standard ci-dessus (`count_admits` : 3 au total) ; `kamiStep_priv_sound` et `kamiStep_sound` ne dépendent que de `functional_extensionality_dep` et `eq_rect_eq`. Aucun écart de preuve ouvert ou fermé. **Écarts de la plateforme à l'ISA officielle** (relus dans `riscv-isa-manual`, `src/priv/machine.adoc`, pas des écarts de preuve : la plateforme est la spécification du matériel) : `MPRV` et `TW` figés à 0 alors que la spécification les veut modifiables dès que le mode U existe ; `mip.MSIP` écrit par `csrw mip` (lecture seule dans la spécification) et `MTIP`/`MEIP` à 0 ; `sstatus`/`sie`/`sip` lus 0 au lieu d'une exception d'instruction illégale ; `sfence.vma` NOP dans tous les modes ; `wfi` NOP même en mode U. **Ce qui n'est pas dans le théorème** : aucune interruption n'est prise, donc `mie`/`mip`/`mstatus.MIE` ne sont que des données (A3.1). Le lien matériel ↔ spécification des trois CSR repose sur le même modèle entier (`m_read3`, `next_fields_write`) que les cinq CSR du cœur ; le test différentiel (référence indépendante de `gen.py`, écrite d'après la spécification) le recoupe : sans CSR 40 / 40, `GEN_CSR` 60 / 60, `GEN_TRAP` 300 / 300 puis 800 / 800, riscv-arch-test (IADDR=12) 38 identiques à QEMU, 0 en échec, 9 ignorés (inchangé). Reproduit depuis un clone neuf (`git clone` puis `scripts/j0-build.sh`, 3084 s, code 0, mêmes 3 axiomes). T3 : imprimeur Bluespec inchangé ; le Verilog est régénéré mais la synthèse ECP5 n'est pas refaite depuis A1.
**J3b/A3.1 (2026-10-17)** — entrée d'interruption à source `MSIP`, mode U ([j3b-zicsr-traps.md §8.9](j3b-zicsr-traps.md)). Patchs `kami/0007` régénéré, `bedrock2/0003` régénéré, **`bedrock2/0004` nouveau** (la relation de T-user porte `priv_quiet`) ; `Print Assumptions end2end_lightbulb` : toujours les 3 axiomes standard. **Écarts ouverts (spécification, pas preuve)** : T2 — la sémantique d'interruption (`irq_taken`, `irq_entry`) n'a aucun pendant dans riscv-coq, seul le test différentiel (`GEN_IRQ`, référence indépendante, 800 / 800) la recoupe ; l'interruption est retardée jusqu'à la première instruction hors chargement/rangement (permis par la spécification permissive `sat_step_irq`) ; `MSIP` s'écrit par `csrw mip` ; `mtvec` en mode vectoriel = échec de plateforme. **Ce que T-user ne couvre pas** : un programme qui active une interruption (les CSR échouent sur la plateforme de base). Synthèse ECP5 non refaite.
