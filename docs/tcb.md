# Base de confiance (TCB) et écarts connus

Ce document liste tout ce que le théorème final **suppose sans le démontrer**. Une ligne ne disparaît que lorsqu'elle est fermée par une preuve ou une vérification indépendante, avec la référence.

## Écarts

| # | Élément | Nature | Mitigation prévue | Jalon | État |
|---|---|---|---|---|---|
| T1 | Noyau de Rocq et extraction | Logiciel de confiance de base | Aucune (hors périmètre) | – | accepté |
| T2 | Fidélité de **riscv-coq** à la spécification RISC-V officielle | Une spec écrite à la main peut se tromper | Recoupement avec sail-riscv, riscv-formal, riscv-arch-test | J1–J2 | ouvert |
| T3 | Extraction Kami → Bluespec, puis `bsc` → Verilog | Non prouvé | riscv-formal (RVFI) sur le Verilog généré, co-simulation contre l'exécutable extrait de riscv-coq | J2 | ouvert |
| T4 | Yosys (synthèse RTL → portes) | Non prouvé | **Équivalence formelle** RTL ↔ netlist (`eqy` / SymbiYosys) | J2 | ouvert |
| T5 | nextpnr, génération du bitstream, FPGA | Non prouvé | Aucune ; simulation gate-level et tests sur carte | J2 | ouvert |
| T6 | Modèle des périphériques MMIO (UART, timer) | Hypothèses de spec | Spec explicite et minimale, testée sur carte | J2, J3 | ouvert |
| T7 | CompCert : parseur C, impression de l'assembleur, assembleur et éditeur de liens GNU | Hors de la preuve de CompCert | Validateur de traduction par programme (J6), théorème de pont (J7) | J6, J7 | ouvert |
| T8 | Sémantique `Asm` de CompCert **non reliée** à riscv-coq | Écart sémantique | Pont (J7) | J7 | ouvert |
| T9 | Équivalence des conventions d'appel (ABI ILP32D de CompCert vs ce que le noyau suppose) | Écart d'interface | Vérifiée explicitement en J6 | J6 | ouvert |
| T10 | Horloge, alimentation, aléas physiques | Hors modèle | Aucune | – | accepté |
| T11 | **Preuves du pipeline Kami désactivées** : dans l'arbre publié, 19 preuves de `Kami/Ex/*.v` sont en mode `SKIP_PROOF_ON` (vraie preuve en commentaire, remplacée par l'axiome `cheat`), dont `p4mm_correct` (`p4mm <<== scmm`) | Preuve non vérifiée | `skip_proof.sh -r` + [patch](../patches/kami/0001-reparer-preuves-pour-rocq-9.2.patch) (2 fichiers, 15 lignes ajoutées) appliqués par `scripts/j0-build.sh` | J0–J1 | **fermé le 2026-10-10** : `p4mm_correct` ne dépend plus que de `functional_extensionality_dep` et `eq_rect_eq` |
| T12 | **1 lemme admis** dans la preuve de raffinement du processeur : `KamiRiscvStep.kamiStep_sound_case_execSt` (écritures `sb`/`sh`/`sw`). Trois autres l'étaient (`…_execLd`, `…_execLdZ`, `Consistency.fetch_ok`) et sont [démontrés](../patches/bedrock2/0001-demontrer-lemmes-processeur-admis.patch) | Preuve manquante | Finir `execSt` : la preuve du cas `sb` est active, celles de `sh`/`sw` et de la préservation de `mem_related` sont en commentaire dans la source amont (5 buts restants) | J1b | **ouvert (1 sur 4 restant)** |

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

### Après démonstration de 3 des 4 lemmes de T12 (relevé le 2026-10-10)

Sortie brute : [docs/axioms/end2end_lightbulb-f3d6551-execSt-seul-admis.txt](axioms/end2end_lightbulb-f3d6551-execSt-seul-admis.txt). Build `make end2end` en 454 s (`KamiRiscvStep.v` : 346 s).

| Axiome | Nature |
|---|---|
| `PropExtensionality.propositional_extensionality`, `FunctionalExtensionality.functional_extensionality_dep`, `Eqdep.Eq_rect_eq.eq_rect_eq` | standard, acceptés |
| `KamiRiscvStep.kamiStep_sound_case_execSt` | **seul reste non standard** (T12) |

Les trois lemmes fermés l'ont été sans modifier aucun énoncé : `Consistency.getmany_of_tuple_combineBytes_consistent` et `fetch_ok` par une preuve nouvelle (lecture little-endian de 4 octets, via un lemme arithmétique `lor a (shiftl b 8) = a + 256·b`), `execLd` et `execLdZ` en remplaçant des `by admit` par la borne `0 <= z < 2^(8·n)` fournie par `load_Z_bound`.

Pour chaque théorème de `proofs/`, joindre ensuite la sortie de `Print Assumptions` dans le jalon qui le démontre. Tout axiome non standard doit être justifié ici.

## Règle de mise à jour
Quand un jalon change l'une de ces lignes, le commit modifie ce fichier dans la même révision.
