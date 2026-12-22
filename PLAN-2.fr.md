# Plan 2 : quand la pile est-elle finie ?

**Français** · [English](PLAN-2.md)

[PLAN.fr.md](PLAN.fr.md) est clos pour son périmètre (jalons J0–J9, 46 cases sur 50 cochées). Le travail depuis le 2026-11-10 (relais à trois processus, interruptions et mémoire de 64 Kio, preuve contre Sail, démarrage sécurisé Ed25519) n'y figure pas. Ce document définit « pile finie » par des critères que n'importe qui rejoue, chacun avec sa commande. Rédigé le 2026-12-08.

## 1. Périmètre

La pile : programmes C et noyau bedrock2 → image RV32IM → spécification de l'ISA → processeur Kami `p4mm` → Verilog engendré → netlist ECP5. Les écarts admis restent ceux de [docs/tcb.md](docs/tcb.md) (`bsc`, Yosys, nextpnr, noyau de Rocq, spécification de l'ISA hors Sail, physique). « Finie » ne veut pas dire « sans hypothèse » : elle veut dire que cette liste est écrite, vraie et ne grandit plus.

## 2. Critères

`scripts/verifier-tout.sh` ([source](scripts/verifier-tout.sh)) les lance et affiche OK, ÉCHEC, ABSENT ou NON LANCÉ pour chacun. Le mode `--rapide` couvre R1 à R3 ; le mode `--complet --clone DIR` couvre tout, sur un clone neuf, en plusieurs heures.

| Id | Critère | Commande | État au 2026-12-08 |
|---|---|---|---|
| R1 | documentation bilingue, liens valides | `scripts/check-docs.py` | OK sur `main` |
| R2 | chaque chiffre de `docs/tcb.md` lié à sa source | `scripts/claims-check.py` | 40 chiffres, 0 écart, sur la branche `claims2` ; absent de `main` |
| R3 | énoncés de tête relus par une personne autre que leur auteur | `docs/relecture-enonces.md` (ligne `Relu par :`) | absent |
| C1 | socle bedrock2 construit depuis un clone neuf | `scripts/j0-build.sh` | OK sur `main` f7dc26f |
| C2 | noyau : build intégral, aucun module exclu, 0 échec | `scripts/kernel-build.sh` avec `EXCLUDE=""` | OK sur `main` f7dc26f ; sur `irq-phase2`, 19 modules exclus |
| C3 | seuls les trois axiomes standard sur tous les `Print Assumptions` | `PA=1`, contrôlé par le script | OK sur `main` ; sur `irq-phase2` (reconstruit en clone neuf, 50824eb) : `functional_extensionality_dep` et `propositional_extensionality` seulement |
| C4 | second vérificateur (`rocqchk`) sur tous les `.vo` | `scripts/coqchk-all.sh` | noyau (336 modules) OK sur f7dc26f ; groupes restants à faire |
| C5 | non-vacuité : les mutants de `Smoke.v` sont rejetés | `scripts/vacuity-mutants.py` | 5 sur 5 sur `vacuity-guard` ; mutation du Verilog : 52 sur 53 à l'étage d'exécution (branche `mcy`) |
| F | tâches formelles légères de `system.v` et `mkTop.v` | `scripts/formal-system.sh`, `formal-tc.sh`, `formal-tc-sys.sh`, `formal-m.sh` (`RAPIDE=1`) | à rejouer à la taille de 64 Kio (`bram_ns.v`, ordonnanceur, NI, miters) |

## 3. Énoncés de tête requis

| Énoncé | `main` (f7dc26f) | `irq-phase2` (3253285) |
|---|---|---|
| `KHw.hw_system`, `KHwIso.hw_system_iso` | prouvés, interruptions désactivées | non reconstruits |
| `KHwOut.hw_output` | prouvé | remplacé par `KHwOutQ.hw_system_Q_out`, sous l'hypothèse nommée `H_prol_irqoff` (non démontrée) |
| `KHwProg.p4mm_output_progress`, `KHwLive.hw_output_live` | prouvés | non reconstruits |
| `KFinalC.system_from_reset_C` | prouvé, image de 32 Kio | en cours sur l'image de 64 Kio (jalon 7) |
| isolation avec interruptions | absente | `KStepIG.sysinvQI_step`, prouvée sur la machine de spécification |

La pile est finie quand ces énoncés (ou leurs remplaçants, avec la liste de ce qui disparaît) tiennent sur une seule base : relais à trois processus, interruptions, mémoire de 64 Kio, secure-boot. Reste à consigner si la vivacité et la borne en cycles sont portées ou retirées avec leur justification.

## 4. Chantiers restants

Estimations du 2026-12-08, marge d'erreur de l'ordre de ×2.

| Ordre | Chantier | Durée |
|---|---|---|
| 1 | fusion `irq-phase2` → `main` : famille Q portée au relais, rejeu T8, clone neuf | 3 à 5 jours |
| 2 | jalon 7 : composition du secure-boot et du noyau de 64 Kio | 1,5 à 2 semaines |
| 3 | fin de T8 : modules `T8*` dépendant de `KHw*`, rejeu en clone neuf | 3 à 5 jours |
| 4 | `rocqchk` sur tous les groupes de bibliothèques ; tâches formelles à 64 Kio (en cours) | 3 à 5 jours, surtout du calcul |
| 5 | T2 : instructions restantes de la spécification contre Sail (SRET, `mstatus` 64 bits, fetch, interruptions) | 3 à 5 semaines, ou limites listées |
| 6 | build reproductible (conteneur figé) | 1 à 2 semaines |
| 7 | essai sur carte FPGA (UART, contraintes, flux binaire) | 2 à 3 semaines, achat compris |
| 8 | article | 3 à 4 semaines |

Les critères C1 à C5, F et R1 à R3 de la section 2 deviennent verts après le chantier 4 ; les chantiers 5 à 8 ferment des écarts de [docs/tcb.md](docs/tcb.md) sans conditionner « finie » au sens de ce plan, sauf décision contraire consignée ici.

## 5. Ce que la vérification ne couvre pas

- Le mode `--complet` de `scripts/verifier-tout.sh` n'a pas encore tourné de bout en bout : à exécuter une fois sur `main` après le chantier 1, et à corriger si un critère se révèle mal posé.
- Un critère vert dit que les preuves sont acceptées par Rocq et son second vérificateur, pas que les énoncés disent ce qu'on veut : c'est R3, la relecture des énoncés de [README.fr.md](README.fr.md) (section « Le théorème ») avec [docs/tcb.md](docs/tcb.md).
- Les écarts de [docs/tcb.md](docs/tcb.md) restent admis ; [docs/reduire-la-confiance.md](docs/reduire-la-confiance.md) dit ce qui a été réduit sans être fermé.
