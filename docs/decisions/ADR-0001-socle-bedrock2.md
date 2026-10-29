# ADR-0001 — Partir du socle bedrock2

**Français** · [English](ADR-0001-socle-bedrock2.en.md)

- Statut : accepté
- Date : 2026-10-09

## Contexte
Il faut un processeur RISC-V décrit en Coq/Rocq, prouvé équivalent à une spec ISA, et un compilateur prouvé qui vise la même spec. Écrire cela de zéro représente des années-personnes.

Le dépôt mit-plv/bedrock2 réunit déjà : un processeur Kami à 4 étages (`p4mm`), la preuve qu'il raffine la spec riscv-coq, un compilateur bedrock2 → RISC-V prouvé (`compiler.Pipeline.compiler_correct`), et un théorème de bout en bout (`end2end_lightbulb`) pour la démo ampoule.

## Décision
On reproduit d'abord ce socle (J0–J1) puis on l'étend (J3+). Kami n'est utilisé que via la copie vendorée de bedrock2 (`deps/kami`), au commit que bedrock2 épingle, jamais seul.

*Correction du 2026-10-09* : on avait écrit que la branche `rv32i` de Kami « exige Coq 8.12 ». C'est ce qu'affiche son README, mais il est périmé : la CI de bedrock2 compile `deps/kami` (branche `rv32i`, commits récents) avec Rocq 9.2. La contrainte réelle est donc « utiliser le commit épinglé par bedrock2 avec la toolchain de la CI de bedrock2 » (voir `env/versions.env`).

## Conséquences
- (+) Une chaîne CPU → spec ISA → compilateur prouvée dès le départ.
- (+) L'effort va aux extensions utiles à un micronoyau, pas à refaire l'existant.
- (−) On hérite de choix de conception (pipeline, interfaces MMIO) et du rythme de maintenance de bedrock2, présenté par ses auteurs comme un travail en cours.
- (−) Le socle ne traite ni interruptions, ni modes, ni isolation : c'est précisément J3–J5.

## Alternatives écartées
- **Kôika** : compilateur de circuits vérifié, cœur RV32I fourni, mais pas de preuve d'équivalence avec une spec ISA ; il faudrait l'écrire. Plus moderne (Coq 8.18), nettement plus de preuve.
- **Tout from scratch** : le plus formateur, le plus long.
