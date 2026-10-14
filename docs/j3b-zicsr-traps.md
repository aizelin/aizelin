# J3b — Option A : Zicsr, traps précis, timer, mode U et PMP

Décision de l'utilisateur le 2026-10-14 : « full focus sur A », repli possible sur B ou C ([ADR-0005](decisions/ADR-0005-isolation-apres-j3a.md)). Ce document est le plan de travail ; il est mis à jour à chaque étape.

## 1. Architecture de preuve retenue

Le théorème de bout en bout ne doit pas changer, et ne doit pas obliger à rejouer les preuves du compilateur bedrock2, qui parlent de la plateforme `MinimalMMIO` (état `RiscvMachine`, où toute primitive de CSR, de mode ou de fin de cycle anticipée est un échec).

**Deux théorèmes de raffinement, pas un.**

| | Énoncé | Sert à | Difficulté |
|---|---|---|---|
| **T-user** | Matériel étendu ⊑ `run1 RV32IM` sur `MinimalMMIO`, pour les programmes que la plateforme déclare sûrs | garder `end2end_lightbulb` : les nouvelles instructions y sont des cas contradictoires (comme `ecall` et CSR le sont aujourd'hui) | moyenne : il faut quand même que la chaîne `p4st ⊑ p3st ⊑ pdec ⊑ pinst` reste démontrable avec le nouvel état et les nouvelles règles |
| **T-priv** | Matériel étendu ⊑ `run1 RV32IM` sur la plateforme **privilégiée** (`PrivMachine`) | les théorèmes du noyau (J4+) : traps, CSR, mode, PMP | élevée : tous les cas nouveaux (CSR, `ecall`, `mret`, instruction illégale, interruption) |

**Plateforme privilégiée sans toucher à `RiscvMachine`** : `proofs/priv/PrivPlatform.v`. L'état `PrivMachine` enveloppe un `RiscvMachine` et ajoute le fichier de CSR (`CSRFile`) et le mode ; `interpret_priv` traite elle-même les primitives de CSR, de mode et la fin de cycle anticipée (= un trap) et **délègue toutes les autres** à `MinimalMMIO.interpret_action`. Le lemme d'enfouissement `interpret_embed_free` établit : si un calcul est sûr sur `MinimalMMIO`, il est sûr sur `PrivMachine` avec les mêmes postconditions. **Démontré le 2026-10-14**, `Closed under the global context`. C'est ce qui lève le premier critère d'abandon de l'ADR-0005 pour le côté compilateur : le théorème du compilateur se transporte à la plateforme privilégiée sans le rejouer.

## 2. Étapes (chacune livre matériel + preuve + tests)

- **A0 — cadrage (fait)** : lecture du pipeline et de la spécification ; plateforme privilégiée et lemme d'enfouissement.
- **A1 — Zicsr, mode M seul, sans trap** : état CSR dans le cœur (`mscratch`, `mtvec`, `mepc`, `mcause`, `mtval`, `mstatus` partiel) ; instructions `csrrw/csrrs/csrrc` et variantes immédiates exécutées à l'étage d'écriture (sérialisées, donc sans aléa entre elles) ; une CSR non prise en charge est un échec de la plateforme (donc exclue du théorème), le matériel fait ce qu'il veut. Preuves : T-user (cas contradictoires) puis T-priv pour ces instructions. Spécification : `getCSRField`/`setCSRField` de `PrivMachine`, correspondance champ ↔ bits de CSR à démontrer.
- **A2 — traps** : `ecall`, `ebreak`, instruction illégale ; entrée de trap (`mepc`, `mcause`, `mtval`, saut à `mtvec`) ; `mret`. Le trap est une redirection au point de validation, comme une mauvaise prédiction. Correction préalable de `raiseExceptionWithInfo` dans la spécification (les cinq écarts de `gap-analysis.md`) — à vérifier que cela ne casse pas le compilateur (il traite `EndCycleEarly` comme un échec et n'ouvre pas la définition).
- **A3 — timer et interruptions** : `mtime`/`mtimecmp` en MMIO, `mie`/`mip`, prise d'interruption entre deux instructions (la spécification `run1` doit tester une interruption en attente : à ajouter).
- **A4 — mode U et PMP** : mode dans le cœur, vérification d'accès par registres PMP, trap sur violation.

## 3. Risques connus

- **Quatre niveaux de raffinement** à étendre (`pinst`, `pdec`, `p3st`, `p4st`), chacun énumère ses règles par classe d'instruction ; `opType` a une valeur libre sur 2 bits pour une classe « système ». Invariants : `ProcThreeStInv.v` (897 lignes), `ProcDecInv.v` (404).
- **Illégalité** : aujourd'hui tout opcode inconnu est exécuté comme instruction « Nm » de résultat 0 ; pour trapper sur instruction illégale il faut un prédicat de validité d'instruction dans Kami, prouvé égal à celui de riscv-coq (`decode`).
- **Mémoire programme** copiée au démarrage : pas de chargement dynamique de processus (acceptable : noyau statique).
- **Fragilité des tactiques** de `KamiRiscvStep.v` (numéros de buts) : chaque ajout déplace des numéros.

## 4. Critères d'abandon (de l'ADR-0005)
(1) la spécification des traps ne se raccorde pas à la plateforme du compilateur sans rejouer ses preuves — **écarté pour l'instant par `interpret_embed_free`** ; (2) étendre le pipeline oblige à reprendre plus de la moitié de `ProcThreeStInv.v` sans schéma réutilisable ; (3) quatre semaines sans premier raffinement prouvé de Zicsr.

## 5. État
A0 fait. Prochain : A1, d'abord la lecture ligne à ligne de `SC.v` (`pinst`), `ProcDec.v`, `ProcThreeStage.v` pour fixer où vit l'état CSR et comment la classe « système » traverse les quatre niveaux.
