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

## Axiomes Rocq

À remplir en J0 avec la sortie de :

```coq
Print Assumptions end2end_lightbulb.
```

Puis, pour chaque théorème de `proofs/`, joindre la sortie de `Print Assumptions` dans le jalon qui le démontre. Tout axiome non standard doit être justifié ici.

## Règle de mise à jour
Quand un jalon change l'une de ces lignes, le commit modifie ce fichier dans la même révision.
