# Pile vérifiée RISC-V, du silicium au logiciel

Un processeur RISC-V décrit en Coq/Rocq (Kami), prouvé équivalent à la spécification du jeu d'instructions (riscv-coq), synthétisé en portes logiques, qui exécute un micronoyau et des programmes compilés par des compilateurs eux aussi prouvés (bedrock2 pour le noyau, CompCert pour les programmes utilisateur).

```
Programmes C ──CompCert──┐
Micronoyau ──bedrock2────┴─► binaire RV32 ──(riscv-coq : spec ISA)──◄── processeur Kami (preuve de raffinement)
                                                                          │ extraction
                                                                          ▼
                                                           Bluespec → Verilog (RTL) ──Yosys──► netlist de portes ──nextpnr──► FPGA ECP5 (ASIC en étendu)
```

Chaque flèche est soit un théorème Rocq, soit un écart explicitement listé dans [docs/tcb.md](docs/tcb.md). Ce document est la mesure de l'honnêteté du projet : tant qu'un écart n'est pas fermé, il y figure.

## État

| Jalon | Sujet | État |
|---|---|---|
| J0 | Environnement (WSL2, opam, bedrock2 qui compile) | à faire |
| J1 | Reproduction de la démo ampoule + audit d'écarts | à faire |
| J2 | RTL → portes, équivalence, FPGA | à faire |
| J3 | Extensions du CPU (M, Zicsr, traps, timer, PMP) | à faire |
| J4 | Modèle d'exécution du noyau | à faire |
| J5 | Micronoyau prouvé | à faire |
| J6 | Programmes utilisateur CompCert | à faire |
| J7 | Pont CompCert ↔ riscv-coq (étendu) | à faire |
| J8 | Théorème de bout en bout | à faire |
| J9 | ASIC (étendu) | à faire |

Détail et critères de sortie : [PLAN.md](PLAN.md).

## Choix structurants

- **Socle** : [mit-plv/bedrock2](https://github.com/mit-plv/bedrock2) (CPU Kami 4 étages prouvé équivalent à riscv-coq, compilateur bedrock2 → RISC-V prouvé, théorème de bout en bout de la démo « ampoule »). On le reproduit, puis on l'étend. → [ADR-0001](docs/decisions/ADR-0001-socle-bedrock2.md)
- **Silicium** : FPGA ECP5 d'abord (Yosys + nextpnr), ASIC ensuite. → [ADR-0002](docs/decisions/ADR-0002-cible-fpga-ecp5.md)
- **Compilateurs** : bedrock2 pour le noyau, CompCert pour le reste. → [ADR-0003](docs/decisions/ADR-0003-compilateurs.md)
- **Environnement** : WSL2 + Ubuntu 24.04. → [ADR-0004](docs/decisions/ADR-0004-environnement-wsl2.md)

## Organisation du dossier

```
PLAN.md        feuille de route (jalons J0–J9)
docs/          architecture, base de confiance, audit d'écarts, installation, références, ADR
env/           installation reproductible (setup-ubuntu.sh, versions épinglées, .wslconfig)
deps/          dépendances en sous-modules git (ajoutées en J0, sous WSL)
hw/            kami/ (extensions du CPU), rtl/ (Verilog généré), synth/ (Yosys, eqy), fpga/, asic/
isa/           liens avec la spécification ISA (riscv-coq, Sail, tests d'architecture)
proofs/        processor/, kernel/, compcert-bridge/, system/
sw/            kernel/ (bedrock2 + stubs asm), user/ (C pour CompCert), boot/
verif/         riscv-formal, tests d'architecture, co-simulation, simulation gate-level
scripts/       petits utilitaires
```

## Démarrer

1. Installer WSL2 et Ubuntu 24.04 : [docs/setup-wsl.md](docs/setup-wsl.md) (droits administrateur + redémarrage).
2. Dans WSL : `bash env/setup-ubuntu.sh` après avoir fixé les versions dans `env/versions.env` (voir J0).
3. `make help`.
