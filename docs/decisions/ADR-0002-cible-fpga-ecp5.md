# ADR-0002 — Cible silicium : FPGA ECP5 d'abord, ASIC ensuite

**Français** · [English](ADR-0002-cible-fpga-ecp5.en.md)

- Statut : accepté
- Date : 2026-10-09

## Contexte
« Synthétisé en portes logiques » peut vouloir dire simulation de netlist, FPGA ou ASIC. Les chaînes propriétaires ne se prêtent pas à une vérification indépendante des étapes.

## Décision
- Cible principale : **Lattice ECP5** (carte ULX3S) avec Yosys + nextpnr, entièrement open source.
- Chaque étape du flot est assortie d'une vérification : équivalence formelle RTL ↔ netlist (`eqy` / SymbiYosys), simulation gate-level, harnais riscv-formal sur le Verilog généré.
- ASIC (OpenLane 2, sky130 ou gf180) en objectif étendu (J9).

## Conséquences
- (+) Une vraie machine qui tourne dès J2, avec écarts mesurés.
- (+) Le flot open source fournit les outils d'équivalence nécessaires pour fermer l'écart Yosys (T4 dans `docs/tcb.md`).
- (−) La taille du cœur doit tenir sur l'ECP5 de la carte ; PMP, timer et CSR consomment des LUT.
- (−) nextpnr, le bitstream et le matériel restent hors preuve (T5).

## Alternatives écartées
- **ASIC directement** : contraintes de surface, mémoires et timing dès le début, pas de validation matérielle rapide.
- **Netlist en simulation seulement** : aucune confrontation au matériel.
