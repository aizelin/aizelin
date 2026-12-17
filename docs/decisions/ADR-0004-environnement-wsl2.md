# ADR-0004 — Environnement : WSL2 + Ubuntu 24.04

**Français** · [English](ADR-0004-environnement-wsl2.en.md)

- Statut : accepté
- Date : 2026-10-09

## Contexte
La machine est sous Windows et ne dispose ni de WSL, ni de Rocq/Coq, ni d'opam, ni de make, ni de Yosys. bedrock2 repose sur des Makefiles, des sous-modules git et OCaml/dune ; l'outillage matériel open source est surtout développé pour Linux.

Ressources : Ryzen 5 5600G (6c/12t), 15,6 Go de RAM, virtualisation activée ; C: 38 Go libres, D: 29 Go libres (deux SSD). Correction ultérieure : un disque F: de 233 Go (209 Go libres, étiqueté « hdd », type non confirmé) existait aussi et n'avait pas été vu ; il lève la contrainte d'espace mais probablement au prix de la vitesse.

## Décision
WSL2 avec Ubuntu 24.04. La distribution est déplacée sur D: (`wsl --import`). Les builds se font dans un clone sous l'ext4 de WSL ; le dépôt `D:\PROJECT\RISC-V` reste la référence (`receive.denyCurrentBranch=updateInstead`) : état initial, remplacé par la mise à jour ci-dessous. Voir [docs/setup-wsl.md](../setup-wsl.md).

Les versions d'OCaml et de Rocq sont fixées en J0 d'après la CI de bedrock2, dans `env/versions.env`, et ne bougent plus.

## Conséquences
- (+) Outillage nativement supporté, builds reproductibles.
- (−) L'installation de WSL demande des droits administrateur et un redémarrage : action du propriétaire du projet.
- (−) Le disque (29 Go libres sur D:) est serré ; purge régulière nécessaire.
- (−) 15,6 Go de RAM : plafond WSL ≈ 11 Go (`.wslconfig`), builds en parallélisme limité.

## Mise à jour du 2026-10-09 (nouveau PC)
Le PC a changé : Core Ultra 5 226V (8c/8t), 15,7 Go de RAM, **un seul disque C: SSD**, 155 Go libres. Les lignes ci-dessus décrivent l'ancienne machine et sont conservées pour l'historique ; ce qui change :
- La distribution **reste sur C:** : plus d'`export`/`import` vers D:, la contrainte d'espace disparaît.
- Le dépôt de référence n'est plus un dossier Windows mais **GitHub** (`kovarci/RISC-V`, privé à l'époque, remplacé par le dépôt public `aizelin/aizelin-riscv`) ; les builds se font dans un clone `~/risc-v` sous l'ext4 de WSL, la synchronisation passe par `git push`/`git pull` (fin du `receive.denyCurrentBranch=updateInstead`).
- `.wslconfig` : 11 Go, 6 processeurs, swap 8 Go sur `C:\WSL`.

## Alternatives écartées
- **Windows natif** : Rocq Platform existe pour Windows, mais la chaîne bedrock2/Kami y est très fragile.
- **Docker / Nix** : utiles pour figer l'environnement plus tard, mais passent de toute façon par WSL2 sous Windows et ne sont pas installés.
