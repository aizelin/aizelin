# Du silicium au logiciel : ce qui manque

**Français** · [English](silicium-logiciel.en.md)

État au 2026-11-07. Ce document répond à une question : que faudrait-il pour qu'Aizelin soit vérifié **du silicium au logiciel**, c'est-à-dire sans outil ni modèle de confiance entre le texte des programmes et la puce qui les exécute ? Il ne démontre rien ; il classe les écarts de la base de confiance ([tcb.md](tcb.md)) par couche, dit ce qui les fermerait et ce que cela coûterait. Les identifiants T1 à T14 sont ceux de `tcb.md`.

## Ce qui est déjà prouvé

La partie centrale de la chaîne est démontrée en Rocq, avec les trois axiomes standard (`propositional_extensionality`, `functional_extensionality_dep`, `eq_rect_eq`) et aucun lemme admis : depuis la mise sous tension, avec l'image réelle en mémoire, toute exécution du processeur pipeliné Kami `p4mm` est celle d'un système sûr, isolé, dont la sortie est le message attendu et progresse (`KHw.hw_system`, `KHwIso.hw_system_iso`, `KHwOut.hw_output`, `KHwProg.p4mm_output_progress`). Cela couvre le **code machine** des programmes, le **micronoyau** compilé, l'**image** octet par octet et le **processeur décrit en Kami**.

Ce qui reste se situe donc **aux deux extrémités** : en dessous du processeur Kami (sa traduction en Verilog, en portes, en puce) et au-dessus du code machine (le sens du C, la spécification de l'ISA elle-même), plus les outils de preuve.

## Couche par couche

| Couche | Écart | Aujourd'hui | Ce qui le fermerait | Effort estimé |
|---|---|---|---|---|
| Physique : horloge, alimentation, aléas | T10 | accepté | rien de formel ; marge temporelle de nextpnr et **essai sur carte** | jours (achat reporté le 2026-11-08 ; carte la moins chère : [hw/fpga/README.md](../hw/fpga/README.md)) |
| Puce FPGA, flux binaire, placement-routage | T5 | supposé, aucun essai | relire le flux binaire (Project Trellis) en netlist et prouver son équivalence avec la netlist de Yosys ; ou, en ASIC, un LVS et un DRC complets | semaines |
| Synthèse RTL → portes | T4 | atténué : simulation identique, équivalence bornée à 140 cycles | équivalence non bornée par partition (étage par étage, unité M à part comme dans `formal-m.sh`) ; eqy, ABC et rIC3 n'ont pas conclu sur le dessin entier | semaines, issue incertaine |
| Kami → Bluespec → `bsc` → Verilog | T3 | atténué : 24 règles confrontées à Kami sur des références dont la structure est démontrée en Rocq, ordonnanceur de `bsc` vérifié, chaque étage confronté à l'ISA | un compilateur de circuits prouvé (dans l'esprit de Kôika), ou une sémantique formelle de SystemVerilog en Rocq et une validation de traduction de `mkTop.v` | mois ; réécriture du processeur dans le premier cas |
| Périphériques (`system.v`) | T6 | atténué : RAM, CLINT, UART, décodage vérifiés par SymbiYosys et composés avec `mkTop.v` | relier en Rocq les modules `iom`/`mm` du théorème à `system.v`, ou les extraire | semaines |
| Spécification de l'ISA | T2 | supposée, recoupée : mêmes résultats que Sail sur 55 tests et 1 000 programmes | démontrer riscv-coq et la spécification privilégiée équivalentes au modèle Sail traduit en Rocq (Sail a une sortie Rocq) | mois |
| C → code machine | T7, T8, T9 | les deux binaires sont prouvés sûrs **sur le code machine** ; leur lien au C passe par CompCert non relié à riscv-coq, l'assembleur et l'éditeur de liens GNU | relier la sémantique `Asm` RISC-V de CompCert à riscv-coq (T8), un assembleur vérifié (T7) ; T9 (ABI) est réduit à cette liaison, voir [t9-abi.md](t9-abi.md) | mois, recherche (T7, T8) |
| Outils de preuve | T1 | accepté | revérifier les termes par un vérificateur indépendant (le vérificateur autonome de Rocq, celui de MetaCoq) | jours à semaines |
| Temps réel | T14 (clos en pas) | la progression est prouvée en pas de Kami, pas en cycles ; mesurée en simulation (jamais plus de 8 cycles sans retrait) | formaliser la politique de tir de `bsc` (toute règle activable tire) et en tirer une borne en cycles | semaines |

## Ce qu'il faut retenir

1. **Le pas le moins cher est physique** : l'essai sur la carte ECP5. Il ne prouve rien, mais c'est la seule chose qui puisse encore révéler un défaut que ni la preuve ni la simulation ne voient (broche, horloge, flux binaire).
2. **Les deux trous les plus profonds sont des outils** : `bsc` et Yosys (T3, T4), et nextpnr (T5). Aucun de ces outils n'est vérifié, et les remplacer par des outils prouvés, quand ils existent, revient à réécrire une partie de la pile. La voie réaliste est la **validation de traduction** : laisser l'outil travailler, puis prouver, pour ce dessin précis, que sa sortie équivaut à son entrée. C'est ce que fait T3 au niveau des règles ; T4 et T5 en sont au stade de la simulation et du contrôle borné.
3. **En haut, la frontière est nette** : ce qui est prouvé, c'est le code machine. Pour parler du **programme C**, il faudrait relier CompCert à riscv-coq, ce qui est un projet de recherche en soi. Pour ces deux programmes, le théorème final n'en a pas besoin.
4. **La spécification de l'ISA reste une hypothèse** (T2), que l'on rend crédible en la confrontant au modèle officiel. Une preuve d'équivalence avec Sail en Rocq la ferait passer de « recoupée » à « démontrée équivalente au modèle de référence ».

Même toutes ces étapes faites, il resterait le noyau de Rocq, la physique de la puce et la spécification de référence elle-même : une chaîne « vérifiée du silicium au logiciel » signifie toujours **vérifiée relativement à une base de confiance explicite et petite**, jamais sans hypothèse.
