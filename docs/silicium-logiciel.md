# Du silicium au logiciel : ce qui manque

**Français** · [English](silicium-logiciel.en.md)

État au 2026-11-10. Que faudrait-il pour qu'Aizelin soit vérifié **du silicium au logiciel**, sans outil ni modèle de confiance entre le texte des programmes et la puce ? Ce document ne démontre rien : il classe les écarts de [tcb.md](tcb.md) (T1 à T14) par couche, dit ce qui les fermerait et à quel coût.

## Ce qui est prouvé

En Rocq, avec les trois axiomes standard et aucun lemme admis : depuis la mise sous tension, avec l'image réelle en mémoire, toute exécution du processeur Kami `p4mm` est celle d'un système sûr, isolé, dont la sortie est le message attendu et progresse (`KHw.hw_system`, `KHwIso.hw_system_iso`, `KHwOut.hw_output`, `KHwProg.p4mm_output_progress`). Cela couvre le code machine des programmes, le micronoyau, l'image et le processeur décrit en Kami.

Ce qui reste est donc **aux deux extrémités** : sous le processeur Kami (Verilog, portes, puce) et au-dessus du code machine (le sens du C, la spécification de l'ISA), plus les outils de preuve.

## Couche par couche

| Couche | Écart | Aujourd'hui | Ce qui le fermerait | Effort |
|---|---|---|---|---|
| Physique : horloge, alimentation, aléas | T10 | admis | rien de formel ; un essai sur carte | une carte, quelques jours |
| Placement-routage, flux binaire, puce | T5 | vérifié pour ce dessin : netlist routée équivalente à celle de Yosys bascule par bascule, flux binaire relu et réencodé à l'identique | relier le flux binaire à la netlist routée (relire les bits en cellules) ; la signification des bits (base Project Trellis, rétro-ingénierie) resterait admise | semaines |
| Synthèse RTL → portes | T4 | vérifié pour ce dessin, étape par étape, du circuit lu par Yosys à la netlist finale | un second lecteur pour les opérateurs `* / %` (le reste, `system.v` et les mémoires compris, est recoupé par Icarus Verilog, les corps de mémoire par simulation) ; la documentation des blocs RAM et multiplieurs confrontée au silicium | semaines |
| Kami → Bluespec → `bsc` → Verilog | T3 | vérifié règle par règle : les 24 règles du Verilog égalent celles de Kami, le texte est relu par une sémantique SystemVerilog écrite en Rocq, l'ordonnanceur de `bsc` est vérifié | un compilateur de circuits prouvé (dans l'esprit de Kôika), ce qui revient à réécrire le processeur ; ou faire relire la sémantique SystemVerilog par des tiers et prouver le branchement des comparaisons | mois |
| Périphériques (`system.v`) | T6 | vérifié par SymbiYosys contre une spécification écrite ici ; un modèle Kami du système mémoire raffine `iom ++ mm` en Rocq (`hw_system_sys`) | lien `system.v` ↔ ce modèle prouvé à 256, 512 et 1 024 octets de RAM ; reste 32 Kio (argument d'uniformité non mécanisé) | hors de portée de cette voie (mémoire de `bsc`) |
| Spécification de l'ISA | T2 | recoupée : mêmes résultats que Sail sur 55 tests et 1 000 programmes | la démontrer équivalente au modèle Sail traduit en Rocq | mois |
| C → code machine | T7, T8, T9 | les binaires sont prouvés sûrs sur leur code machine, sans passer par CompCert | relier la sémantique `Asm` de CompCert à riscv-coq (T8), un assembleur vérifié (T7) ; [t9-abi.md](t9-abi.md) | mois, recherche |
| Outils de preuve | T1 | `rocqchk` accepte tout le contexte du théorème | un second noyau indépendant : MetaRocq ne vérifie pas la pile en l'état ([second-noyau.md](second-noyau.md)) | non faisable aujourd'hui |
| Temps réel | T14 | progression prouvée en pas de Kami ; sur le Verilog engendré, jamais plus de 8 cycles sans retrait (induction, `top_gap_prove`) | une borne en instructions sur le logiciel, pour borner en cycles la sortie du système | semaines |
| ASIC | – | étude du cœur seul ; cellules du PDK recoupées avec leurs transistors (fonction logique ; temps de 10 cellules, [pdk-temps.md](pdk-temps.md)) | système complet, plots, LVS et DRC complets, fabrication | mois, et un budget |

## Ce qu'il faut retenir

1. **Le pas le moins cher est physique** : l'essai sur carte. Il ne prouve rien, mais lui seul peut révéler un défaut que ni la preuve ni la simulation ne voient (broche, horloge, flux binaire).
2. **Les trous les plus profonds sont des outils** : `bsc`, Yosys, nextpnr. Aucun n'est vérifié. La voie réaliste est la **validation de traduction** : laisser l'outil travailler, puis prouver, pour ce dessin, que sa sortie équivaut à son entrée. T3 le fait règle par règle ; T4 et T5 en sont à la simulation et au contrôle borné.
3. **En haut, la frontière est nette** : ce qui est prouvé, c'est le code machine. Parler du programme C demande de relier CompCert à riscv-coq, un projet de recherche en soi.
4. **La spécification de l'ISA reste une hypothèse**, rendue crédible par la confrontation au modèle officiel.

Tout cela fait, il resterait le noyau de Rocq, la physique de la puce et la spécification de référence : « vérifié du silicium au logiciel » veut toujours dire **relativement à une base de confiance explicite et petite**.
