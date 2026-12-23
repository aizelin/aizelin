# Du silicium au logiciel : ce qui manque

**Français** · [English](silicium-logiciel.en.md)

État au 2026-11-27. Que faudrait-il pour qu'Aizelin soit vérifié **du silicium au logiciel**, sans outil ni modèle de confiance entre le texte des programmes et la puce ? Ce document ne démontre rien : il classe les écarts de [tcb.md](tcb.md) (T1 à T15) par couche, dit ce qui les fermerait, la part déjà couverte et la durée restante. T11, T12 et T13 sont fermés.

## Ce qui est prouvé

En Rocq, avec les trois axiomes standard et aucun lemme admis : depuis la mise sous tension, avec l'image réelle en mémoire, toute exécution du processeur Kami `p4mm` n'envoie sur le port de sortie qu'un préfixe du message attendu (`KOutQD12.hw_system_Q_out_D`). L'isolation mémoire (`KStepIG.sysinvQI_step`) est démontrée sur la machine de spécification, pas sur le processeur ; la progression de la sortie l'est sur la version sans interruptions (`KHwProg`, tag `v0.5-t9-abi`). La preuve couvre le code machine des programmes, le micronoyau, l'image et le processeur décrit en Kami.

Ce qui reste est donc **aux deux extrémités** : sous le processeur Kami (Verilog, portes, puce) et au-dessus du code machine (le sens du C, la spécification de l'ISA), plus les outils de preuve.

## Couche par couche

« Couvert » et « Durée » (temps calendaire restant) sont des **estimations**, non mesurées ; « Couvert » : part de l'écart déjà démontrée ou recoupée indépendamment.

| Couche | Écart | Couvert | Aujourd'hui | Ce qui le fermerait | Durée |
|---|---|---|---|---|---|
| Physique : horloge, alimentation, aléas | T10 | hors preuve | admis | rien de formel ; un essai sur carte | 1 à 3 semaines, livraison de la carte comprise |
| Placement-routage, flux binaire, puce | T5 | ≈ 70 % | vérifié pour ce dessin : netlist routée équivalente à celle de Yosys bascule par bascule (31 874 points), simulée sur 12 000 000 de cycles, flux binaire relu et réencodé à l'identique | relier le flux binaire à la netlist routée (relire les bits en cellules) ; la signification des bits (base Project Trellis, rétro-ingénierie) resterait admise | ≈ 1 semaine |
| Synthèse RTL → portes | T4 | ≈ 80 % | vérifié pour ce dessin, étape par étape, du circuit lu par Yosys à la netlist finale | un second lecteur pour les opérateurs `* / %` (le reste, `system.v` et les mémoires compris, est recoupé par Icarus Verilog, les corps de mémoire par simulation) ; la documentation des blocs RAM et multiplieurs confrontée au silicium (demande la carte) | ≈ 1 semaine, plus la carte |
| Kami → Bluespec → `bsc` → Verilog | T3 | ≈ 85 à 90 % | vérifié règle par règle : les 24 règles du Verilog égalent celles de Kami, le texte est relu par une sémantique SystemVerilog écrite en Rocq, l'ordonnanceur de `bsc` est vérifié (91 assertions) | prouver le branchement des comparaisons ; faire relire la sémantique SystemVerilog par des tiers ; ou un compilateur de circuits prouvé (dans l'esprit de Kôika), ce qui revient à réécrire le processeur | ≈ 1 semaine ; 1 à 2 mois pour le compilateur prouvé |
| Périphériques (`system.v`) | T6 | ≈ 75 % | vérifié par SymbiYosys contre une spécification écrite ici ; un modèle Kami du système mémoire raffine `iom ++ mm` en Rocq (`hw_system_sys`) | lien `system.v` ↔ ce modèle prouvé à 256, 512 et 1 024 octets de RAM ; reste 32 Kio (argument d'uniformité non mécanisé) | non chiffré ; hors de portée par cette voie (mémoire de `bsc`) |
| Spécification de l'ISA | T2 | ≈ 65 % | recoupée : mêmes résultats que Sail sur 55 tests et 1 000 programmes ; démontrée équivalente au modèle Sail traduit en Rocq pour 37 instructions RV32IM sur 57 et 8 accès mémoire, invariants des CSR conservés (traps, `MRET`, Zicsr) | le pas complet des autres familles, les accès non alignés, les Zicsr hors mode Machine, l'écart `minstret` | 2 à 4 semaines |
| C → code machine : assembleur, éditeur de liens | T7 | ≈ 40 % | un validateur contrôle les deux binaires | un assembleur et un éditeur de liens vérifiés pour le sous-ensemble utilisé | 1 à 2 mois |
| C → code machine : sémantique `Asm` de CompCert | T8 | ≈ 60 % | les binaires sont prouvés sûrs sur leur code machine ; le `main` du producteur est relié de bout en bout à la sémantique `Asm` de CompCert, celui du consommateur jusqu'à sa première réception (les suivantes : côté machine seulement) ; dix axiomes, paramètres de CompCert ou axiomes classiques | lire l'`Asm` avant `Asmexpand` pour couvrir l'écriture volatile vers le port de sortie (changer `consumer.c` seul ne suffit pas : [t8-l5-port-de-sortie.md](t8-l5-port-de-sortie.md)) ; absence de perte de messages au-delà de trois | 1 à 2 semaines |
| C → code machine : convention d'appel | T9 | ≈ 60 % | empreinte en registres prouvée et comparée à CompCert ; conservation de `sp`, `ra`, `s0`–`s11` à travers un `ecall` | l'ABI générale et `Asmexpand` ([t9-abi.md](t9-abi.md)) | 1 à 2 semaines, avec T8 |
| Outils de preuve | T1 | 0 % | `rocqchk` accepte tout le contexte du théorème | un second noyau indépendant : MetaRocq ne vérifie pas la pile en l'état ([second-noyau.md](second-noyau.md)) | non faisable aujourd'hui |
| Temps réel | T14 | Kami 100 % ; cycles ≈ 80 % | progression prouvée en pas de Kami ; sur le Verilog engendré, jamais plus de 8 cycles sans retrait (induction, `top_gap_prove`) ; sur l'image à trois processus sans interruptions, passage à la phase suivante du programme en au plus 336 960 cycles, sous les hypothèses nommées de `hw_char_cycles` (dont `Hgap_K`) ; l'émission d'un caractère sur le port dans ce délai n'est pas démontrée (4 255 cycles par caractère mesurés sur l'image à deux processus) | réduire `Hgap_K` à un énoncé SymbiYosys sur les règles de Kami, lié à T3 et T6 ([t14-borne-cycles.md](t14-borne-cycles.md)) | 3 à 5 semaines |
| Temps constant | T15 | ≈ 60 % | établi sur le Verilog figé de `mkTop.v` et le vrai `system.v` (SymbiYosys, deux copies), pas en Rocq | propriété des programmes, période d'horloge (diviseur), temps entre processus, silicium ([temps-constant-cadrage.md](temps-constant-cadrage.md)) | 3 à 6 semaines |
| ASIC | – | – | étude du cœur seul ; cellules du PDK recoupées avec leurs transistors (fonction logique ; temps de 10 cellules, [pdk-temps.md](pdk-temps.md)) | système complet, plots, LVS et DRC complets, fabrication | 4 à 8 semaines de travail, puis fabrication (mois) et un budget |


## Ce qu'il faut retenir

1. **Le pas le moins cher est physique** : l'essai sur carte. Il ne prouve rien, mais lui seul peut révéler un défaut que ni la preuve ni la simulation ne voient (broche, horloge, flux binaire).
2. **Les trous les plus profonds sont des outils** : `bsc`, Yosys, nextpnr. Aucun n'est vérifié. La voie réaliste est la **validation de traduction** : laisser l'outil travailler, puis prouver, pour ce dessin, que sa sortie équivaut à son entrée. T3 le fait règle par règle ; T4 et T5 en sont à la simulation et au contrôle borné.
3. **En haut, la frontière est nette** : ce qui est prouvé, c'est le code machine. Le sens du C est relié à riscv-coq pour le producteur et jusqu'à la première réception du consommateur (T8) ; l'écriture sur le port de sortie reste hors de la sémantique de CompCert.
4. **La spécification de l'ISA reste une hypothèse**, rendue crédible par la confrontation au modèle officiel et démontrée équivalente à lui pour une partie des instructions (T2).

Tout cela fait, il resterait le noyau de Rocq, la physique de la puce et la spécification de référence : « vérifié du silicium au logiciel » veut toujours dire **relativement à une base de confiance explicite et petite**.
